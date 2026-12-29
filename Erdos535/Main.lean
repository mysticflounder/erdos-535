import Mathlib

/-!
# Erdős problem 535, growing `r`: sets without `r` elements whose pairwise gcds are all equal

For `r` and `N` let `f r N` be the largest size of a set `A ⊆ {1, …, N}` with no `r` distinct
elements whose pairwise greatest common divisors are all equal.  Logarithms are natural.

**Theorem** (`Erdos535.main`, first part).  Let `r = r(N)` be integers with `3 ≤ r ≤ N` and
`(log r) / (log log log N) → ∞`.  Then
`log f_r(N) = (1 + o(1)) · log N · log r / (log r + log log N)`.

**Corollary** (`Erdos535.main`, second part).  For every fixed `a > 0`,
`f_r(N) = N ^ (a / (1 + a) + o(1))` with `r = ⌊(log N) ^ a⌋`.

This is a variant of Erdős problem 535, in which `r` is fixed.  It answers a question of
H. L. Abbott and B. Gardner, *An extremal problem in number theory*, Canad. Math. Bull. 10 (1967)
173-177 (p. 174).

**The result is conditional** on one published theorem that is not in mathlib, the sunflower bound
of Bell, Chueluecha and Warnke, stated as the `Prop` `Erdos535.BellChueluechaWarnke` and taken as an
explicit hypothesis.  It is used for the upper bound only; the lower bound
(`Erdos535.lower_half`) does not have this hypothesis.  The estimates of Chebyshev and Mertens
quoted in the informal proof are not hypotheses: Chebyshev's bounds are in mathlib, and the part of
Mertens' theorem that is needed is proved here (`Erdos535.sum_prime_inv_le`).

The proof follows proof.md, with two changes that avoid its passage to subsequences.
* Upper bound: the sunflower bound and the count of Lemma 3 are combined by
  `min (k α) (L' - k β) ≤ α L' / (α + β)` for every `k`, uniformly in `r`.
* Lower bound: the block construction is done uniformly for `log r ≤ M log log N`, and larger `r`
  are handled by monotonicity in `r`.

"proof.md" is the file `proof.md` at the root of this repository.  The paper
`paper/erdos-535.tex` presents the proof in the organisation used here.
-/

namespace Erdos535

open Filter Topology Finset

/-! ## Definitions -/

/-- `A` is *`r`-good*: there are no `r` distinct elements of `A` whose pairwise greatest common
divisors are all equal (to some `d`). -/
def RGood (r : ℕ) (A : Finset ℕ) : Prop :=
  ¬ ∃ T ⊆ A, T.card = r ∧ ∃ d : ℕ, ∀ m ∈ T, ∀ n ∈ T, m ≠ n → Nat.gcd m n = d

open Classical in
/-- `f_r(N)`: the largest size of an `r`-good set `A ⊆ {1, …, N}`.  See `f_isGreatest`. -/
noncomputable def f (r N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (RGood r)).sup card

/-- `T` is a *sunflower*: the pairwise intersections of its members are all equal. -/
def IsSunflower {α : Type*} [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  ∃ Y : Finset α, ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s ∩ t = Y

/-- **The sunflower bound of Bell, Chueluecha and Warnke** (cited, not proved here):
there is a constant `C ≥ 4` such that, for all integers `p, k ≥ 2`, every family of at least
`(C p log k) ^ k` distinct `k`-element sets contains a sunflower with `p` petals.

T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*, Discrete Mathematics 344 (2021) 112367;
stated here as Theorem 1 of arXiv:2009.09327v2, the version read. -/
def BellChueluechaWarnke : Prop :=
  ∃ C : ℝ, 4 ≤ C ∧ ∀ (α : Type) [DecidableEq α] (p k : ℕ), 2 ≤ p → 2 ≤ k →
    ∀ F : Finset (Finset α), (∀ s ∈ F, s.card = k) →
      (C * p * Real.log k) ^ k ≤ (F.card : ℝ) →
        ∃ T ⊆ F, T.card = p ∧ IsSunflower T

/-- The cutoff `y = L / ℓ²` of proof.md, Section 2, with `L = log N` and `ℓ = log log N`. -/
noncomputable def cutoff (N : ℕ) : ℝ :=
  Real.log N / Real.log (Real.log N) ^ 2

/-- All prime factors of `m` exceed `y`. -/
def IsRough (y : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- The set `S(n) = {(p, i) : 1 ≤ i ≤ v_p(n)}` of proof.md, Section 2. -/
def S (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p => (Icc 1 (n.factorization p)).image (Prod.mk p)

/-- The main term `log N · log r / (log r + log log N)`. -/
noncomputable def mainTerm (r N : ℕ) : ℝ :=
  Real.log N * Real.log r / (Real.log r + Real.log (Real.log N))

/-! ## Elementary facts about `f` -/

/-- `f r N` is the largest size of an `r`-good subset of `{1, …, N}` (for `r ≥ 1`; for `r = 0`
no set is `r`-good). -/
lemma f_isGreatest {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    IsGreatest {m : ℕ | ∃ A ⊆ Icc 1 N, RGood r A ∧ A.card = m} (f r N) := by
  classical
  constructor
  · have hne : ((Icc 1 N).powerset.filter (RGood r)).Nonempty := by
      refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩⟩
      rintro ⟨T, hT, hc, -⟩
      rw [subset_empty.mp hT, card_empty] at hc
      omega
    obtain ⟨A, hA, h⟩ := exists_mem_eq_sup _ hne card
    rw [mem_filter, mem_powerset] at hA
    refine ⟨A, hA.1, hA.2, ?_⟩
    rw [f, h]
  · rintro m ⟨A, hA, hg, rfl⟩
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hA, hg⟩)

lemma card_le_f {r N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hg : RGood r A) :
    A.card ≤ f r N := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hA, hg⟩)

/-- proof.md, Section 3, "The case a = ∞": `f_r(N)` is nondecreasing in `r`. -/
lemma f_mono {r r' : ℕ} (h : r' ≤ r) (N : ℕ) : f r' N ≤ f r N := by
  classical
  refine Finset.sup_le fun A hA => ?_
  rw [mem_filter, mem_powerset] at hA
  refine card_le_f hA.1 ?_
  rintro ⟨T, hT, hc, d, hd⟩
  obtain ⟨T', hT', hc'⟩ := exists_subset_card_eq (hc ▸ h : r' ≤ T.card)
  exact hA.2 ⟨T', hT'.trans hT, hc', d, fun m hm n hn => hd m (hT' hm) n (hT' hn)⟩

/-! ## Limits used throughout -/

lemma tendsto_log_cast : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_log_cast : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_cast

/-- `log x ≤ η x` for large `x`. -/
lemma eventually_log_le {η : ℝ} (hη : 0 < η) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ η * x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hη, eventually_ge_atTop 0] with x h h0
  rw [id, Real.norm_of_nonneg h0] at h
  exact (le_abs_self _).trans h

/-- `log y = ℓ - 2 log ℓ`. -/
lemma log_cutoff {N : ℕ} (h1 : 0 < Real.log N) (h2 : 0 < Real.log (Real.log N)) :
    Real.log (cutoff N) =
      Real.log (Real.log N) - 2 * Real.log (Real.log (Real.log N)) := by
  rw [cutoff, Real.log_div h1.ne' (by positivity), Real.log_pow]
  push_cast
  ring

/-- `log y ≥ (1 - η) ℓ` for large `N`. -/
lemma eventually_log_cutoff {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (1 - η) * Real.log (Real.log N) ≤ Real.log (cutoff N) := by
  filter_upwards [tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually (eventually_log_le (half_pos hη))] with N h1 h2 h3
  rw [log_cutoff h1 h2]
  linarith

lemma tendsto_cutoff : Tendsto cutoff atTop atTop := by
  have h : Tendsto (fun N : ℕ => Real.log (cutoff N)) atTop atTop := by
    refine tendsto_atTop_mono' _ (eventually_log_cutoff (half_pos one_pos)) ?_
    exact tendsto_log_log_cast.const_mul_atTop (by norm_num)
  refine (Real.tendsto_exp_atTop.comp h).congr' ?_
  filter_upwards [tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0] with N h1 h2
  exact Real.exp_log (by unfold cutoff; positivity)

/-! ## Lemma 1: the encoding -/

/-- Membership in `S(n)`. -/
lemma mem_S {n p i : ℕ} : (p, i) ∈ S n ↔ 1 ≤ i ∧ i ≤ n.factorization p := by
  simp only [S, mem_biUnion, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨q, -, j, hj, rfl, rfl⟩
    exact hj
  · intro h
    refine ⟨p, ?_, i, h, rfl, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega

/-- proof.md, Lemma 1: `|S(n)| = Ω(n)`. -/
lemma card_S (n : ℕ) : (S n).card = ArithmeticFunction.cardFactors n := by
  rw [S, card_biUnion]
  · rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
    refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injective _ (Prod.mk_right_injective p), Nat.card_Icc, Nat.add_sub_cancel]
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    simp only [mem_image] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hpq (Prod.mk.inj h).1.symm

/-- proof.md, Lemma 1: `S` is injective on positive integers. -/
lemma S_injOn : Set.InjOn S {n : ℕ | n ≠ 0} := by
  intro m hm n hn h
  refine Nat.eq_of_factorization_eq hm hn fun p => ?_
  have key : ∀ i, (1 ≤ i ∧ i ≤ m.factorization p) ↔ (1 ≤ i ∧ i ≤ n.factorization p) := by
    intro i
    rw [← mem_S, ← mem_S, h]
  have h1 := key (m.factorization p)
  have h2 := key (n.factorization p)
  omega

/-- proof.md, Lemma 1: `S(m) ∩ S(n) = S(gcd(m, n))`. -/
lemma S_inter {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : S m ∩ S n = S (Nat.gcd m n) := by
  ext ⟨p, i⟩
  rw [mem_inter, mem_S, mem_S, mem_S, Nat.factorization_gcd hm hn, Finsupp.inf_apply, le_inf_iff]
  tauto

/-! ## The sunflower bound in the form (1) -/

/-- proof.md, Section 1, display (1): a family of distinct `k`-sets without `r`-sunflower has size
at most `(C₀ r log(k + 2)) ^ k`, for every `k ≥ 0`. -/
lemma sunflower_bound (hBCW : BellChueluechaWarnke) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (r k : ℕ), 2 ≤ r → ∀ F : Finset (Finset (ℕ × ℕ)),
      (∀ s ∈ F, s.card = k) → (¬ ∃ T ⊆ F, T.card = r ∧ IsSunflower T) →
        (F.card : ℝ) ≤ (C * r * Real.log (k + 2)) ^ k := by
  obtain ⟨C, hC, H⟩ := hBCW
  refine ⟨C, hC, fun r k hr F hF hT => ?_⟩
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · rw [pow_zero]
      have : F ⊆ {∅} := fun s hs => mem_singleton.mpr (card_eq_zero.mp (hF s hs))
      exact_mod_cast (card_le_card this)
    · have hlt : F.card < r := by
        by_contra hge
        obtain ⟨T, hTF, hc⟩ := exists_subset_card_eq (not_lt.mp hge)
        refine hT ⟨T, hTF, hc, ∅, fun s hs t ht hst => ?_⟩
        obtain ⟨a, rfl⟩ := card_eq_one.mp (hF s (hTF hs))
        obtain ⟨b, rfl⟩ := card_eq_one.mp (hF t (hTF ht))
        rw [← disjoint_iff_inter_eq_empty, disjoint_singleton]
        rintro rfl
        exact hst rfl
      have h1 : (F.card : ℝ) ≤ r := by exact_mod_cast hlt.le
      have h3 : (1 : ℝ) ≤ Real.log ((1 : ℕ) + 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have := Real.exp_one_lt_d9
        push_cast
        linarith
      rw [pow_one]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C - 1) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg (by nlinarith : (0 : ℝ) ≤ C * r) (sub_nonneg.mpr h3)]
  · by_contra hlt
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    refine hT (H (ℕ × ℕ) r k hr hk F hF ((pow_le_pow_left₀ ?_ ?_ k).trans (not_le.mp hlt).le))
    · have : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
      positivity
    · have : Real.log k ≤ Real.log (k + 2) := Real.log_le_log (by linarith) (by linarith)
      gcongr

/-- proof.md, Section 3, upper bound: display (1) transferred by Lemma 1 to an `r`-good set of
positive integers with `Ω = k`. -/
lemma card_le_of_cardFactors_eq (hBCW : BellChueluechaWarnke) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ (r k : ℕ), 2 ≤ r → ∀ B : Finset ℕ, (∀ m ∈ B, m ≠ 0) → RGood r B →
      (∀ m ∈ B, ArithmeticFunction.cardFactors m = k) →
        (B.card : ℝ) ≤ (C * r * Real.log (k + 2)) ^ k := by
  obtain ⟨C, hC, H⟩ := sunflower_bound hBCW
  refine ⟨C, hC, fun r k hr B hB hg hk => ?_⟩
  have hinj : Set.InjOn S (B : Set ℕ) := S_injOn.mono fun m hm => hB m hm
  rw [← card_image_of_injOn hinj]
  refine H r k hr _ ?_ ?_
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hs
    rw [card_S, hk m hm]
  · rintro ⟨T, hT, hc, Y, hY⟩
    obtain ⟨T', hT', rfl⟩ := subset_image_iff.mp hT
    have hinj' : Set.InjOn S (T' : Set ℕ) := hinj.mono (by exact_mod_cast hT')
    rw [card_image_of_injOn hinj'] at hc
    have key : ∀ m ∈ T', ∀ n ∈ T', m ≠ n → S (Nat.gcd m n) = Y := by
      intro m hm n hn hmn
      rw [← S_inter (hB m (hT' hm)) (hB n (hT' hn))]
      exact hY _ (mem_image_of_mem _ hm) _ (mem_image_of_mem _ hn)
        fun h => hmn (hinj' hm hn h)
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < T'.card)
    refine hg ⟨T', hT', hc, Nat.gcd a b, fun m hm n hn hmn => ?_⟩
    refine S_injOn ?_ ?_ ((key m hm n hn hmn).trans (key a ha b hb hab).symm)
    · exact Nat.gcd_ne_zero_left (hB m (hT' hm))
    · exact Nat.gcd_ne_zero_left (hB a (hT' ha))

/-! ## Lemma 2: removing the small primes -/

/-- proof.md, Lemma 2, last sentence: `y ^ Ω(m) ≤ m ≤ N`. -/
lemma cardFactors_mul_log_le {y : ℝ} (hy : 1 ≤ y) {N m : ℕ} (hm : m ∈ Icc 1 N)
    (hr : IsRough y m) : ArithmeticFunction.cardFactors m * Real.log y ≤ Real.log N := by
  rw [mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  have h1 : y ^ (ArithmeticFunction.cardFactors m) ≤ m := by
    conv_rhs => rw [← Nat.prod_primeFactorsList hm0]
    rw [ArithmeticFunction.cardFactors_apply, Nat.cast_list_prod]
    have : ∀ l : List ℕ, (∀ p ∈ l, y ≤ p) → y ^ l.length ≤ (l.map (Nat.cast : ℕ → ℝ)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
        have h1 := h a (by simp)
        have h2 := ih fun p hp => h p (by simp [hp])
        have : 0 ≤ y ^ l.length := by positivity
        gcongr
    exact this _ fun p hp =>
      (hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).le
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (h1.trans (by exact_mod_cast hm.2))

lemma factorization_le_log_two {p n N : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hN : n ≤ N) :
    n.factorization p ≤ Nat.log 2 N := by
  refine Nat.le_log_of_pow_le one_lt_two ?_
  exact ((Nat.pow_le_pow_left hp.two_le _).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))).trans hN

/-- The part of `n` composed of the primes in `P`. -/
def partOf (P : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ P, p ^ n.factorization p

lemma factorization_partOf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n q : ℕ) :
    (partOf P n).factorization q = if q ∈ P then n.factorization q else 0 := by
  rw [partOf, Nat.factorization_prod fun p hp => pow_ne_zero _ (hP p hp).ne_zero,
    sum_apply]
  have : ∀ p ∈ P, (p ^ n.factorization p).factorization q =
      if p = q then n.factorization q else 0 := by
    intro p hp
    rw [(hP p hp).factorization_pow]
    by_cases h : p = q
    · subst h
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]
  rw [sum_congr rfl this, sum_ite_eq']

lemma partOf_ne_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) : partOf P n ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).ne_zero

lemma partOf_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    partOf P n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (partOf_ne_zero hP n) hn]
  intro q
  rw [factorization_partOf hP]
  split_ifs <;> simp

/-- The finite form of proof.md, Lemma 2. -/
lemma exists_rough_finite (y : ℝ) (N r : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hg : RGood r A) :
    ∃ B ⊆ Icc 1 N, RGood r B ∧ (∀ m ∈ B, IsRough y m) ∧
      (A.card : ℝ) ≤ B.card * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ Nat.primeCounting ⌊y⌋₊ := by
  classical
  set P := Nat.primesLE ⌊y⌋₊ with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  set t : Finset (P → ℕ) := Fintype.piFinset fun _ => range (Nat.log 2 N + 1) with ht
  let code : ℕ → (P → ℕ) := fun n p => n.factorization p
  have hmaps : ∀ n ∈ A, code n ∈ t := by
    intro n hn
    have h := mem_Icc.mp (hA hn)
    rw [ht, Fintype.mem_piFinset]
    intro p
    rw [mem_range, Nat.lt_succ_iff]
    exact factorization_le_log_two (hP p p.2) (by omega) h.2
  have htc : t.card = (Nat.log 2 N + 1) ^ Nat.primeCounting ⌊y⌋₊ := by
    rw [ht, Fintype.card_piFinset]
    simp [hPdef]
  have htpos : 0 < t.card := by rw [htc]; positivity
  obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (A.card : ℝ) / t.card) hmaps (card_pos.mp htpos) (by
      rw [nsmul_eq_mul, mul_div_cancel₀]
      exact_mod_cast htpos.ne')
  set A' := A.filter fun n => code n = c
  have hA' : ∀ n ∈ A', n ∈ A ∧ code n = c := fun n hn => mem_filter.mp hn
  rcases A'.eq_empty_or_nonempty with he | ⟨n₀, hn₀⟩
  · refine ⟨∅, empty_subset _, ?_, by simp, ?_⟩
    · rintro ⟨T, hT, hT2, -⟩
      rw [subset_empty.mp hT, card_empty] at hT2
      exact hg ⟨∅, empty_subset _, by simpa using hT2, 0, by simp⟩
    · rw [he, card_empty, Nat.cast_zero, div_le_iff₀ (by exact_mod_cast htpos), zero_mul] at hc
      simpa using hc
  set s := partOf P n₀ with hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero (partOf_ne_zero hP _)
  have hpart : ∀ n ∈ A', partOf P n = s := by
    intro n hn
    refine prod_congr rfl fun p hp => ?_
    have : code n = code n₀ := (hA' n hn).2.trans (hA' n₀ hn₀).2.symm
    have h2 : n.factorization p = n₀.factorization p := congrFun this ⟨p, hp⟩
    rw [h2]
  have hn1 : ∀ n ∈ A', 1 ≤ n ∧ n ≤ N := fun n hn => mem_Icc.mp (hA (hA' n hn).1)
  have hdvd : ∀ n ∈ A', s * (n / s) = n := fun n hn =>
    Nat.mul_div_cancel' (hpart n hn ▸ partOf_dvd hP (by have := hn1 n hn; omega))
  have hinj : Set.InjOn (fun n => n / s) (A' : Set ℕ) := by
    intro a ha b hb hab
    rw [← hdvd a ha, ← hdvd b hb]
    exact congrArg _ hab
  refine ⟨A'.image fun n => n / s, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have h1 := hn1 n hn
    have h2 := hdvd n hn
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => ?_, (Nat.div_le_self _ _).trans h1.2⟩
    rw [h, mul_zero] at h2
    omega
  · rintro ⟨T, hT, hTc, d, hd⟩
    obtain ⟨T', hT', rfl⟩ := subset_image_iff.mp hT
    rw [card_image_of_injOn (hinj.mono (by exact_mod_cast hT'))] at hTc
    refine hg ⟨T', fun n hn => (hA' n (hT' hn)).1, hTc, s * d, fun m hm n hn hmn => ?_⟩
    rw [← hdvd m (hT' hm), ← hdvd n (hT' hn), Nat.gcd_mul_left,
      hd _ (mem_image_of_mem _ hm) _ (mem_image_of_mem _ hn)
        fun h => hmn (hinj (hT' hm) (hT' hn) h)]
  · intro m hm p hp hpm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    by_contra hy
    have hpP : p ∈ P := by
      rw [hPdef, Nat.mem_primesLE]
      exact ⟨Nat.le_floor (not_lt.mp hy), hp⟩
    have hsn : s ∣ n := ⟨_, (hdvd n hn).symm⟩
    have hn0 : n ≠ 0 := by have := hn1 n hn; omega
    have h0 : (n / s).factorization p = 0 := by
      rw [Nat.factorization_div hsn, Finsupp.tsub_apply, ← hpart n hn, factorization_partOf hP,
        ite_eq_left hpP, Nat.sub_self]
    have h1 := (hp.dvd_iff_one_le_factorization (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hsn) hs0).ne').mp hpm
    omega
  · rw [card_image_of_injOn hinj]
    rw [div_le_iff₀ (by exact_mod_cast htpos), htc] at hc
    exact_mod_cast hc

/-- proof.md, Lemma 2: an `r`-good set `A ⊆ {1, …, N}` gives an `r`-good set `B` of integers in
`{1, …, N}` with all prime factors above the cutoff and `log |A| ≤ log |B| + O(L / ℓ²)`, with an
absolute constant. -/
lemma exists_rough_subfamily :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → RGood r A →
      ∃ B ⊆ Icc 1 N, RGood r B ∧ (∀ m ∈ B, IsRough (cutoff N) m) ∧
        (A.card : ℝ) ≤ B.card * Real.exp (C * (Real.log N / Real.log (Real.log N) ^ 2)) := by
  refine ⟨12, by norm_num, ?_⟩
  filter_upwards [tendsto_log_cast.eventually_ge_atTop 3,
    tendsto_log_log_cast.eventually_gt_atTop 0,
    eventually_log_cutoff (half_pos one_pos), tendsto_cutoff.eventually_gt_atTop 0,
    tendsto_cutoff.eventually (Chebyshev.eventually_primeCounting_le one_pos)]
    with N hL hl hc hc0 hpi r A hA hg
  obtain ⟨B, hB, hBg, hBr, hle⟩ := exists_rough_finite (cutoff N) N r A hA hg
  refine ⟨B, hB, hBg, hBr, hle.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hL
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ Real.log N ^ 2 := by
    have h : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hN0)
    push_cast
    nlinarith
  have hl2 : Real.log ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log N) := by
    have := Real.log_le_log (by positivity) hlog
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  rw [← Real.exp_log (x := ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ _) (by positivity), Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  change _ ≤ 12 * cutoff N
  have h4 : Real.log 4 + 1 ≤ 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have hlc : 0 < Real.log (cutoff N) := by linarith
  calc (Nat.primeCounting ⌊cutoff N⌋₊ : ℝ) * Real.log ((Nat.log 2 N + 1 : ℕ) : ℝ)
      ≤ (3 * cutoff N / Real.log (cutoff N)) * (2 * Real.log (Real.log N)) := by
        refine mul_le_mul (hpi.trans ?_) hl2 (Real.log_nonneg ?_) (by positivity)
        · gcongr
        · push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)]
    _ ≤ 12 * cutoff N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlc]
        nlinarith

/-! ## Lemma 3: counting integers with `k` large prime factors -/

/-- Dyadic form of the bound for `∑ 1 / p`, from Chebyshev's `θ(x) ≤ x log 4`. -/
lemma sum_prime_inv_two_pow (J : ℕ) :
    ∑ p ∈ (Icc 1 (2 ^ (J + 1))).filter Nat.Prime, (1 / p : ℝ) ≤ 1 + 4 * (harmonic J : ℝ) := by
  induction J with
  | zero =>
    have : (Icc 1 (2 ^ (0 + 1))).filter Nat.Prime = {2} := by decide
    rw [this]
    norm_num
  | succ J ih =>
    have hsplit : (Icc 1 (2 ^ (J + 1 + 1))).filter Nat.Prime =
        (Icc 1 (2 ^ (J + 1))).filter Nat.Prime ∪
          (Ioc (2 ^ (J + 1)) (2 ^ (J + 1 + 1))).filter Nat.Prime := by
      ext p
      have : 2 ^ (J + 1) ≤ 2 ^ (J + 1 + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
      simp only [mem_filter, mem_Icc, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt p (2 ^ (J + 1)) with h | h
        · exact Or.inl ⟨⟨h1.1, h⟩, h2⟩
        · exact Or.inr ⟨⟨h, h1.2⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1.1, h1.2.trans this⟩, h2⟩
        · exact ⟨⟨h2.one_le, h1.2⟩, h2⟩
    have hdisj : Disjoint ((Icc 1 (2 ^ (J + 1))).filter Nat.Prime)
        ((Ioc (2 ^ (J + 1)) (2 ^ (J + 1 + 1))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have h1 := mem_Icc.mp (mem_filter.mp h1).1
      have h2 := mem_Ioc.mp (mem_filter.mp h2).1
      omega
    rw [hsplit, sum_union hdisj, harmonic_succ]
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set D : ℝ := 2 ^ (J + 1) * ((J + 1) * Real.log 2) with hD
    have hD0 : 0 < D := by positivity
    have hstep : ∑ p ∈ (Ioc (2 ^ (J + 1)) (2 ^ (J + 1 + 1))).filter Nat.Prime, (1 / p : ℝ) ≤
        4 * ((J : ℝ) + 1)⁻¹ := by
      calc _ ≤ ∑ p ∈ (Ioc (2 ^ (J + 1)) (2 ^ (J + 1 + 1))).filter Nat.Prime,
              Real.log p / D := by
            refine sum_le_sum fun p hp => ?_
            have hp1 := (mem_Ioc.mp (mem_filter.mp hp).1).1
            have hp2 : (2 : ℝ) ^ (J + 1) ≤ p := by exact_mod_cast hp1.le
            have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp2
            have hp3 : ((J : ℝ) + 1) * Real.log 2 ≤ Real.log p := by
              have := Real.log_le_log (by positivity) hp2
              rw [Real.log_pow] at this
              exact_mod_cast this
            rw [div_le_div_iff₀ hp0 hD0, one_mul, mul_comm (Real.log p)]
            exact mul_le_mul hp2 hp3 (by positivity) hp0.le
        _ = (∑ p ∈ (Ioc (2 ^ (J + 1)) (2 ^ (J + 1 + 1))).filter Nat.Prime, Real.log p) / D := by
            rw [sum_div]
        _ ≤ Chebyshev.theta ((2 ^ (J + 1 + 1) : ℕ) : ℝ) / D := by
            gcongr
            rw [Chebyshev.theta, Nat.floor_natCast]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
            exact filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))
        _ ≤ (Real.log 4 * ((2 ^ (J + 1 + 1) : ℕ) : ℝ)) / D := by
            gcongr
            exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
        _ = 4 * ((J : ℝ) + 1)⁻¹ := by
            rw [hD, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            push_cast
            field_simp
            ring
    push_cast
    linarith

/-- proof.md, Section 1, "Mertens", in the weaker form that Lemma 3 needs:
`∑_{p ≤ N} 1 / p = O(log log N)`. -/
lemma sum_prime_inv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 / p : ℝ) ≤ C * Real.log (Real.log N) := by
  refine ⟨13, by norm_num, ?_⟩
  filter_upwards [tendsto_log_cast.eventually_ge_atTop 3,
    tendsto_log_log_cast.eventually_ge_atTop 1, eventually_ge_atTop 2] with N hL hl hN
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hJ : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hJ1 : (0 : ℝ) < Nat.log 2 N := by exact_mod_cast Nat.log_pos one_lt_two hN
  have hJ2 : Real.log (Nat.log 2 N) ≤ Real.log 2 + Real.log (Real.log N) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hJ1 (by nlinarith)
  calc _ ≤ ∑ p ∈ (Icc 1 (2 ^ (Nat.log 2 N + 1))).filter Nat.Prime, (1 / p : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
        exact filter_subset_filter _
          (Icc_subset_Icc_right (Nat.lt_pow_succ_log_self one_lt_two N).le)
    _ ≤ 1 + 4 * (harmonic (Nat.log 2 N) : ℝ) := sum_prime_inv_two_pow _
    _ ≤ 13 * Real.log (Real.log N) := by linarith [harmonic_le_one_add_log (Nat.log 2 N)]

/-- Rankin's sum in proof.md, Lemma 3, over integers in `{1, …, N}` with prime factors in `P`. -/
lemma rankin_sum {z : ℝ} (hz : 0 ≤ z) {N : ℕ} {P M : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hPz : ∀ p ∈ P, 2 * z ≤ p) (hM : M ⊆ Icc 1 N) (hMP : ∀ m ∈ M, m.primeFactors ⊆ P) :
    ∑ m ∈ M, z ^ ArithmeticFunction.cardFactors m / (m : ℝ) ≤
      Real.exp (2 * z * ∑ p ∈ P, (1 / p : ℝ)) := by
  classical
  set t : P → Finset ℕ := fun _ => range (Nat.log 2 N + 1) with ht
  let code : ℕ → (P → ℕ) := fun n p => n.factorization p
  have hM0 : ∀ m ∈ M, m ≠ 0 ∧ m ≤ N := fun m hm => by
    have := mem_Icc.mp (hM hm)
    omega
  have hsupp : ∀ m ∈ M, m.factorization.support ⊆ P := fun m hm => by
    rw [Nat.support_factorization]; exact hMP m hm
  have hinj : Set.InjOn code (M : Set ℕ) := by
    intro a ha b hb hab
    refine Nat.eq_of_factorization_eq (hM0 a ha).1 (hM0 b hb).1 fun p => ?_
    by_cases hp : p ∈ P
    · exact congrFun hab ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.mp fun h => hp (hsupp a ha h),
        Finsupp.notMem_support_iff.mp fun h => hp (hsupp b hb h)]
  have hterm : ∀ m ∈ M, z ^ ArithmeticFunction.cardFactors m / (m : ℝ) =
      ∏ p : P, (z / (p : ℕ)) ^ code m p := by
    intro m hm
    have h1 : (m : ℝ) = ∏ p ∈ P, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (hM0 m hm).1]
      rw [Finsupp.prod_of_support_subset _ (hsupp m hm) _ (fun _ _ => pow_zero _)]
      push_cast
      rfl
    have h2 : ArithmeticFunction.cardFactors m = ∑ p ∈ P, m.factorization p := by
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ (hsupp m hm) _ (fun _ _ => rfl)]
    rw [h2, ← prod_pow_eq_pow_sum]
    conv_lhs => rw [h1]
    rw [← prod_div_distrib, ← prod_coe_sort P]
    exact prod_congr rfl fun p _ => (div_pow _ _ _).symm
  rw [sum_congr rfl hterm, ← sum_image (f := fun c : P → ℕ => ∏ p : P, (z / (p : ℕ)) ^ c p) hinj]
  calc _ ≤ ∑ c ∈ Fintype.piFinset t, ∏ p : P, (z / (p : ℕ)) ^ c p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => by positivity
        intro c hc
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hc
        rw [Fintype.mem_piFinset]
        intro p
        rw [mem_range, Nat.lt_succ_iff]
        exact factorization_le_log_two (hP p p.2) (hM0 m hm).1 (hM0 m hm).2
    _ = ∏ p : P, ∑ e ∈ t p, (z / (p : ℕ)) ^ e := (prod_univ_sum _ _).symm
    _ ≤ ∏ p : P, Real.exp (2 * z * (1 / (p : ℕ))) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
        have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (hP p p.2).pos
        have hx : z / (p : ℕ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hp0 two_pos]
          linarith [hPz p p.2]
        have hx0 : 0 ≤ z / (p : ℕ) := by positivity
        rw [show 2 * z * (1 / (p : ℕ)) = 2 * (z / (p : ℕ)) by ring]
        generalize z / ((p : ℕ) : ℝ) = x at hx hx0
        have hg := mul_neg_geom_sum x (Nat.log 2 N + 1)
        have hxn : 0 ≤ x ^ (Nat.log 2 N + 1) := by positivity
        have h1 : ∑ e ∈ t p, x ^ e ≤ 1 + 2 * x := by
          change ∑ e ∈ range (Nat.log 2 N + 1), x ^ e ≤ _
          by_contra h
          nlinarith [mul_lt_mul_of_pos_left (not_le.mp h) (by linarith : 0 < 1 - x)]
        linarith [Real.add_one_le_exp (2 * x)]
    _ = _ := by
        rw [← Real.exp_sum, ← mul_sum, sum_coe_sort P fun p => (1 / (p : ℝ))]

open Classical in
/-- proof.md, Lemma 3: for `N` large and every `k ≥ 0`, the number of `m ≤ N` with `Ω(m) = k` and
all prime factors greater than `y` is at most `N (y/2)^{-k} exp(O(L / ℓ))`. -/
lemma card_rough_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      (((Icc 1 N).filter fun m =>
          ArithmeticFunction.cardFactors m = k ∧ IsRough (cutoff N) m).card : ℝ) ≤
        N * ((cutoff N / 2) ^ k)⁻¹ *
          Real.exp (C * (Real.log N / Real.log (Real.log N))) := by
  obtain ⟨C, hC, hsum⟩ := sum_prime_inv_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsum, tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0, tendsto_cutoff.eventually_gt_atTop 0]
    with N hs hL hl hy k
  set M := (Icc 1 N).filter fun m =>
    ArithmeticFunction.cardFactors m = k ∧ IsRough (cutoff N) m with hMdef
  set P : Finset ℕ := ((Icc 1 N).filter Nat.Prime).filter fun p : ℕ => cutoff N < p with hPdef
  have hM : ∀ m ∈ M, (1 ≤ m ∧ m ≤ N) ∧ ArithmeticFunction.cardFactors m = k ∧
      IsRough (cutoff N) m := by
    intro m hm
    rwa [hMdef, mem_filter, mem_Icc] at hm
  have hr := rankin_sum (z := cutoff N / 2) (by positivity) (N := N) (P := P) (M := M)
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun p hp => by have := (mem_filter.mp hp).2; linarith) (filter_subset _ _) (by
      intro m hm p hp
      obtain ⟨h1, -, h3⟩ := hM m hm
      have hp1 := Nat.prime_of_mem_primeFactors hp
      have hp2 := Nat.dvd_of_mem_primeFactors hp
      rw [hPdef, mem_filter, mem_filter, mem_Icc]
      exact ⟨⟨⟨hp1.one_le, (Nat.le_of_dvd h1.1 hp2).trans h1.2⟩, hp1⟩, h3 p hp1 hp2⟩)
  have hzk : 0 < (cutoff N / 2) ^ k := by positivity
  have h1 : (M.card : ℝ) * ((cutoff N / 2) ^ k / N) ≤
      ∑ m ∈ M, (cutoff N / 2) ^ ArithmeticFunction.cardFactors m / (m : ℝ) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun m hm => ?_
    obtain ⟨h1, h2, -⟩ := hM m hm
    rw [h2]
    have : (0 : ℝ) < m := by exact_mod_cast h1.1
    have : (m : ℝ) ≤ N := by exact_mod_cast h1.2
    gcongr
  have h2 : 2 * (cutoff N / 2) * ∑ p ∈ P, (1 / p : ℝ) ≤
      C * (Real.log N / Real.log (Real.log N)) := by
    have h3 : ∑ p ∈ P, (1 / p : ℝ) ≤ C * Real.log (Real.log N) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity).trans hs
    calc _ ≤ 2 * (cutoff N / 2) * (C * Real.log (Real.log N)) := by gcongr
      _ = _ := by rw [cutoff]; field_simp
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hL
    · exact_mod_cast h
  have h4 := (h1.trans hr).trans (Real.exp_le_exp.mpr h2)
  rw [← le_div_iff₀ (by positivity)] at h4
  refine h4.trans (le_of_eq ?_)
  field_simp

/-! ## The choice `r = ⌊(log N)^a⌋` -/

/-- proof.md, "Proof of the Corollary": `log ⌊(log N)^a⌋ / log log N → a`. -/
lemma tendsto_log_floor {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (⌊Real.log N ^ a⌋₊ : ℝ) / Real.log (Real.log N))
      atTop (𝓝 a) := by
  have hu : Tendsto (fun N : ℕ => Real.log N ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_log_cast
  have h1 : Tendsto (fun N : ℕ => Real.log ((⌊Real.log N ^ a⌋₊ : ℝ) / Real.log N ^ a))
      atTop (𝓝 0) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hu
    simpa using h.log one_ne_zero
  have h2 := (h1.div_atTop tendsto_log_log_cast).add_const a
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hu.eventually_ge_atTop 1, tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0] with N h3 h4 h5
  have h6 : (0 : ℝ) < ⌊Real.log N ^ a⌋₊ := by
    exact_mod_cast Nat.floor_pos.mpr h3
  rw [Real.log_div h6.ne' (by linarith), Real.log_rpow h4]
  field_simp
  ring

/-- `r = ⌊(log N)^a⌋` satisfies `3 ≤ r ≤ N` for large `N`. -/
lemma floor_range {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 3 ≤ ⌊Real.log N ^ a⌋₊ ∧ ⌊Real.log N ^ a⌋₊ ≤ N := by
  have hu : Tendsto (fun N : ℕ => Real.log N ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_log_cast
  have hlt := ((isLittleO_log_rpow_rpow_atTop a one_pos).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos
  filter_upwards [hu.eventually_ge_atTop 3, hlt] with N h1 h2
  refine ⟨Nat.le_floor (by exact_mod_cast h1), Nat.floor_le_of_le ?_⟩
  simp only [Function.comp, Real.rpow_one, one_mul, Real.norm_natCast] at h2
  exact (le_abs_self _).trans h2

/-- The hypothesis of the Theorem holds for `r = ⌊(log N)^a⌋`. -/
lemma floor_growth {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (⌊Real.log N ^ a⌋₊ : ℝ) /
      Real.log (Real.log (Real.log N))) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h := Real.tendsto_exp_div_pow_atTop 1
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [Real.exp_log hx]
  refine ((tendsto_log_floor ha).pos_mul_atTop ha (h1.comp tendsto_log_log_cast)).congr' ?_
  filter_upwards [tendsto_log_log_cast.eventually_gt_atTop 0] with N h
  simp only [Function.comp]
  field_simp

/-! ## The two halves -/

/-- proof.md, Section 3, "Lower bound": the block construction.  If there are at least `t q` primes
up to `X` and `X ^ t ≤ N`, the products of one prime from each of `t` blocks of `q` primes form a
`(q + 1)`-good set of size `q ^ t`. -/
lemma block_construction {q t X N : ℕ} (hq : 1 ≤ q) (hX : t * q ≤ Nat.primeCounting X)
    (hN : X ^ t ≤ N) (_hN' : 1 ≤ N) : q ^ t ≤ f (q + 1) N := by
  classical
  let pr : Fin t → Fin q → ℕ := fun i a => Nat.nth Nat.Prime (i * q + a)
  let Φ : (Fin t → Fin q) → ℕ := fun g => ∏ i, pr i (g i)
  have hprime : ∀ i a, (pr i a).Prime := fun i a => Nat.prime_nth_prime _
  have hle : ∀ i a, pr i a ≤ X := by
    intro i a
    have h1 : (i : ℕ) * q + a < t * q := by
      calc (i : ℕ) * q + a < i * q + q := by omega
        _ = (i + 1) * q := by ring
        _ ≤ t * q := Nat.mul_le_mul_right _ i.2
    exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (lt_of_lt_of_le h1 hX))
  have hprinj : ∀ i j a b, pr i a = pr j b → i = j ∧ a = b := by
    intro i j a b h
    have h1 : (i : ℕ) * q + a = j * q + b := Nat.nth_injective Nat.infinite_setOfPred_prime h
    have h2 : (i : ℕ) = j := by
      have := congrArg (· / q) h1
      simpa [Nat.mul_add_div hq, mul_comm _ q, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2]
        using this
    refine ⟨Fin.ext h2, Fin.ext ?_⟩
    rw [h2] at h1
    omega
  have key : ∀ i a g, pr i a ∣ Φ g → g i = a := by
    intro i a g h
    obtain ⟨j, -, hj⟩ := (hprime i a).prime.exists_mem_finset_dvd h
    obtain ⟨rfl, h2⟩ := hprinj _ _ _ _ ((Nat.prime_dvd_prime_iff_eq (hprime _ _) (hprime _ _)).mp hj)
    exact h2.symm
  have hdvd : ∀ i g, pr i (g i) ∣ Φ g := fun i g =>
    dvd_prod_of_mem (fun i => pr i (g i)) (mem_univ i)
  have hinj : Function.Injective Φ := by
    intro g h hgh
    funext i
    exact (key i (g i) h (hgh ▸ hdvd i g)).symm
  have hcard : (univ.image Φ).card = q ^ t := by
    rw [card_image_of_injective _ hinj]
    simp
  rw [← hcard]
  refine card_le_f ?_ ?_
  · intro m hm
    obtain ⟨g, -, rfl⟩ := mem_image.mp hm
    refine mem_Icc.mpr ⟨Finset.prod_pos fun i _ => (hprime _ _).pos, le_trans ?_ hN⟩
    calc Φ g ≤ ∏ _i : Fin t, X := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => hle _ _
      _ = X ^ t := by simp
  · rintro ⟨T, hT, hTc, d, hd⟩
    obtain ⟨T', -, rfl⟩ := subset_image_iff.mp hT
    rw [card_image_of_injective _ hinj] at hTc
    have hd' : ∀ g ∈ T', ∀ h ∈ T', g ≠ h → Nat.gcd (Φ g) (Φ h) = d := fun g hg h hh hgh =>
      hd _ (mem_image_of_mem _ hg) _ (mem_image_of_mem _ hh) fun h => hgh (hinj h)
    have h1 : 1 < T'.card := by omega
    have hdg : ∀ g ∈ T', d ∣ Φ g := by
      intro g hg
      obtain ⟨h, hh, hne⟩ := exists_mem_ne h1 g
      rw [← hd' g hg h hh hne.symm]
      exact Nat.gcd_dvd_left _ _
    obtain ⟨g, hg, h, hh, hne⟩ := one_lt_card.mp h1
    apply hne
    funext i
    obtain ⟨u, hu, v, hv, huv, huvi⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := T') (t := (univ : Finset (Fin q))) (f := fun g => g i) (by simp [hTc])
      (fun _ _ => by simp)
    have hdvd' : pr i (u i) ∣ d := by
      rw [← hd' u hu v hv huv]
      refine Nat.dvd_gcd (hdvd i u) ?_
      have huvi : u i = v i := huvi
      rw [huvi]
      exact hdvd i v
    rw [key i _ g (hdvd'.trans (hdg g hg)), key i _ h (hdvd'.trans (hdg h hh))]

lemma log_natCast_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- proof.md, Section 3, "Lower bound", uniformly for `log r ≤ M log log N`. -/
lemma lower_uniform {M η : ℝ} (hM : 0 < M) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 3 ≤ r → 1 / η ≤ Real.log r →
      Real.log r ≤ M * Real.log (Real.log N) →
        (1 - 3 * η) * mainTerm r N ≤ Real.log (f r N) := by
  have hexp : ∀ᶠ W : ℝ in atTop, 8 * W ≤ Real.exp (η * W) := by
    have h := (tendsto_id.const_mul_atTop hη).eventually
      (eventually_log_le (η := η / 8) (by positivity) |>.filter_mono le_rfl)
    have h2 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).eventually
      (eventually_log_le (η := η / 8) (by positivity))
    filter_upwards [h2] with W h
    simp only [Function.comp, Real.log_exp, id] at h
    have : 8 / η * (η * W) ≤ 8 / η * (η / 8 * Real.exp (η * W)) := by gcongr
    calc 8 * W = 8 / η * (η * W) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.mp hexp
  filter_upwards [tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_ge_atTop 2, tendsto_log_log_cast.eventually_ge_atTop W₀,
    tendsto_log_cast.eventually (eventually_log_le (η := η / (2 * (M + 1))) (by positivity)),
    eventually_ge_atTop 1] with N hL hl hl0 hlL hN1 r hr hR hrM
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  have hr0 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set L := Real.log N with hLdef
  set l := Real.log L with hldef
  set ρ := Real.log r with hρdef
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hR
  set W := ρ + l with hWdef
  have hW2 : 2 ≤ W := by linarith
  have hW8 := hW₀ W (by linarith)
  set D := (1 + η) * W with hDdef
  have hD : 0 < D := by positivity
  have hD2 : D ≤ 2 * W := by nlinarith
  have hDW : W ≤ D := by nlinarith
  have hWL : D ≤ η * L := by
    have h1 : W ≤ (M + 1) * l := by linarith
    have h2 : (M + 1) * l ≤ (M + 1) * (η / (2 * (M + 1)) * L) := by gcongr
    have h3 : (M + 1) * (η / (2 * (M + 1)) * L) = η * L / 2 := by field_simp
    linarith
  set X := ⌊Real.exp D⌋₊ with hXdef
  set t := ⌊L / D⌋₊ with htdef
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  have hXle : (X : ℝ) ≤ Real.exp D := Nat.floor_le (Real.exp_pos _).le
  have hXge : Real.exp D - 1 < X := by
    have := Nat.lt_floor_add_one (Real.exp D)
    linarith
  have hexpW : 1 + W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hexpD : Real.exp D = Real.exp W * Real.exp (η * W) := by
    rw [← Real.exp_add]; congr 1; rw [hDdef]; ring
  have hbig : 8 * W * Real.exp W ≤ Real.exp D := by
    rw [hexpD, mul_comm]
    exact mul_le_mul_of_nonneg_left hW8 (Real.exp_pos _).le
  have hXhalf : Real.exp D / 2 ≤ X := by nlinarith
  have hX4 : 4 ≤ X := by
    have : (4 : ℝ) ≤ X := by nlinarith
    exact_mod_cast this
  have hX4' : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have ht : (t : ℝ) ≤ L / D := Nat.floor_le (by positivity)
  have hpow : X ^ t ≤ N := by
    have h1 : (X : ℝ) ^ t ≤ N := by
      calc (X : ℝ) ^ t ≤ Real.exp D ^ t := by gcongr
        _ = Real.exp (t * D) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp L := by
          refine Real.exp_le_exp.mpr ?_
          rwa [← le_div_iff₀ hD]
        _ = N := Real.exp_log hN
    exact_mod_cast h1
  have hπ : t * q ≤ Nat.primeCounting X := by
    have h1 : ((t * q : ℕ) : ℝ) ≤ Nat.primeCounting X := by
      refine le_trans ?_ (Chebyshev.pi_ge_of_four_le hX4)
      have hlogX : Real.log X ≤ 2 * W :=
        (Real.log_le_log (by linarith) hXle).trans (by rw [Real.log_exp]; exact hD2)
      have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
      have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h3 : ((t * q : ℕ) : ℝ) ≤ Real.exp W := by
        have h4 : Real.exp W = ((q + 1 : ℕ) : ℝ) * L := by
          rw [hWdef, Real.exp_add, Real.exp_log (by linarith), Real.exp_log hL]
        have h5 : (t : ℝ) ≤ L := ht.trans (div_le_self hL.le (by linarith))
        rw [h4, mul_comm t q]
        push_cast
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        nlinarith
      rw [le_div_iff₀ hlogX0]
      calc ((t * q : ℕ) : ℝ) * Real.log X ≤ Real.exp W * (2 * W) := by gcongr
        _ ≤ X * Real.log 2 := by nlinarith
    exact_mod_cast h1
  have hblock := block_construction hq hπ hpow hN1
  have h1 : (t : ℝ) * Real.log q ≤ Real.log (f (q + 1) N) := by
    have := log_natCast_mono hblock
    rwa [Nat.cast_pow, Real.log_pow] at this
  refine le_trans ?_ h1
  have ht2 : (1 - η) * (L / D) ≤ t := by
    have h2 : L / D < t + 1 := Nat.lt_floor_add_one _
    have h3 : 1 ≤ η * (L / D) := by
      rw [← mul_div_assoc, le_div_iff₀ hD]
      linarith
    linarith
  have hq2 : (1 - η) * ρ ≤ Real.log q := by
    have h2 : ρ ≤ Real.log 2 + Real.log q := by
      have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      rw [← Real.log_mul (by norm_num) (by positivity), hρdef]
      refine Real.log_le_log (by positivity) ?_
      push_cast
      linarith
    have h3 : 1 ≤ η * ρ := by
      rwa [div_le_iff₀ hη, mul_comm] at hR
    have h4 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  calc (1 - 3 * η) * mainTerm (q + 1) N = (1 - 3 * η) * (1 + η) * (L / D * ρ) := by
        change (1 - 3 * η) * (L * ρ / W) = _
        rw [hDdef]
        field_simp
    _ ≤ (1 - η) ^ 2 * (L / D * ρ) := by
        have : 0 ≤ L / D * ρ := by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith) this
    _ = ((1 - η) * (L / D)) * ((1 - η) * ρ) := by ring
    _ ≤ t * Real.log q := by
        have : 0 ≤ 1 - η := by linarith
        gcongr

lemma tendsto_log_of_growth {r : ℕ → ℕ}
    (hgrow : Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N)))
      atTop atTop) : Tendsto (fun N : ℕ => Real.log (r N)) atTop atTop := by
  have h3 := Real.tendsto_log_atTop.comp tendsto_log_log_cast
  refine (hgrow.atTop_mul_atTop₀ h3).congr' ?_
  filter_upwards [h3.eventually_gt_atTop 0] with N h
  exact div_mul_cancel₀ _ h.ne'

/-- proof.md, Section 3, "Lower bound" and "The case a = ∞":
`log f_r(N) ≥ (1 - o(1)) log N log r / (log r + log log N)`.  No external hypothesis. -/
theorem lower_half (r : ℕ → ℕ) (hr : ∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N)
    (hgrow : Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N)))
      atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 - δ) * mainTerm (r N) N ≤ Real.log (f (r N) N) := by
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ 6 * η ≤ δ :=
    ⟨min δ 1 / 6, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  have hM : 0 < 1 / η := by positivity
  have hx := tendsto_log_floor hM
  have hx2 := (hx.div (hx.add_const 1) (by positivity)).eventually
    (lt_mem_nhds (show 1 - η < 1 / η / (1 / η + 1) by
      rw [lt_div_iff₀ (by positivity)]
      field_simp
      nlinarith))
  filter_upwards [hr, lower_uniform hM hη (by linarith),
    (tendsto_log_of_growth hgrow).eventually_ge_atTop (1 / η),
    (tendsto_log_of_growth (floor_growth hM)).eventually_ge_atTop (1 / η),
    floor_range hM, hx2, tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0] with N h1 h2 h3 h4 h5 h6 hL hl
  have hρ : 0 < Real.log (r N) := lt_of_lt_of_le hM h3
  have hmain0 : 0 ≤ mainTerm (r N) N := by unfold mainTerm; positivity
  by_cases hcase : Real.log (r N) ≤ 1 / η * Real.log (Real.log N)
  · refine le_trans ?_ (h2 (r N) h1.1 h3 hcase)
    exact mul_le_mul_of_nonneg_right (by linarith) hmain0
  · set r' := ⌊Real.log N ^ (1 / η)⌋₊ with hr'
    have hpowexp : Real.log N ^ (1 / η) = Real.exp (1 / η * Real.log (Real.log N)) := by
      rw [Real.rpow_def_of_pos hL, mul_comm]
    have hr'0 : (0 : ℝ) < r' := by exact_mod_cast (by omega : 0 < r')
    have hr'le : (r' : ℝ) ≤ Real.exp (1 / η * Real.log (Real.log N)) := by
      rw [← hpowexp]
      exact Nat.floor_le (by positivity)
    have hrr : r' ≤ r N := by
      have hr0 : (0 : ℝ) < r N := by exact_mod_cast (by omega : 0 < r N)
      have : (r' : ℝ) ≤ r N := hr'le.trans ((Real.lt_log_iff_exp_lt hr0).mp (not_le.mp hcase)).le
      exact_mod_cast this
    have hlog' : Real.log r' ≤ 1 / η * Real.log (Real.log N) := by
      have := Real.log_le_log hr'0 hr'le
      rwa [Real.log_exp] at this
    have h7 := (h2 r' h5.1 h4 hlog').trans (log_natCast_mono (f_mono hrr N))
    refine le_trans ?_ h7
    have h8 : (1 - η) * Real.log N ≤ mainTerm r' N := by
      have h9 : mainTerm r' N = Real.log r' / Real.log (Real.log N) /
          (Real.log r' / Real.log (Real.log N) + 1) * Real.log N := by
        have : 0 < Real.log r' := lt_of_lt_of_le hM h4
        unfold mainTerm
        field_simp
      rw [h9]
      exact mul_le_mul_of_nonneg_right h6.le hL.le
    have h10 : mainTerm (r N) N ≤ Real.log N := by
      unfold mainTerm
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (1 - δ) * mainTerm (r N) N ≤ (1 - 4 * η) * mainTerm (r N) N :=
          mul_le_mul_of_nonneg_right (by linarith) hmain0
      _ ≤ (1 - 4 * η) * Real.log N := mul_le_mul_of_nonneg_left h10 (by linarith)
      _ ≤ (1 - 3 * η) * ((1 - η) * Real.log N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hL.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by linarith)

/-- The final comparison in proof.md, Section 3, "Upper bound", over the reals. -/
lemma upper_real {L l ρ α β L' E η : ℝ} (hL : 0 < L) (hl : 0 < l) (hρ : 0 < ρ) (hη : 0 < η)
    (hη1 : η ≤ 1 / 6) (hα0 : 0 < α) (hα : α ≤ (1 + η) * ρ) (hβ : (1 - η) * l ≤ β)
    (hL'0 : 0 ≤ L') (hL' : L' ≤ (1 + η) * L) (hE : E ≤ η * (L * ρ / (ρ + l))) :
    α * L' / (α + β) + E ≤ (1 + 6 * η) * (L * ρ / (ρ + l)) := by
  have hl' : 0 < (1 - η) * l := mul_pos (by linarith) hl
  have hβ0 : 0 < β := by linarith
  have h1 : α / (α + β) ≤ (1 + η) / (1 - η) * (ρ / (ρ + l)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity)
      (mul_pos (by linarith) (by positivity))]
    have e1 : α * (1 - η) * l ≤ α * β := by nlinarith
    have e2 : α * β ≤ (1 + η) * ρ * β := by gcongr
    have e3 : α * (1 - η) * ρ ≤ (1 + η) * ρ * α := by nlinarith [mul_pos hα0 hρ]
    nlinarith [mul_le_mul_of_nonneg_left hα (by positivity : (0 : ℝ) ≤ l * 0)]
  have h2 : α * L' / (α + β) ≤ (1 + 5 * η) * (L * ρ / (ρ + l)) := by
    calc α * L' / (α + β) = α / (α + β) * L' := by ring
      _ ≤ ((1 + η) / (1 - η) * (ρ / (ρ + l))) * ((1 + η) * L) := by
          have : 0 < 1 - η := by linarith
          gcongr
      _ = (1 + η) ^ 2 / (1 - η) * (L * ρ / (ρ + l)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]
          nlinarith
  linarith

/-- The two bounds for `|B_k|` in proof.md, Section 3, give together a bound free of `k`. -/
lemma exp_interp {α β K x k : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : x ≤ Real.exp (k * α))
    (h2 : x ≤ Real.exp (K - k * β)) : x ≤ Real.exp (α * K / (α + β)) := by
  have hαβ : 0 < α + β := by linarith
  by_cases hc : k * (α + β) ≤ K
  · refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hαβ]
    linarith [mul_le_mul_of_nonneg_left hc hα.le]
  · refine h2.trans (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hαβ]
    linarith [mul_le_mul_of_nonneg_left (not_le.mp hc).le hβ.le]

/-- The error terms in proof.md, Section 3, "Upper bound", are `o(log N log r / (log r + ℓ))`. -/
lemma error_real {L l ρ η C : ℝ} (hL0 : 0 < L) (hl1 : 1 ≤ l) (hρ1 : 1 ≤ ρ) (hη : 0 < η)
    (h4 : l ^ 2 ≤ η / 8 * L) (hC : 4 * C ≤ η * l) :
    2 * l + C * (L / l ^ 2) ≤ η * (L * ρ / (ρ + l)) := by
  have hl0 : 0 < l := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hmain : L / (2 * l) ≤ L * ρ / (ρ + l) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    linarith [mul_le_mul_of_nonneg_left hl1 hρ0.le, mul_le_mul_of_nonneg_right hρ1 hl0.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain hη.le)
  have g1 : 2 * l ≤ η * (L / (4 * l)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have g2 : C * (L / l ^ 2) ≤ η * (L / (4 * l)) := by
    calc C * (L / l ^ 2) = 4 * C * (L / (4 * l ^ 2)) := by field_simp
      _ ≤ η * l * (L / (4 * l ^ 2)) := by gcongr
      _ = _ := by field_simp
  have g3 : η * (L / (2 * l)) = η * (L / (4 * l)) + η * (L / (4 * l)) := by
    field_simp
    ring
  linarith

set_option maxHeartbeats 800000 in
-- one long proof with many local definitions
/-- proof.md, Section 3, "Upper bound":
`log f_r(N) ≤ (1 + o(1)) log N log r / (log r + log log N)`. -/
theorem upper_half (hBCW : BellChueluechaWarnke) (r : ℕ → ℕ)
    (hr : ∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N)
    (hgrow : Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N)))
      atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (f (r N) N) ≤ (1 + δ) * mainTerm (r N) N := by
  classical
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ 6 * η ≤ δ :=
    ⟨min δ 1 / 6, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  obtain ⟨C, hC, hsun⟩ := card_le_of_cardFactors_eq hBCW
  obtain ⟨C₂, hC₂, hrough⟩ := exists_rough_subfamily
  obtain ⟨C₃, hC₃, hcount⟩ := card_rough_le
  have hsq : ∀ᶠ N : ℕ in atTop, Real.log (Real.log N) ^ 2 ≤ η / 8 * Real.log N := by
    filter_upwards [tendsto_log_cast.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by positivity : 0 < η / 8)),
      tendsto_log_cast.eventually_ge_atTop 0] with N h h0
    rw [id, Real.norm_of_nonneg h0] at h
    exact (le_abs_self _).trans h
  have hl3 := Real.tendsto_log_atTop.comp tendsto_log_log_cast
  filter_upwards [hr, hrough, hcount, hsq, tendsto_log_cast.eventually_ge_atTop 3,
    tendsto_log_log_cast.eventually_ge_atTop (2 / η + 4 * C₂ / η + C₃ / η + 1),
    (tendsto_log_of_growth hgrow).eventually_ge_atTop (2 * Real.log C / η + 1),
    hgrow.eventually_ge_atTop (2 / η), hl3.eventually_gt_atTop 0,
    eventually_log_cutoff (half_pos hη), tendsto_cutoff.eventually_ge_atTop (Real.exp 3)]
    with N h1 h2 h3 h4 hL hl hρ hgr hll hcut hcut3
  simp only [Function.comp] at hll
  have hN1 : 1 ≤ N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  set L := Real.log N with hLdef
  set l := Real.log L with hldef
  set ρ := Real.log (r N) with hρdef
  set y := cutoff N with hydef
  have hL0 : 0 < L := by linarith
  have hlogC : 0 < Real.log C := Real.log_pos (by linarith)
  have hC₂η : 0 < C₂ / η := by positivity
  have e2 : 0 < 2 / η := by positivity
  have e3 : 0 < 4 * C₂ / η := by positivity
  have e4 : 0 < C₃ / η := by positivity
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hlη : 2 ≤ η * l := by
    have : 2 / η ≤ l := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hlC₂ : 4 * C₂ ≤ η * l := by
    have : 4 * C₂ / η ≤ l := by linarith
    rwa [div_le_iff₀ hη, mul_comm l] at this
  have hlC₃ : C₃ ≤ η * l := by
    have : C₃ / η ≤ l := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have e5 : 0 < 2 * Real.log C / η := by positivity
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρC : 2 * Real.log C ≤ η * ρ := by
    have : 2 * Real.log C / η ≤ ρ := by linarith
    rwa [div_le_iff₀ hη, mul_comm ρ] at this
  have hρl : 2 * Real.log l ≤ η * ρ := by
    rw [div_le_div_iff₀ hη hll] at hgr
    linarith
  have hr0 : (0 : ℝ) < r N := by exact_mod_cast (by omega : 0 < r N)
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hcut3
  have hy3 : 3 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hcut3
  have hy1 : 1 ≤ y := by
    have := Real.add_one_le_exp (3 : ℝ)
    linarith
  set α := Real.log C + ρ + Real.log l with hαdef
  set β := Real.log (y / 2) with hβdef
  have hα0 : 0 < α := by linarith
  have hβ : (1 - η) * l ≤ β := by
    have h5 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [hβdef, Real.log_div hy0.ne' two_ne_zero]
    linarith
  have hβ0 : 0 < β := lt_of_lt_of_le (mul_pos (by linarith) hl0) hβ
  set L' := L + C₃ * (L / l) with hL'def
  have hL'0 : 0 ≤ L' := by positivity
  have hL' : L' ≤ (1 + η) * L := by
    have : C₃ * (L / l) ≤ η * L := by
      rw [← mul_div_assoc, div_le_iff₀ hl0]
      nlinarith
    linarith
  set Q := α * L' / (α + β) with hQdef
  -- an extremal set and its rough subfamily
  obtain ⟨A, hA, hAg, hAc⟩ := (f_isGreatest (by omega : 1 ≤ r N) N).1
  obtain ⟨B, hB, hBg, hBr, hAB⟩ := h2 (r N) A hA hAg
  have hB0 : ∀ m ∈ B, m ≠ 0 := fun m hm => by
    have := mem_Icc.mp (hB hm)
    omega
  have hBk : ∀ m ∈ B, (ArithmeticFunction.cardFactors m : ℝ) + 2 ≤ L := by
    intro m hm
    have h5 := cardFactors_mul_log_le hy1 (hB hm) (hBr m hm)
    have h6 : (0 : ℝ) ≤ ArithmeticFunction.cardFactors m := Nat.cast_nonneg _
    nlinarith
  have hfib : ∀ k : ℕ, ((B.filter fun m => ArithmeticFunction.cardFactors m = k).card : ℝ) ≤
      Real.exp Q := by
    intro k
    rcases (B.filter fun m => ArithmeticFunction.cardFactors m = k).eq_empty_or_nonempty
      with he | ⟨m₀, hm₀⟩
    · rw [he, card_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    have hk2 : (k : ℝ) + 2 ≤ L := by
      have h5 := mem_filter.mp hm₀
      rw [← h5.2]
      exact hBk m₀ h5.1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have b1 : ((B.filter fun m => ArithmeticFunction.cardFactors m = k).card : ℝ) ≤
        Real.exp (k * α) := by
      have h5 := hsun (r N) k (by omega) (B.filter fun m => ArithmeticFunction.cardFactors m = k)
        (fun m hm => hB0 m (mem_filter.mp hm).1)
        (fun ⟨T, hT, h⟩ => hBg ⟨T, hT.trans (filter_subset _ _), h⟩)
        (fun m hm => (mem_filter.mp hm).2)
      refine h5.trans ?_
      have h6 : Real.exp (k * α) = (C * r N * l) ^ k := by
        rw [Real.exp_natCast_mul, hαdef, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
          Real.exp_log hr0, Real.exp_log hl0]
      rw [h6]
      have h7 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
      have h8 : Real.log ((k : ℝ) + 2) ≤ l := Real.log_le_log (by linarith) hk2
      gcongr
    have b2 : ((B.filter fun m => ArithmeticFunction.cardFactors m = k).card : ℝ) ≤
        Real.exp (L' - k * β) := by
      have h5 : ((B.filter fun m => ArithmeticFunction.cardFactors m = k).card : ℝ) ≤
          ((Icc 1 N).filter fun m =>
            ArithmeticFunction.cardFactors m = k ∧ IsRough y m).card := by
        refine Nat.cast_le.mpr (card_le_card fun m hm => ?_)
        have h6 := mem_filter.mp hm
        exact mem_filter.mpr ⟨hB h6.1, h6.2, hBr m h6.1⟩
      refine (h5.trans (h3 k)).trans (le_of_eq ?_)
      rw [hL'def, show L + C₃ * (L / l) - k * β = L + -(k * β) + C₃ * (L / l) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN,
        Real.exp_log (by positivity)]
    exact exp_interp hα0 hβ0 b1 b2
  have hBcard : (B.card : ℝ) ≤ Real.exp (2 * l) * Real.exp Q := by
    have hmaps : ∀ m ∈ B, ArithmeticFunction.cardFactors m ∈ range (⌊L⌋₊ + 1) := by
      intro m hm
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (by linarith [hBk m hm])
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine (sum_le_card_nsmul _ _ _ fun k _ => hfib k).trans ?_
    rw [card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [show 2 * l = l + l by ring, Real.exp_add, Real.exp_log hL0]
    push_cast
    nlinarith [Nat.floor_le hL0.le]
  have hfin : Real.log (f (r N) N) ≤ Q + (2 * l + C₂ * (L / l ^ 2)) := by
    rw [← hAc]
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Q := by positivity
      positivity
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      calc (A.card : ℝ) ≤ _ := hAB
        _ ≤ Real.exp (2 * l) * Real.exp Q * Real.exp (C₂ * (L / l ^ 2)) := by gcongr
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hE := error_real hL0 hl1 hρ1 hη h4 hlC₂
  refine (hfin.trans (upper_real hL0 hl0 hρ0 hη hη1 hα0 (by linarith) hβ hL'0 hL' hE)).trans ?_
  change _ ≤ (1 + δ) * (L * ρ / (ρ + l))
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ## The theorem and the corollary -/

/-- The main term is eventually positive. -/
lemma mainTerm_pos (r : ℕ → ℕ) (hr : ∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N) :
    ∀ᶠ N : ℕ in atTop, 0 < mainTerm (r N) N := by
  filter_upwards [hr, tendsto_log_cast.eventually_gt_atTop 0,
    tendsto_log_log_cast.eventually_gt_atTop 0] with N h1 h2 h3
  have : 0 < Real.log (r N) := Real.log_pos (by exact_mod_cast (by omega : 1 < r N))
  unfold mainTerm
  positivity

/-- The Theorem of proof.md: `log f_r(N) / (log N log r / (log r + log log N)) → 1`. -/
theorem tendsto_ratio (hBCW : BellChueluechaWarnke) (r : ℕ → ℕ)
    (hr : ∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N)
    (hgrow : Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N)))
      atTop atTop) :
    Tendsto (fun N : ℕ => Real.log (f (r N) N) / mainTerm (r N) N) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [mainTerm_pos r hr, lower_half r hr hgrow (δ := (1 - b) / 2) (by linarith)]
      with N h0 h
    rw [lt_div_iff₀ h0]
    nlinarith
  · intro b hb
    filter_upwards [mainTerm_pos r hr,
      upper_half hBCW r hr hgrow (δ := (b - 1) / 2) (by linarith)] with N h0 h
    rw [div_lt_iff₀ h0]
    nlinarith

/-- **Main theorem** (proof.md, Theorem and Corollary), conditional on the sunflower bound of
Bell, Chueluecha and Warnke.

* If `3 ≤ r(N) ≤ N` for all large `N` and `log r(N) / log log log N → ∞`, then
  `log f_r(N) = (1 + o(1)) · log N · log r / (log r + log log N)`; here `u ~[atTop] v` is mathlib's
  `u - v = o(v)`.
* For every fixed real `a > 0`, `f_{⌊(log N)^a⌋}(N) = N ^ (a / (1 + a) + o(1))`. -/
theorem main (hBCW : BellChueluechaWarnke) :
    (∀ r : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N) →
      Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N))) atTop atTop →
      Asymptotics.IsEquivalent atTop
        (fun N : ℕ => Real.log (f (r N) N))
        (fun N : ℕ => Real.log N * Real.log (r N) / (Real.log (r N) + Real.log (Real.log N)))) ∧
    (∀ a : ℝ, 0 < a → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (f ⌊Real.log N ^ a⌋₊ N : ℝ) = (N : ℝ) ^ ((a / (1 + a) : ℝ) + ε N)) := by
  constructor
  · intro r hr hgrow
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (tendsto_ratio hBCW r hr hgrow)
    filter_upwards [mainTerm_pos r hr] with N h
    exact h.ne'
  · intro a ha
    have hratio := tendsto_ratio hBCW _ (floor_range ha) (floor_growth ha)
    have hpos := mainTerm_pos _ (floor_range ha)
    refine ⟨fun N => Real.log (f ⌊Real.log N ^ a⌋₊ N) / Real.log N - a / (1 + a), ?_, ?_⟩
    · have h1 := tendsto_log_floor ha
      have h2 := hratio.mul (h1.div (h1.add_const 1) (by positivity))
      have h3 := h2.sub_const (a / (1 + a))
      rw [one_mul, add_comm a 1, sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [hpos, tendsto_log_cast.eventually_gt_atTop 0,
        tendsto_log_log_cast.eventually_gt_atTop 0, floor_range ha] with N h4 h5 h6 h7
      have h8 : 0 < Real.log (⌊Real.log N ^ a⌋₊ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊Real.log N ^ a⌋₊))
      simp only [Pi.div_apply, mainTerm]
      field_simp
    · filter_upwards [hpos, hratio.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 2,
        tendsto_log_cast.eventually_gt_atTop 0] with N h1 h2 h3 h4
      have h5 : f ⌊Real.log N ^ a⌋₊ N ≠ 0 := by
        intro h
        simp [h] at h2
      have hN : (0 : ℝ) < N := by positivity
      rw [add_sub_cancel, Real.rpow_def_of_pos hN, mul_div_cancel₀ _ h4.ne',
        Real.exp_log (by positivity)]

end Erdos535
