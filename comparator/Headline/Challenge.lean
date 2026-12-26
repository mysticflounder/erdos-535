/-
Copyright (c) 2026 mysticflounder. Released under the MIT license; see the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 535 with growing `r`: comparator challenge module

This file imports **Mathlib only**. It restates every definition that the results need and states
the results with `sorry` in place of the proofs. A reader who wants to know what is claimed needs
only this file. `Solution.lean` restates the same definitions and theorems and proves them from the
project. The leanprover/comparator run checks that the two files state the same thing.

`main` takes the hypothesis `BellChueluechaWarnke`, a published theorem that is not in Mathlib and is
not proved here. `#print axioms` does not show hypotheses; the theorem statement does.
`lower_half` has no external hypothesis.

Problem 535 as posed has `r` fixed. The results here are for `r = r(N)` growing with `N`.
-/

open Filter Topology Finset

namespace Headline

/-! ## Definitions -/

/-- `A` is *`r`-good*: there are no `r` distinct elements of `A` whose pairwise greatest common
divisors are all equal (to some `d`). -/
def RGood (r : ℕ) (A : Finset ℕ) : Prop :=
  ¬ ∃ T ⊆ A, T.card = r ∧ ∃ d : ℕ, ∀ m ∈ T, ∀ n ∈ T, m ≠ n → Nat.gcd m n = d

open Classical in
/-- `f_r(N)`: the largest size of an `r`-good set `A ⊆ {1, …, N}`. -/
noncomputable def f (r N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (RGood r)).sup card

/-- `T` is a *sunflower*: the pairwise intersections of its members are all equal. -/
def IsSunflower {α : Type*} [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  ∃ Y : Finset α, ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s ∩ t = Y

/-- **The sunflower bound of Bell, Chueluecha and Warnke** (external hypothesis; cited, not
proved here): there is a constant `C ≥ 4` such that, for all integers `p, k ≥ 2`, every family of at least
`(C p log k) ^ k` distinct `k`-element sets contains a sunflower with `p` petals.

T. Bell, S. Chueluecha, L. Warnke, *Note on sunflowers*, Discrete Mathematics 344 (2021) 112367;
stated here as Theorem 1 of arXiv:2009.09327v2, the version read. -/
def BellChueluechaWarnke : Prop :=
  ∃ C : ℝ, 4 ≤ C ∧ ∀ (α : Type) [DecidableEq α] (p k : ℕ), 2 ≤ p → 2 ≤ k →
    ∀ F : Finset (Finset α), (∀ s ∈ F, s.card = k) →
      (C * p * Real.log k) ^ k ≤ (F.card : ℝ) →
        ∃ T ⊆ F, T.card = p ∧ IsSunflower T

/-- The main term `log N · log r / (log r + log log N)`. -/
noncomputable def mainTerm (r N : ℕ) : ℝ :=
  Real.log N * Real.log r / (Real.log r + Real.log (Real.log N))

/-! ## Results -/

/-- **Main theorem**, conditional on the sunflower bound of Bell, Chueluecha and Warnke.

* If `3 ≤ r(N) ≤ N` for all large `N` and `log r(N) / log log log N → ∞`, then
  `log f_r(N) = (1 + o(1)) · log N · log r / (log r + log log N)`.  Here
  `Asymptotics.IsEquivalent atTop u v` is Mathlib's `u - v = o(v)`.
* For every fixed real `a > 0`, `f_{⌊(log N)^a⌋}(N) = N ^ (a / (1 + a) + o(1))`.

Logarithms are natural. -/
theorem main (hBCW : BellChueluechaWarnke) :
    (∀ r : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N) →
      Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N))) atTop atTop →
      Asymptotics.IsEquivalent atTop
        (fun N : ℕ => Real.log (f (r N) N))
        (fun N : ℕ => Real.log N * Real.log (r N) / (Real.log (r N) + Real.log (Real.log N)))) ∧
    (∀ a : ℝ, 0 < a → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (f ⌊Real.log N ^ a⌋₊ N : ℝ) = (N : ℝ) ^ ((a / (1 + a) : ℝ) + ε N)) :=
  sorry

/-- **Lower bound**, with no external hypothesis: under the same conditions on `r(N)`, for every
`δ > 0` and all large `N`, `log f_r(N) ≥ (1 - δ) · log N · log r / (log r + log log N)`. -/
theorem lower_half (r : ℕ → ℕ) (hr : ∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N)
    (hgrow : Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N)))
      atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 - δ) * mainTerm (r N) N ≤ Real.log (f (r N) N) :=
  sorry

end Headline
