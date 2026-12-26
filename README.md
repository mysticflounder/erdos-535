# Erdős Problem #535 with growing r: the exponent a/(1+a) for sets without r equal pairwise gcds

Let `f_r(N)` be the largest size of a subset of `{1, …, N}` in which no `r` elements have the same
pairwise greatest common divisor. For `r = ⌊(log N)^a⌋` with `a > 0` fixed, we show that
`f_r(N) = N^{a/(1+a)+o(1)}`. This answers a question of Abbott and Gardner from 1967. This repository
contains the proof and a Lean 4 formalization, conditional on one published theorem, that can be
checked with [leanprover/comparator](https://github.com/leanprover/comparator).

This is a variant of the problem, in which `r` grows with `N`. The problem as posed has `r` fixed; it
was settled by others (see below).

Problem page: https://www.erdosproblems.com/535

## The problem

Let `r ≥ 3`, and let `f_r(N)` be the largest size of a subset of `{1, …, N}` such that no subset of
size `r` has the same pairwise greatest common divisor between all elements. Estimate `f_r(N)`.

Erdős (1964) proved `f_r(N) > N^{c_r/log log N}` and conjectured an upper bound of the same shape.

Abbott and Gardner (1967, p. 174) let `r` grow with `N`. They asked whether
`f_r(N) = N^{h(a)+o(1)}` for `r = ⌊(log N)^a⌋` and, if so, to determine `h(a)`.

## Result

Logarithms are natural.

**Theorem.** Let `r = r(N)` be integers with `3 ≤ r ≤ N` and `(log r)/(log log log N) → ∞`. Then

    log f_r(N) = (1 + o(1)) · log N · log r / (log r + log log N).

**Corollary.** For every fixed `a > 0`,

    f_r(N) = N^{a/(1+a) + o(1)}   with r = ⌊(log N)^a⌋.

So `h(a) = a/(1+a)`.

The proof is in [`proof.md`](proof.md). For the upper bound, remove the small prime factors and sort
the remaining integers by their number `k = θ log N/log log N` of prime factors. There are at most
`N^{θa+o(1)}` of them by the sunflower bound of Bell, Chueluecha and Warnke, and at most
`N^{1−θ+o(1)}` by counting. The two bounds meet at `θ = 1/(1+a)`.

Status label: PROVEN, using the published theorem of Bell, Chueluecha and Warnke. Here this means
that the Lean kernel checks the deduction from that theorem and that an AI referee confirmed the
written proof. It does not mean human peer review.

## What is new and earlier work

**Ours:**

- the upper bound `N^{a/(1+a)+o(1)}` for `r = ⌊(log N)^a⌋`, and with it the answer
  `h(a) = a/(1+a)` to the question of Abbott and Gardner;
- the asymptotic formula of the Theorem, for all `r` with `(log r)/(log log log N) → ∞` (for `r` a
  power of `N`, more was known; see below);
- the Lean formalization of both.

**Not ours:** the lower exponent `a/(1+a)`, the sunflower bound, the idea of splitting by the number
of prime factors, the reduction from gcds to sunflowers, and every result for fixed `r`.

Growing `r`:

- H. L. Abbott and B. Gardner, *An extremal problem in number theory*, Canad. Math. Bull. 10 (1967)
  173–177, [doi:10.4153/CMB-1967-015-8](https://doi.org/10.4153/CMB-1967-015-8). Theorem 1: for
  `r = ⌊(log N)^a⌋`, every `ε > 0` and large `N`,
  `N^{a/(1+a)−ε} < f_r(N) < N^{(2a+3)/(2a+4)+ε}`. Our lower bound uses their construction (products of
  one prime from each of several blocks of primes). For `r` a
  power of `N` they, and Abbott and Hanson below, quote a sharper result from Erdős's 1964 paper: for
  `r = ⌊N^a⌋` with `0 < a < 1`, `f_r(N) = (c_a + o(1)) N` with a constant `c_a` depending only on
  `a`. (That paper itself states, without proof, that a set of `CN` integers up to `N` contains
  `N^{ε_C}` integers with equal pairwise gcds.) In that range our formula gives only
  `f_r(N) = N^{1−o(1)}`.
- **The closest earlier upper bound:** H. L. Abbott and D. Hanson, *An extremal problem in number
  theory*, Bull. London Math. Soc. 2 (1970) 324–326,
  [doi:10.1112/blms/2.3.324](https://doi.org/10.1112/blms/2.3.324), prove
  `f_r(N) < N^{(a+1)/(a+2)+ε}` for `r = ⌊(log N)^a⌋`, and `f_r(N) < N^{1/2+ε}` for fixed `r`. The
  exponent `(a+1)/(a+2)` is larger than `a/(1+a)` for every `a > 0`; for `a = 1` they are `2/3` and
  `1/2`.

The ingredients:

- P. Erdős, *On a problem in elementary number theory and a combinatorial problem*, Math. Comp. 18
  (1964) 644–646, [PDF](https://users.renyi.hu/~p_erdos/1964-10.pdf): the problem, the link with
  sunflowers, and, for fixed `r`, the upper exponent `3/4` by counting integers with many prime
  factors.
- T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021) 112367,
  [arXiv:2009.09327](https://arxiv.org/abs/2009.09327): the sunflower bound that we use. It builds on
  R. Alweiss, S. Lovett, K. Wu and J. Zhang (2019) and A. Rao
  ([arXiv:1909.04774](https://arxiv.org/abs/1909.04774)).

Fixed `r` (the problem as posed):

- H. Sunder, S. Kumrawat and K. Cheri,
  [note of April 2026](https://github.com/HrishiS18/gcd-sunflower-paper):
  `log f_r(N) = O_r(log N · log log log N / log log N)`. T. Bloom observed in the
  [problem thread](https://www.erdosproblems.com/forum/thread/535) (29 April 2026) that this follows
  from Erdős's argument with the improved sunflower bounds.
- OpenAI, [*An exponential bound for sunflowers*](https://github.com/openai/math), 24 November 2026
  (preprint and Lean). This implies Erdős's conjectured bound `f_r(N) ≤ N^{C_r/log log N}`.
- Lean proofs of that implication:
  [LynnAnalytics/math](https://github.com/LynnAnalytics/math) (25 November 2026),
  [KitaKen1/erdos535-equal-pairwise-gcds](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds)
  (26 November 2026) and [plasma-ai/erdos-535](https://github.com/plasma-ai/erdos-535) (registered
  19 December 2026).
- The limit of `log f_r(N) · log log N / log N` for each fixed `r`:
  [DomTheDeveloper/math](https://github.com/DomTheDeveloper/math/blob/main/problems/rsa/papers/gcd-sunflowers/paper.md)
  (29 November 2026),
  [crabsatellite/erdos-535-equal-gcd-limit](https://github.com/crabsatellite/erdos-535-equal-gcd-limit)
  (3 December 2026) and plasma-ai/erdos-535. We found the encoding by prime powers and the cutoff
  just below `log N` independently, but these works have both and are earlier.

**The slowly growing range.** When `log r = o(log log N)`, the upper bound of the Theorem needs only the
sunflower bound and not the count. By our own hand check, which has not been audited, it follows in
a few lines from the fixed-`r` arguments above if the dependence on `r` is tracked. We did not find
it stated. The part for which we know no such short route is the upper bound for `r = ⌊(log N)^a⌋`,
`a > 0`.

**Limits of the search.** It ended on 26 December 2026 and covered the problem page and thread,
GitHub, arXiv and a local library. We did not search the papers that cite Abbott and Gardner, some
arXiv queries failed, many GitHub result lists were cut off, and we read only the statements of
several of the repositories. If you know of earlier work, please open an issue.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. The project is [`Erdos535/Main.lean`](Erdos535/Main.lean). Main
theorem:

```lean
theorem Erdos535.main (hBCW : BellChueluechaWarnke) :
    (∀ r : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 3 ≤ r N ∧ r N ≤ N) →
      Tendsto (fun N : ℕ => Real.log (r N) / Real.log (Real.log (Real.log N))) atTop atTop →
      Asymptotics.IsEquivalent atTop
        (fun N : ℕ => Real.log (f (r N) N))
        (fun N : ℕ => Real.log N * Real.log (r N) / (Real.log (r N) + Real.log (Real.log N)))) ∧
    (∀ a : ℝ, 0 < a → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
        (f ⌊Real.log N ^ a⌋₊ N : ℝ) = (N : ℝ) ^ ((a / (1 + a) : ℝ) + ε N))
```

The first part is the Theorem and the second part is the Corollary.

- **External hypothesis:** `Erdos535.main` is conditional on `BellChueluechaWarnke`, which is
  Theorem 1 of Bell, Chueluecha and Warnke
  ([arXiv:2009.09327v2](https://arxiv.org/abs/2009.09327v2)): there is a constant `C ≥ 4` such that
  for all integers `p, k ≥ 2`, every family of at least `(C p log k)^k` distinct `k`-element sets
  contains a sunflower with `p` petals. This theorem is published, but it is not in Mathlib and is
  not proved here. Only the upper bound uses it.
- **Without hypothesis:** `Erdos535.lower_half` is the lower bound: for every `δ > 0` and all large
  `N`, `log f_r(N) ≥ (1 − δ) log N · log r/(log r + log log N)`, under the same conditions on `r`.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` for both theorems. There is no `sorry` in
  the project. `#print axioms` lists axioms only; the hypothesis `BellChueluechaWarnke` is visible in
  the statement of the theorem.

To see exactly what is claimed, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean). It imports only Mathlib,
restates all definitions, and states the two theorems as `Headline.main` and `Headline.lower_half`,
with `sorry` in place of the proofs. [`Solution.lean`](comparator/Headline/Solution.lean) proves the
same statements from the project.

Build, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # the project
comparator/check-conformance.sh    # Challenge and Solution, and the axiom audit
```

To run the comparator, which checks that the statements agree, checks the axioms, and replays the
proofs in the Lean kernel and in nanoda, follow [`comparator/README.md`](comparator/README.md). The
workflow [`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) does the same in CI.

## How this was produced and checked

- AI agents (Anthropic Claude models) wrote the proof, on 24 December 2026, during a sweep of the
  Erdős problems, and the Lean formalization, on 26 December 2026.
- An AI referee agent from the same model family checked the written proof line by line. Its report is
  [`referee/0535-proof1.json`](referee/0535-proof1.json), with verdict `confirmed`. Paths that begin
  with `work/0535/` in the report refer to the root of this repository. The report does not cover the
  Lean code and did not settle novelty. When the Lean formalization was added to this repository,
  `proof.md` was changed only in its references to earlier work and in its label line.
- There has been no human peer review.

Supporting programs, which are numerical checks and not part of the proof (run with
`uv run <file>`):

- `check_small_cases.py`: the encoding on all triples up to 40, the block construction for
  `r = 3, 4, 5`, and the count of Lemma 3 for `N = 200000`.
- `ref1_checks.py`: the referee's checks, including exact values of `f_r(N)` for `r ≤ 6`, `N ≤ 36`.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code. The Lean code is MIT.
