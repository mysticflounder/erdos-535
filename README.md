# Sets without r equal pairwise gcds, with r growing (a variant of Erdős Problem #535)

Problem page: https://www.erdosproblems.com/535

Let `f_r(N)` be the largest size of a subset of `{1, …, N}` in which no `r` elements have the same
pairwise greatest common divisor. This repository treats `r = r(N)` growing with `N`, and contains a
paper ([`paper/erdos-535.pdf`](paper/erdos-535.pdf)) and a Lean 4 formalization that is conditional
on one published theorem. The work was written by AI agents and has had no human review.

This is a variant. The problem as posed has `r` fixed, and others have treated it (see below).
Logarithms are natural.

## Earlier and concurrent work

### Growing r

- **Abbott and Gardner (1967)**, *An extremal problem in number theory*, Canad. Math. Bull. 10,
  173–177, [doi:10.4153/CMB-1967-015-8](https://doi.org/10.4153/CMB-1967-015-8). For
  `r = ⌊(log N)^a⌋`, every `ε > 0` and large `N`, Theorem 1 gives
  `N^{a/(1+a)−ε} < f_r(N) < N^{(2a+3)/(2a+4)+ε}`. On p. 174 they ask whether `f_r(N) = N^{h(a)}`,
  up to a factor `N^{o(1)}`, and what `h(a)` is.
- **B. Gardner (1967)**, *Some combinatorial theorems with an application to a problem in number
  theory*, MA thesis, Memorial University of Newfoundland,
  [library record](https://research.library.mun.ca/7133/). It contains the same theorem and states
  that `h(a)` could not be determined. Its Theorem 3.1.3 proves `f_r(N) = (c_a + o(1)) N` for
  `r = ⌊N^a⌋`, `0 < a < 1`, with `c_a` depending only on `a`.
- **Abbott and Hanson (1970)**, *An extremal problem in number theory*, Bull. London Math. Soc. 2,
  324–326, [doi:10.1112/blms/2.3.324](https://doi.org/10.1112/blms/2.3.324):
  `f_r(N) < N^{(a+1)/(a+2)+ε}` for `r = ⌊(log N)^a⌋`, and `f_r(N) < N^{1/2+ε}` for fixed `r`. This is
  the best earlier upper exponent that we found.

### Ingredients

- **Erdős (1964)**, Math. Comp. 18, 644–646,
  [PDF](https://users.renyi.hu/~p_erdos/1964-10.pdf): the problem, the link with sunflowers, the
  split of the integers by their number of prime factors (giving the upper exponent `3/4` for fixed
  `r`), and a sketch of the removal of small prime factors.
- **Sunder, Kumrawat and Cheri (April 2026)**,
  [note](https://github.com/HrishiS18/gcd-sunflower-paper): the encoding of gcds by intersections of
  sets of prime powers.
- **Bell, Chueluecha and Warnke (2021)**, *Note on sunflowers*, Discrete Math. 344, 112367,
  [arXiv:2009.09327](https://arxiv.org/abs/2009.09327): the sunflower bound that is used here. It
  builds on work of Alweiss, Lovett, Wu and Zhang (2019) and of Rao.

### Fixed r (the problem as posed)

- Sunder, Kumrawat and Cheri (April 2026):
  `log f_r(N) = O_r(log N · log log log N / log log N)`. T. Bloom noted in the
  [problem thread](https://www.erdosproblems.com/forum/thread/535) that this follows from Erdős's
  argument with the improved sunflower bounds.
- OpenAI, [*An exponential bound for sunflowers*](https://github.com/openai/math), 24 November 2026
  (preprint and Lean). This implies Erdős's conjectured bound `f_r(N) ≤ N^{C_r/log log N}`.
- Public Lean proofs of that implication:
  [LynnAnalytics/math](https://github.com/LynnAnalytics/math) (25 November 2026),
  [KitaKen1/erdos535-equal-pairwise-gcds](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds)
  (26 November 2026) and [plasma-ai/erdos-535](https://github.com/plasma-ai/erdos-535).
- The limit of `log f_r(N) · log log N / log N` for each fixed `r`:
  [DomTheDeveloper/math](https://github.com/DomTheDeveloper/math/blob/main/problems/rsa/papers/gcd-sunflowers/paper.md)
  (29 November 2026),
  [crabsatellite/erdos-535-equal-gcd-limit](https://github.com/crabsatellite/erdos-535-equal-gcd-limit)
  (3 December 2026) and plasma-ai/erdos-535 (registered 19 December 2026). These works use the
  encoding by prime powers and a cutoff below `log N`, and they are earlier than this one.

## What this repository adds

**Theorem.** Let `r = r(N)` be integers with `3 ≤ r ≤ N` and `(log r)/(log log log N) → ∞`. Then

    log f_r(N) = (1 + o(1)) · log N · log r / (log r + log log N).

**Corollary.** For every fixed `a > 0`,

    f_r(N) = N^{a/(1+a) + o(1)}   with r = ⌊(log N)^a⌋.

So `h(a) = a/(1+a)`.

| Statement | Label | Relation to earlier work |
| --- | --- | --- |
| Upper bound `N^{a/(1+a)+o(1)}` for `r = ⌊(log N)^a⌋`, hence `h(a) = a/(1+a)` | PROVEN | not found stated before |
| Upper bound of the Theorem when `log r = O(log log N)` | PROVEN | not found stated before; all the steps of the method are earlier |
| Lower bound of the Theorem and of the Corollary | PROVEN | not ours: Abbott and Gardner's construction |
| Formula of the Theorem when `(log r)/(log log N) → ∞` (it reads `(1+o(1)) log N`) | PROVEN | already follows from Abbott and Gardner's lower bound and monotonicity of `f_r` in `r` |
| Lean formalization of the Theorem and the Corollary | PROVEN, conditional on Bell–Chueluecha–Warnke (Lean kernel) | we found no earlier one |

PROVEN here means: proved using the published theorem of Bell, Chueluecha and Warnke, the deduction
checked by the Lean kernel, and the written proof in [`proof.md`](proof.md) checked by an AI
referee. It does not mean human peer review.

**Method.** Remove the small prime factors and sort the remaining integers by their number
`k = θ log N/log log N` of prime factors. An `r`-good set has at most `N^{θa+o(1)}` of them, by the
sunflower bound, and there are at most `N^{1−θ+o(1)}` of them in total. The two bounds meet at
`θ = 1/(1+a)`. This is the split of Erdős and of Abbott and Hanson by the number of prime factors,
with the Bell–Chueluecha–Warnke bound in place of the Erdős–Rado theorem, after removing small
primes. We did not find the resulting statement in the literature. When `log r = o(log log N)` the
count is not needed: the upper bound is then the fixed-`r` argument of Sunder, Kumrawat and Cheri
with the dependence on `r` kept.

**Search.** The search for earlier work ended on 29 December 2026. It covered the problem page and
thread, the works citing Abbott and Gardner that are listed by OpenAlex, Semantic Scholar and zbMATH,
arXiv, GitHub, Zenodo, HAL, aiXiv, OEIS, several preprint and theorem-search services and a local
library. It did not cover MathSciNet or Google Scholar citation lists. We did not obtain Abbott's
1965 PhD thesis or Erdős's 1966 article in Mat. Lapok 17; arXiv was searched by metadata only;
GitHub code-search results are truncated; and of several 2026 repositories we read only statements
and READMEs. If you know of earlier work, please open an issue.

## Paper

[`paper/erdos-535.pdf`](paper/erdos-535.pdf), source
[`paper/erdos-535.tex`](paper/erdos-535.tex). Build with a TeX distribution that has `latexmk`:

```bash
cd paper && latexmk -pdf erdos-535.tex
```

[`proof.md`](proof.md) is the earlier written proof, which the AI referee checked. The paper follows
the organisation of the Lean proof, which treats the upper bound uniformly instead of in two cases.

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

- **External hypothesis.** `Erdos535.main` is conditional on `BellChueluechaWarnke`: there is a
  constant `C ≥ 4` such that for all integers `p, k ≥ 2`, every family of at least `(C p log k)^k`
  distinct `k`-element sets contains a sunflower with `p` petals. This is Theorem 1 of
  [arXiv:2009.09327v2](https://arxiv.org/abs/2009.09327v2). It is not in Mathlib and is not proved
  here. Only the upper bound uses it. A Lean proof of this bound was merged into
  [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/pull/41684) on
  19 December 2026; we have not built or checked it, and this project does not use it.
- **Without hypothesis.** `Erdos535.lower_half` is the lower bound: for every `δ > 0` and all large
  `N`, `log f_r(N) ≥ (1 − δ) log N · log r/(log r + log log N)`, under the same conditions on `r`.
- **Axioms.** `propext`, `Classical.choice`, `Quot.sound` for both theorems. There is no `sorry` in
  the project. `#print axioms` lists axioms only; the hypothesis `BellChueluechaWarnke` is visible in
  the statement of the theorem.
- **Not formalized.** The Bell–Chueluecha–Warnke theorem, the statements about earlier work, and the
  paper's remark on the Erdős–Rado bound.

To see exactly what is claimed, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean). It imports only Mathlib,
restates all definitions, and states the two theorems as `Headline.main` and `Headline.lower_half`,
with `sorry` in place of the proofs. [`Solution.lean`](comparator/Headline/Solution.lean) proves the
same statements from the project.

### Build and check

With [elan](https://github.com/leanprover/elan) installed, from the root of the repository:

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # the project
comparator/check-conformance.sh    # builds Challenge and Solution, and audits the axioms
```

To run the comparator, which checks that the statements agree, checks the axioms, and replays the
proofs in the Lean kernel and in nanoda, follow [`comparator/README.md`](comparator/README.md). The
workflow [`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) runs both checks.

## How this was produced and checked

- AI agents (Anthropic Claude models) wrote the proof on 24 December 2026, the Lean formalization on
  26 December 2026, and the paper on 29 December 2026.
- An AI referee agent from the same model family checked [`proof.md`](proof.md) line by line. Its
  report is [`referee/0535-proof1.json`](referee/0535-proof1.json), with verdict `confirmed`. Paths
  that begin with `work/0535/` in the report refer to the root of this repository. The report does
  not cover the Lean code or the paper and did not settle novelty. Since the report, `proof.md` has
  been changed only in its references to earlier work, its label line, the note on its relation to
  the paper and one sentence of the closing remark.
- There has been no human review.

Supporting programs, which are numerical checks and not part of the proof (EMPIRICALLY VERIFIED for
the ranges they test; run with [`uv`](https://docs.astral.sh/uv/), `uv run <file>`):

- `check_small_cases.py`: the encoding on all triples up to 40, the block construction for
  `r = 3, 4, 5`, and the count of the rough integers (Lemma 3 of `proof.md`) for `N = 200000`.
- `ref1_checks.py`: the referee's checks, including exact values of `f_r(N)` for `r ≤ 6`, `N ≤ 36`.

## How to cite

DOI (all versions): [10.5281/zenodo.25783055](https://doi.org/10.5281/zenodo.25783055).

See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos535,
  author       = {McKenna, Adam},
  title        = {Sets without $r$ equal pairwise gcds when $r$ grows with $N$},
  year         = {2026},
  doi          = {10.5281/zenodo.25783055},
  howpublished = {\url{https://github.com/mysticflounder/erdos-535}},
  note         = {Manuscript and Lean formalization, version 1.0.0}
}
```

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, including the paper; MIT for code, including
all Lean code.
