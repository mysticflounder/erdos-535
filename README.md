# Erdős Problem #535: a result from the December 2026 sweep

Problem page: https://www.erdosproblems.com/535

## The problem (as stated on the problem page)

Let $r\geq 3$ , and let $f_r(N)$ denote the size of the largest subset of $\{1,\ldots,N\}$ such that no subset of size $r$ has the same pairwise greatest common divisor between all elements. Estimate $f_r(N)$ .

## Result

PROVEN (variant with r growing, not the original problem): if 3 <= r = r(N) <= N and (log r)/(log log log N) -> infinity, then log f_r(N) = (1+o(1)) log N * log r/(log r + log log N). In particular f_r(N) = N^{a/(1+a)+o(1)} for r = floor((log N)^a) and every fixed a > 0.

Outcome type: `partial_result`. Problem status after this sweep: `SOLVED`.
Tractability grade of what remains: `resolved`.

The full proof is in [`proof.md`](proof.md). Supporting programs and certificates, if any, are in this repository.

## How this was produced and checked

- The proof was written by an AI agent (claude-opus-5-6, Anthropic) during an automated sweep of the Erdős problems on 2026-12-24.
- It was then checked line by line by independent AI referee agents (same model family), whose reports are included:
- `referee/0535-proof1.json`: verdict **confirmed**, scope `special_case_or_variant`
- No human has refereed this proof. "PROVEN" above means that every AI referee confirmed it; it is not peer review.
- The referees searched for earlier work (local library, arXiv, the web, the problem page where reachable); their reports name no earlier source for this result. Those searches were not exhaustive. If you know of earlier work, please open an issue.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code.
