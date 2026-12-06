# Conditional 1/5 bound for 3-term progressions

Status: draft, conditional on Hypothesis (H). Not refereed, not yet Lean-verified. Feedback welcome.

## Claim (conditional)

If Conjecture H holds for uniform sets on odd cyclic groups, with an absolute constant C_H, then every 3-AP-free subset of {1, ..., n} has size at most

    n * exp(-c * (log n / log log n)^(1/5)).

Hypothesis (H) is open. See `conditional-one-fifth.md` for the exact statement and proof.

## Builds on

- Raghavan, arXiv:2603.27045v3 (Section 4, Appendix A)
- Fei, arXiv:2611.38354v1 (Definition 2.3, posterior kernel D(mu, r))

## Files

- `conditional-one-fifth.md`: the proof draft (Gemini swarm, internally audited)
- `lean-notes.md`: notes on how to formalize it
- `check/`: Grok's independent second read (in progress)
- `lean/`: Lean 4 files for the finite steps (in progress)

## Check status

| Item | Status |
|---|---|
| Swarm internal audit | done (by Gemini swarm) |
| Independent second read (Grok) | in progress |
| Lean of finite steps | in progress |
| Literature and X novelty sweep | in progress |
| Hypothesis (H) | open; proved for several special families, no counterexample found in exact tests |
