# Λ = 0 for the de Bruijn–Newman constant, as a statement

The statement that the de Bruijn–Newman
constant `deBruijnNewmanConstant`, the infimum of the real numbers $\lambda$ such that every zero of
the de Bruijn–Newman deformation $H_\lambda$ is real (taken in $\mathbb{R}$, and $0$ when that set
is empty or not bounded below), equals $0$ (`conjecture`).

As of 7 December 2026, this statement is not proved here. Mathlib's `RiemannHypothesis` has a Lean
proof outside this library (the theorem `riemannHypothesis` of Levent Alpöge's Lean library of 20
November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here).

**The source's claims beyond the statement above.** Rodgers and Tao (Forum Math. Pi 8 (2020), e6;
quoted as rendered in arXiv:1801.05914v5) state as Theorem 1: "One has $\Lambda\geq 0$." In §1 they
write: "The Riemann hypothesis is then clearly equivalent to the upper bound $\Lambda\leq 0$."

## Sources

- B. Rodgers, T. Tao, 'The De Bruijn-Newman constant is non-negative', Forum Math. Pi 8 (2020) e6; arXiv:1801.05914: eqs. (1)-(4), Newman threshold property, 'The Riemann hypothesis is then clearly equivalent to the upper bound Λ ≤ 0', Theorem 1 (Λ ≥ 0), https://arxiv.org/abs/1801.05914; L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
