# Catalan Reciprocal Sum frac Part inj holds

Resolved true: The OEIS conjecture (Z.-W. Sun, 2015): 'All the rational numbers Sum_{i=j..k}
1/a(i) with 0 < min{2,k} <= j <= k have pairwise distinct fractional parts'. It matches
IndexCond (1 <= k, min 2 k <= j <= k). formal-conjectures tags it research solved, with a public
formal proof found by the arXiv:2605.22763 methods. A short elementary proof also checks out:
C_{i+1}/C_i >= 5/2 for i >= 2, so the tail after j sums to at most (2/3)/C_j. Hence every sum
with j >= 2 is < 1 and equals its fractional part, sums are injective in (j,k), and (1,1) gives
fractional part 0 while every other sum is positive. The OEIS page still says 'Conjecture'. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- OEIS A000108, comment by Zhi-Wei Sun (24 Sep 2015), https://oeis.org/A000108; formal-conjectures OEIS/108.lean, catalanReciprocalSum_fracPart_inj, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108.lean; public WIP formal proof (fork), https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/108.wip.lean#L255; G. Tsoukalas et al., Advancing Mathematics Research with AI-Driven Formal Proof Search, arXiv:2605.22763v2, https://arxiv.org/abs/2605.22763. Moved from `OpenConjectures/NumberTheory/OeisA000108`.
