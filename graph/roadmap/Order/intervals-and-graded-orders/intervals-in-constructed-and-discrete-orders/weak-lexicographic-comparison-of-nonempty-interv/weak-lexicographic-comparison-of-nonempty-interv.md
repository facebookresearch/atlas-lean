# Weak lexicographic comparison of nonempty intervals

For a type with strict and weak comparison, nonempty intervals $x,y$ satisfy $x\le y$ in the lexicographic order precisely when the left endpoint of $y$ is strictly below that of $x$, or the left endpoints coincide and the right endpoint of $x$ is at most that of $y$.

## Sources

- Mathlib, [`NonemptyInterval.toLex_le_toLex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Lex.lean#L37 "NonemptyInterval.toLex_le_toLex").
