# Binding a probability mass function to a family of discrete laws

Given a probability mass function $p$ on a type $A$ and a probability mass function $f(a)$ on $B$ for each $a∈A$, their bind assigns $b∈B$ the sum over $a$ of $p(a)f(a)(b)$. The masses are extended nonnegative reals and the sum is the unordered sum over all of $A$. The result is a probability mass function on $B$: its masses sum to one.

Source: Mathlib, [`PMF.bind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProbabilityMassFunction/Monad.lean#L104 "PMF.bind").
