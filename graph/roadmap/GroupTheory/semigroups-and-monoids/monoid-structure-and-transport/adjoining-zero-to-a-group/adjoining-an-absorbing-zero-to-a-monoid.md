# Adjoining an absorbing zero to a monoid

Let $M$ be a monoid with identity $1$. Form the disjoint union $M^0=M\sqcup\{0\}$, so that $0$ is a new element even if $M$ already has an absorbing element.

Then $M^0$ is a monoid with zero. Its identity is the original $1$, two elements of $M$ multiply as in $M$, and $0x=x0=0$ for every $x\in M^0$. Natural powers on $M$ are unchanged, while $0^0=1$ and $0^n=0$ for every positive integer $n$.

## Sources

- Mathlib, [`WithZero.instMonoidWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L214-L221), with the [identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L49-L55), [multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L64-L72) and [natural powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L201-L210).
