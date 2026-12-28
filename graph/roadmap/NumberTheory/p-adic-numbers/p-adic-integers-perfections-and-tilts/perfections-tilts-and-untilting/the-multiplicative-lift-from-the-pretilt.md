# The multiplicative lift from the pretilt

Let $p$ be a prime and $O$ a commutative ring in which $p$ is not a unit. Assume $O$ is separated and complete for the powers of the ideal $pO$. Its pretilt consists of sequences $x=(x_0,x_1,\ldots)$ in $O/pO$ with $x_{n+1}^{p}=x_n$. The untilt map sends $x$ to an element $x^\sharp$ of $O$: choose a lift $a_n\in O$ of each $x_n$ and take the $p$-adic limit of $a_n^{p^n}$. This is a multiplicative map preserving one, not an assertion that addition is preserved.

Source: Mathlib, [`PreTilt.untilt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Perfectoid/Untilt.lean#L49 "PreTilt.untilt").
