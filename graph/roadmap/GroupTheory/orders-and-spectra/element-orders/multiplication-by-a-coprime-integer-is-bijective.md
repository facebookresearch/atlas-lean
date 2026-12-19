# Multiplication by an integer coprime to the group order is a bijection

Let $G$ be a group, written additively, and let $|G|$ be its number of elements if $G$ is finite and $0$ if $G$ is infinite. If a natural number $n$ is coprime to $|G|$, then the map $g\mapsto ng$ is a bijection from $G$ to itself. For infinite $G$ the hypothesis holds only for $n=1$.

## Remarks

The source's claims beyond the statement above.

- Lauter and Stange use the case $n=2$ for an elliptic curve over a finite field $\mathbb F_q$ with $\#E(\mathbb F_q)$ odd: every point $S\in E(\mathbb F_q)$ is $[2]H$ for exactly one $H\in E(\mathbb F_q)$ (§7, proof of Proposition 2, p. 324).

## Sources

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Nat.Coprime.nsmul_right_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1265-L1268 "Nat.Coprime.nsmul_right_bijective"), the additive form of `Nat.Coprime.pow_left_bijective`.

Source: K. E. Lauter and K. E. Stange, [*The Elliptic Curve Discrete Logarithm Problem and Equivalent Hard Problems for Elliptic Divisibility Sequences*](https://doi.org/10.1007/978-3-642-04159-4_20), SAC 2008, LNCS 5381 (2009), §7, proof of Proposition 2 (p. 324), for the remark.
