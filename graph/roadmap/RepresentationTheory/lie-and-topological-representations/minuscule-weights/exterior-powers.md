# Positive exterior powers of the defining representation

Let $n\ge 1$ and $m\ge 1$ be integers, and let $V=\mathbb C^n$ be the [standard representation](../../../GroupTheory/linear-groups/general-linear-groups/std-rep.md) of $\mathrm{GL}_n(\mathbb C)$. Write $V^{\otimes m}$ for the $m$-fold tensor product over $\mathbb C$. A transposition interchanges two tensor factors and leaves the others fixed. Define

$$
W_m=\operatorname{span}_{\mathbb C}\{T\in V^{\otimes m}:s(T)=T\text{ for some transposition }s\}.
$$

The $m$-th exterior power is the quotient

$$
\bigwedge^m V=V^{\otimes m}/W_m.
$$

Its action is $g\cdot[T]=[g^{\otimes m}T]$, where $[T]$ denotes the class of $T$ in the quotient and $g^{\otimes m}$ acts by $g$ on each tensor factor.

## Depends on

- [Std Rep](../../../GroupTheory/linear-groups/general-linear-groups/std-rep.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Exterior Power Functor](../../../Algebra/not-yet-classified/exterior-power/exterior-power-functor.md)

## Proof depends on

None.

## Expansion

Define the $m$-fold tensor product $V^{\otimes m}$ of a complex vector space over $\mathbb C$ (as used in Etingof et al., §4.18).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, [*Introduction to Representation Theory*](https://arxiv.org/pdf/0901.0827v5), Student Mathematical Library, vol. 59, Amer. Math. Soc., Providence, RI, 2011, doi:10.1090/stml/059; Problem 1.49(d), PDF p. 18, in the arXiv version cited above.
- S. Okada, [*Pieri rules for classical groups and equinumeration between generalized oscillating tableaux and semistandard tableaux*](https://arxiv.org/pdf/1606.02375v1), Electron. J. Combin. 23(4) (2016), Paper P4.43, doi:10.37236/6214; §2.2, p. 4 (exterior powers of the defining representation), in the arXiv version cited above.
