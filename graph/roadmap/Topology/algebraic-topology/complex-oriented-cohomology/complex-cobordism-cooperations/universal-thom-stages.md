# Homology and stabilization of the universal Thom stages

Let $E$ be a homotopy commutative ring spectrum with complex orientation
$t$ and coefficient ring $R=\pi_*E$. For the universal complex $n$-plane
bundle $\gamma_n$ on $BU(n)$, put

$$
M_n=\Sigma^{-2n}\Sigma^\infty\operatorname{Th}(\gamma_n),
\qquad E_q(M_n)=\pi_q(E\wedge M_n).
$$

Here $M_0$ is the sphere spectrum and $M_1$ is identified with
$\Sigma^{-2}\Sigma^\infty\mathbb{CP}^\infty$ using the universal line $\mathcal O(1)$.
In $E_*(M_1)$ take the basis $b_i$ for $i\geq 0$ dual to the powers
$t^{i+1}$ in reduced projective-space cohomology, with the shift shown
above. Thus $|b_i|=2i$.

For every $n\geq 0$ the Thom identification and the symmetric power
description of the homology of $BU(n)$ give graded $R$-module isomorphisms

$$
\widetilde E_{*+2n}(\operatorname{Th}(\gamma_n))
= E_*(M_n) \cong E_*(BU(n))
\cong \operatorname{Sym}^n_R\!\left(\bigoplus_{i\geq 0} R b_i\right).
$$

The symmetric power here consists of monomials of length $n$ and their
$R$-linear combinations. Stabilization $M_n\to M_{n+1}$, which adds a
trivial complex line, acts by multiplication by $b_0$. In particular,
the unit at stage zero maps to $b_0$ at stage one.

## Depends on

- [Classifying complex vector bundles](../complex-vector-bundle-classification.md)
- [Thom space of a complex vector bundle](../thom-space.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Suspension spectra](../../stable-homotopy-theory/suspension-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [Complex oriented homology of unitary classifying spaces](homology-of-bu.md)

## Proof depends on

- [Thom isomorphism for complex bundles](../thom-isomorphism.md), for the multiplicative Thom classes and the normalization on a trivial line. The homology comparison for the universal bundles is part of the statement here.

## Sources

- Jacob Lurie, [*Complex Bordism*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture5.pdf), Harvard Math 252x, Lecture 5 (4 February 2010), p. 2, Proposition 6, its direct-sum and trivial-line formulas, and Definition 7.
- Jacob Lurie, [*MU and Complex Orientations*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture6.pdf), Harvard Math 252x, Lecture 6 (4 February 2010), p. 1, Examples 1–2 and Remarks 3–4.
- Jacob Lurie, [*The Homology of MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture7.pdf), Harvard Math 252x, Lecture 7 (9 February 2010), p. 1, the calculation of the stages and transition maps preceding Proposition 2.
