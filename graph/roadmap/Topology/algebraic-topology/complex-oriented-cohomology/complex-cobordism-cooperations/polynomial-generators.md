# Polynomial generators for the homology of complex cobordism

Let $E$ be a homotopy commutative ring spectrum with complex orientation
$t$. Write $R=\pi_*E$ and $E_*(MU)=\pi_*(E\wedge MU)$, with $R$ acting
through the first factor. For $i\geq 0$ let $b_i^E$ be the image of the
class dual to $t^{i+1}$ under the map

$$
\widetilde E_{2i+2}(\mathbb{CP}^\infty)\longrightarrow E_{2i}(MU)
$$

induced by the stable map representing the universal orientation
$\Sigma^\infty\mathbb{CP}^\infty\to\Sigma^2 MU$. Then $b_0^E=1$,
and sending $B_i$ to $b_i^E$ gives an isomorphism of graded $R$-algebras

$$
R[B_1,B_2,\ldots]\xrightarrow{\ \cong\ }E_*(MU),\qquad |B_i|=2i.
$$

For $E=MU$ with its universal orientation, set $A=MU_*=\pi_*MU$ and
$b_i=b_i^{MU}$. This presents the cooperations $\Gamma=MU_*MU$ as
$A[b_1,b_2,\ldots]$ via the left unit $A\to\Gamma$.

## Depends on

- [Complex cobordism](../complex-cobordism.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Complex oriented homology of unitary classifying spaces](homology-of-bu.md), for the basis dual to the powers of the orientation.

## Proof depends on

- [Homology and stabilization of the universal Thom stages](universal-thom-stages.md)

## Sources

- Jacob Lurie, [*The Homology of MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture7.pdf), Harvard Math 252x, Lecture 7 (9 February 2010), p. 1, Proposition 2 and the direct-limit calculation preceding it.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., revision of 29 April 2026, p. 106, the definition of $b_i^E$ and Lemma 4.1.7; pp. 107–108, the specialization to $MU$ preceding Theorem 4.1.11.
