# Almost-sure spectrum of the planar Anderson operator

Fix $h>0$. On $\mathbb Z^2$ choose independent real site potentials $V_{i,j}$ with common law $\operatorname{Leb}|_{[-h,h]}/(2h)$. The proposed spectral equality is for almost every entire configuration under this product law. For such a configuration there is a bounded self-adjoint operator $H$ on $\ell^2(\mathbb Z^2;\mathbb C)$ with

$$
(Hu)_{i,j}=u_{i+1,j}+u_{i-1,j}+u_{i,j+1}+u_{i,j-1}+V_{i,j}u_{i,j}
$$

for every $u$ and every site, and its spectrum in the complex bounded-operator algebra is exactly $\{z\in\mathbb C:\operatorname{Im}z=0,\ -4-h\le \operatorname{Re}z\le4+h\}$. The same operator satisfies both the coordinate formula and the spectral equality. The hopping convention is the adjacency operator, **not** the Laplacian shifted by a diagonal constant. Equality of the spectral set does not state pure point spectral type, eigenfunction decay, or localization. The potential law is uniform, not Bernoulli.

## Depends on

- [Bounded self-adjoint realization](anderson-operator-exists-ae.md): the operator $H$ whose spectrum the statement gives

## Proof depends on

- [Bounded self-adjoint realization](anderson-operator-exists-ae.md)
- [Approximate eigenvalues belong to the spectrum](../../Analysis/operator-theory/spectral-theory/approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md)
- [Spectrum of a bounded self-adjoint operator](../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/self-adjoint-spectrum-subset-icc.md)
- [Discrete Laplacian on the integer lattice](electronic-models-in-solids/random-lattice-schrodinger-operators/discrete-laplacian-on-the-integer-lattice.md)
- [Spectrum of the discrete Laplacian](electronic-models-in-solids/random-lattice-schrodinger-operators/spectrum-of-the-discrete-laplacian.md)
- [Support of the single-site distribution](electronic-models-in-solids/random-lattice-schrodinger-operators/support-of-the-single-site-distribution.md)
- [Almost-sure recurrence of finite potential patterns](electronic-models-in-solids/random-lattice-schrodinger-operators/almost-sure-recurrence-of-finite-potential-patterns.md)
- [Translation invariance of the discrete Laplacian](electronic-models-in-solids/random-lattice-schrodinger-operators/translation-invariance-of-the-discrete-laplacian.md)
- [Spectrum of a diagonal operator](../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md)
- [Approximate eigenvalue of an operator](../../Analysis/operator-theory/spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../Probability/foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Expansion

- Prove that every point of the spectrum of the [discrete Laplacian](electronic-models-in-solids/random-lattice-schrodinger-operators/discrete-laplacian-on-the-integer-lattice.md) on $\ell^2(\mathbb Z^2)$ is an [approximate eigenvalue](../../Analysis/operator-theory/spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md) with finitely supported approximate eigenvectors (used without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.4, proof of Theorem 3.9).
- Prove that $H=4I-(H_0+V')$ with $V'=-V$ (not covered in Kirsch, 2007, arXiv:0709.3707v1, §3.4).
- Prove that the site values of $-V$ are independent with common law $\operatorname{Leb}|_{[-h,h]}/(2h)$ (not covered in Kirsch, 2007, arXiv:0709.3707v1, §3.4).
- Prove that $|\langle Hu,u\rangle|\le(4+h)\|u\|^2$ for every $u\in\ell^2(\mathbb Z^2;\mathbb C)$ (not covered in Kirsch, 2007, arXiv:0709.3707v1, §3.4).

## Sources

- W. Kirsch, [*An Invitation to Random Schrödinger Operators*, Theorem 3.9](https://arxiv.org/pdf/0709.3707v1), gives the almost-sure spectrum $[0,4d]+\operatorname{supp}P_0$ for the discrete Laplacian plus an independent identically distributed potential. To translate conventions in dimension $d=2$, write $A$ for the four-neighbor adjacency operator: Kirsch's free operator is $4I-A$. Multiplication by $(-1)^{i+j}$ reverses the sign of $A$ and commutes with the potential, so subtracting $4I$ gives the adjacency convention here. For the uniform law the support is $[-h,h]$. This theorem concerns the spectral set, not its type.
- OpenAI, [Comparator statement and definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarAndersonSpectrum.lean#L11-L29) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/261.md).
- OpenAI, [Pure-Point Spectrum for the Two-Dimensional Anderson Model at Every Positive Disorder](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Pure-Point-Spectrum-for-the-Two-Dimensional-Anderson-Model-at-Every-Positive-Disorder-September-23-2026/paper.pdf) (September 23, 2026), accompanying preprint. The comparator above specifies the selected formal scope.
- arXiv:0709.3707v1 (2007), read; published as W. Kirsch, *An invitation to random Schrödinger operators*, Panoramas et Synthèses 25 (2008), 1–119.
