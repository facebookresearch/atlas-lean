# Full two-particle Coulomb spectrum with free center

For $\gamma\in\mathbb R$ let $H=-\Delta_{x_1}-\Delta_{x_2}-\gamma/|x_1-x_2|$ on $H^2(\mathbb R^6)\subset L^2(\mathbb R^6)$. The spectrum and essential spectrum of this two-particle operator coincide:

$$\sigma(H)=\sigma_{\rm ess}(H)=[E_*,\infty),\qquad E_*=\begin{cases}-\gamma^2/8,&\gamma>0,\\0,&\gamma\le0.\end{cases}$$

Essential spectrum here means the spectrum after removal of isolated eigenvalues of finite multiplicity. The threshold concerns the full six-dimensional operator, not the discrete energy levels of its attractive relative-coordinate factor.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Orthogonal coordinate split for two Coulomb particles](orthogonal-coordinate-split-for-two-coulomb-particles.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Relative bound and noncompactness of the pair potential](relative-bound-and-noncompactness-of-the-pair-potential.md): the sum is self-adjoint and semibounded on the stated domain; noncompactness alone would not identify its essential spectrum.
- [Dense factor spans generate a dense completed tensor span](../../../Analysis/hilbert-spaces/hilbert-tensor-products/dense-span-completed-tmul.md): it suffices to test the uniformly norm-bounded products against elementary tensors. Only the center sequence must tend weakly to zero; the relative sequence is normalized but need not tend weakly to zero. For attraction one may keep a relative ground state fixed; otherwise use unit approximate eigenvectors at zero.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): for product wave functions the squared norm and inner product factor into those on the center and relative coordinates. The two terms in the tensor-sum residual therefore tend to zero when both one-body residuals do.
- [Spectrum of the three-dimensional hydrogen operator](../bound-states-of-the-radial-coulomb-equation/spectrum-of-the-three-dimensional-hydrogen-operator.md)
- [Weyl sequences at the boundary of the resolvent set of a closed operator](../../../Analysis/operator-theory/spectral-theory/approximate-point-spectrum/unit-residual-sequences-at-the-boundary-of-the-resolvent-set.md)
- [Lower bound for a symmetric Hilbert-space operator](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)

## Expansion

Attach the free essential spectrum (7.33), the one-body Coulomb spectral bottom and its ordinary unit approximate eigenvectors (Lemma 2.17), and the product-domain and lower-bound steps for the tensor sum, followed by the singular Weyl criterion (Lemma 6.17), in the proof of (11.5), p. 276.

- Prove that the one-body operator $-\Delta_{y_2}-\gamma/(\sqrt2|y_2|)$, an instance of the [hydrogen operator](../bound-states-of-the-radial-coulomb-equation/spectrum-of-the-three-dimensional-hydrogen-operator.md) with coupling $\gamma/\sqrt2$ when $\gamma>0$, has $\inf\sigma=\lambda_0$, with $\lambda_0=-\gamma^2/8$ for $\gamma>0$ and $\lambda_0=0$ for $\gamma\le0$ (stated without proof in Teschl, 2014, §11.1, p. 276, with §10.2, p. 259).
- Prove that the product of a [Weyl sequence](../../../Analysis/operator-theory/spectral-theory/approximate-point-spectrum/unit-residual-sequences-at-the-boundary-of-the-resolvent-set.md) of $-\Delta_{y_1}$ at $\lambda\ge0$ and a Weyl sequence of the one-body operator at $\lambda_0$ is a Weyl sequence of the full operator at $\lambda+\lambda_0$, so that $[\lambda_0,\infty)\subseteq\sigma_{\rm ess}$ (stated without proof in Teschl, 2014, §11.1, p. 276).
- Prove that $-\Delta_{y_1}\ge0$ and the one-body operator is [at least $\lambda_0$](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md), so that the full operator is at least $\lambda_0$ and its spectrum lies in $[\lambda_0,\infty)$ (stated without proof in Teschl, 2014, §11.1, p. 276).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=288), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, product Weyl-sequence and lower-bound argument leading to (11.5), p. 276; free spectrum (7.33), p. 198, one-body Coulomb lower threshold and eigenvalues, pp. 258–259 and Theorem 10.10, (10.64), p. 268; essential spectrum and singular Weyl sequences, §6.4, Lemma 6.17, pp. 170–171. See also Lemma 2.17, p. 86, for ordinary approximate eigenvectors; these differ from the weakly null sequences in Lemma 6.17.
