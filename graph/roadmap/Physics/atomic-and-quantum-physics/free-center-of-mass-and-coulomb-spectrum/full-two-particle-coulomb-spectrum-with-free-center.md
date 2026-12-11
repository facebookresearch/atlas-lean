# Full two-particle Coulomb spectrum with free center

For $\gamma\in\mathbb R$ let $H=-\Delta_{x_1}-\Delta_{x_2}-\gamma/|x_1-x_2|$ on $H^2(\mathbb R^6)\subset L^2(\mathbb R^6)$. The spectrum and essential spectrum of this two-particle operator coincide:

$$\sigma(H)=\sigma_{\rm ess}(H)=[E_*,\infty),\qquad E_*=\begin{cases}-\gamma^2/8,&\gamma>0,\\0,&\gamma\le0.\end{cases}$$

Essential spectrum here means the spectrum after removal of isolated eigenvalues of finite multiplicity. The threshold concerns the full six-dimensional operator, not the discrete energy levels of its attractive relative-coordinate factor.

## Depends on

- [Orthogonal coordinate split for two Coulomb particles](orthogonal-coordinate-split-for-two-coulomb-particles.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Completed Tensor Product](../../../Analysis/hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md)

## Proof depends on

- [Relative bound and noncompactness of the pair potential](relative-bound-and-noncompactness-of-the-pair-potential.md): the sum is self-adjoint and semibounded on the stated domain; noncompactness alone would not identify its essential spectrum.
- [Dense factor spans generate a dense completed tensor span](../../../Analysis/hilbert-spaces/hilbert-tensor-products/dense-span-completed-tmul.md): a weakly null center sequence tensored with normalized relative approximate eigenvectors is weakly null by testing on elementary tensors and then their dense span.

## Expansion

Attach the free and one-body Coulomb thresholds, the lower bound for their tensor sum, and the singular Weyl criterion for an unbounded self-adjoint operator (Lemma 6.17), as used for (11.5), p. 276.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=288), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, product Weyl-sequence and lower-bound argument leading to (11.5), p. 276; free spectrum (7.33), p. 198, one-body Coulomb lower threshold and eigenvalues, pp. 258–259 and Theorem 10.10, (10.64), p. 268; essential spectrum and singular Weyl sequences, §6.4, Lemma 6.17, pp. 170–171.
