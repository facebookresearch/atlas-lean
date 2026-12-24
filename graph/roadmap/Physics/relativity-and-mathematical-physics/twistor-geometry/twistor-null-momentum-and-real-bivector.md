# Null momentum and a real bivector from twistor components

A nonzero primed spinor gives a future-pointing null momentum. Pairing it with the other component of a twistor gives a real antisymmetric tensor. These are algebraic statements about the two spinors; they do not identify the helicity of a particle.

Use the Hermitian-matrix model of real Minkowski space from [twistor space and the incidence relation](twistor-space-and-incidence.md), with signature $(+,-,-,-)$ and positive time component for the future cone. Write $Z=(\omega^A,\pi_{A'})$ with $\pi\ne0$. Complex conjugation exchanges primed and unprimed indices. Use conjugate alternating spinor forms with $\epsilon_{01}=1$, their inverses for raising indices, and symmetrization with factor $1/2$. Set

$$
 p_{AA'}=\bar\pi_A\pi_{A'},\qquad \phi^{AB}=i\,\omega^{(A}\bar\pi^{B)},\qquad
 M^{AA'BB'}=\phi^{AB}\epsilon^{A'B'}+\epsilon^{AB}\bar\phi^{A'B'}.
$$

**Theorem.** The Hermitian covector $p$ is nonzero and future null. The tensor $M$ is invariant under Lorentzian complex conjugation (complex conjugation together with exchange of primed and unprimed indices) and satisfies $M^{BB'AA'}=-M^{AA'BB'}$. Thus it defines a real spacetime bivector.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Hermitian parametrisation of real Minkowski space](minkowski-hermitian-parametrisation.md)

## Proof depends on


- [Hermitian parametrisation of real Minkowski space](minkowski-hermitian-parametrisation.md): the Hermitian model and its determinant convention.
- [Rank-one spinor momentum is future null](spinor-outer-product-future-null.md)
- [Swapping two inputs of an alternating map](../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/alternating-multilinear-maps/swapping-two-inputs-of-an-alternating-map.md)

## Expansion

For the bivector claim, isolate the converse of the spinor decomposition of a tensor alternating in its two vector slots. In $S\otimes\bar S$, with $S$ the two-dimensional unprimed spinor space and $\bar S$ its conjugate, show that $\phi^{AB}\epsilon^{A'B'}+\epsilon^{AB}\bar\phi^{A'B'}$ is fixed by Lorentzian conjugation and alternating in the slots $AA'$ and $BB'$ for every symmetric $\phi^{AB}$. Conjugation exchanges the two terms; swapping the slots leaves each symmetric factor unchanged and reverses the sign of its alternating factor. Apply the lemma to $\phi^{AB}=i\,\omega^{(A}\bar\pi^{B)}$: only symmetry of this spinor is needed.

## Sources

- T. Adamo, “Lectures on twistor theory”, Proceedings of Science (Modave2017) 003 (2018); [arXiv:1712.02196v2](https://arxiv.org/abs/1712.02196v2), Section 1.3, eqs. (1.13)–(1.14) and the sentence after them (Lorentzian conjugation exchanges dotted and undotted spinors; a real null vector is $\kappa_\alpha \bar\kappa_{\dot\alpha}$), and Section 3.1, eqs. (3.2)–(3.4) (decomposition of a tensor antisymmetric under exchange of its two spinor index pairs into $\epsilon$ times symmetric spinors). These give the spinor decomposition used for the bivector.
- I. Bars and M. Picón, “Single twistor description of massless, massive, AdS, and other interacting particles”, *Physical Review D* 73 (2006), 064002, [author version, §2, Eqs. (10)–(11)](https://arxiv.org/abs/hep-th/0512091v1), [doi:10.1103/PhysRevD.73.064002](https://doi.org/10.1103/PhysRevD.73.064002). These equations give the rank-one momentum matrix, its positive time component and zero determinant. Bars and Picón write $Z = (\mu^{\dot\alpha}, \lambda_\alpha)$ with $\mu^{\dot\alpha} = -i x^{\dot\alpha\beta}\lambda_\beta$ and $p_{\alpha\dot\beta} = \lambda_\alpha \bar\lambda_{\dot\beta}$; this page's $p_{AA'} = \bar\pi_A \pi_{A'}$ is the same matrix with $\lambda_\alpha$ read as $\bar\pi_A$.
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press (1986), Chapter 6, for the two-spinor and twistor formalism. https://doi.org/10.1017/CBO9780511524486
