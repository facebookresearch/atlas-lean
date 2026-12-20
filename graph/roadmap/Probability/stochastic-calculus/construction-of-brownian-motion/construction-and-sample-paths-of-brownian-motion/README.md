# Construction and sample paths of Brownian motion

Brownian motion is built in two steps: a pre-Brownian motion realises the Brownian
finite-dimensional laws, and Kolmogorov's lemma, applied to the moment bound
$\mathbb E |B_s - B_t|^4 = 3 |s - t|^2$, gives it a modification with continuous paths (Le Gall, *Brownian
Motion, Martingales, and Stochastic Calculus*, Chapter 2). The same lemma, applied to higher
moments, gives Hölder continuity of every order $< 1/2$; the paths are nowhere differentiable and,
by their quadratic variation, of unbounded variation. Linear Brownian motion is recurrent: it
reaches arbitrarily high and low levels and hits every real number.

- [Existence of Brownian motion](exists-is-brownian-real.md)
- [Brownian scaling](brownian-scaling.md)
- [Brownian motion with an independent Gaussian start](exists-is-brownian-real-indep-fun-gaussi.md)
- [Brownian motion as a continuous modification of pre-Brownian motion](exists-is-brownian-real-modification.md)
- [Kolmogorov's condition for pre-Brownian motion](is-kolmogorov-process.md)
- [Fourth moment of a centered Gaussian](integral-pow-four-gaussian-real.md)
- [Absolute moments of a centered Gaussian are integrable](integrable-abs-rpow-gaussian-real.md)
- [Scaling of the absolute moments of a centered Gaussian](integral-abs-rpow-gaussian-real.md)
- [Hölder continuity of Brownian paths](ae-holder-on-with.md)
- [Brownian paths are nowhere differentiable](ae-not-differentiable-at.md)
- [Brownian motion is unbounded above and below at infinity](ae-unbounded-at-top.md)
- [Linear Brownian motion hits every level](ae-exists-eq.md)

## Related topics

- [Kolmogorov continuity theorem](../kolmogorov-continuity-theorem/README.md)
- [Quadratic variation of Brownian motion](../quadratic-variation-of-brownian-motion/README.md)
- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/README.md)
- [Strong Markov property and reflection principle](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/README.md)
- [Random walks](../../../random-walks/README.md)
- [Weierstrass function](../../../../Analysis/real-functions/continuity-and-functional-equations/weierstrass-function/README.md)
- [Dirichlet forms](../../../markov-chains/dirichlet-forms/README.md): the Dirichlet form of Brownian motion is $\tfrac12 \int |\nabla f|^2$, the model of the general theory.

## Lévy's characterization

- [Quadratic variation of a projection with identity bracket matrix](bracket-of-a-martingale-projection.md)
- [Fourier martingales for a continuous local martingale with identity bracket matrix](fourier-martingales-for-identity-bracket.md)
- [Conditional characteristic function of increments under the identity bracket condition](conditional-characteristic-function-identity-bracket.md)
- [Lévy's characterization of multidimensional Brownian motion](levy-characterization-of-brownian-motion.md)

## Brownian motion in several dimensions

- [Independence of processes is preserved by modifications](independence-of-processes-under-modifications.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](borel-sigma-algebra-of-continuous-maps.md)
- [Multidimensional Brownian motion](multidimensional-brownian-motion.md)
- [$d$-dimensional Brownian motion](d-dimensional-brownian-motion.md)
- [Independent real Brownian motions form a Brownian motion in $\mathbb R^d$](independent-real-brownian-motions-form-a-brownian-motion-in-rd.md)
- [Brownian motion with drift and diffusion matrix](brownian-motion-with-drift-and-diffusion-matrix.md)
- [Affine images of standard Brownian motion in $\mathbb R^d$](affine-images-of-standard-brownian-motion.md)
