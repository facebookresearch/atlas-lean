# Scaling limit of the square-lattice DGFF on admissible lattice approximations

Take admissible lattice approximations of an admissible planar domain and scale the lattice by $1/N$. The zero-boundary discrete Gaussian free field, integrated against a bounded measurable function, then converges in law to a centered Gaussian. Its variance is the double integral of the function against the continuum Green function.

Let $D \subset \mathbb{C}$ be an admissible domain and $(D_N)_{N \ge 1}$ a sequence of admissible lattice approximations of $D$. For $V \subsetneq \mathbb{Z}^2$ and $x, y \in \mathbb{Z}^2$ let

$$
G^V(x, y) := E^x\Bigl[\sum_{n=0}^{\tau_{V^c} - 1} 1_{\{X_n = y\}}\Bigr], \qquad \tau_{V^c} := \inf\{n \ge 0 : X_n \notin V\},
$$

where $(X_n)_{n \ge 0}$ is simple symmetric random walk on $\mathbb{Z}^2$ and $E^x$ is the expectation for $X_0 = x$. Each of its four nearest neighbors is chosen with probability $1/4$ at a step, and $1_A$ is $1$ on the event $A$ and $0$ otherwise. The **discrete Gaussian free field in $D_N$** is the centered Gaussian process $h^{D_N} = (h^{D_N}_x)_{x \in \mathbb{Z}^2}$ with $E(h^{D_N}_x h^{D_N}_y) = G^{D_N}(x, y)$ for all $x, y \in \mathbb{Z}^2$. For a bounded measurable $f : D \to \mathbb{R}$ let

$$
h^{D_N}(f) := \int_D f(x)\, h^{D_N}_{\lfloor xN \rfloor}\, dx,
$$

where $\lfloor xN \rfloor \in \mathbb{Z}^2$ is the componentwise integer part of $xN$, with $\mathbb{C}$ identified with $\mathbb{R}^2$. For $x \in D$, the harmonic measure $\Pi^D(x, \cdot)$ of $D$ from $x$ is the law of $B_{\tau_{D^c}}$. Here $B$ is a standard Brownian motion on $\mathbb{R}^2$ started at $x$, and $\tau_{D^c} := \inf\{t \ge 0 : B_t \notin D\}$. For $x \ne y$ in $D$ let

$$
\widehat{G}^D(x, y) := -g \log|x - y| + g \int_{\partial D} \Pi^D(x, dz) \log|y - z|, \qquad g := \frac{2}{\pi},
$$

where $|\cdot|$ is the Euclidean norm. The integrals in the pairings and variance use planar Lebesgue measure, and the value assigned to $\widehat G^D$ on the Lebesgue-null diagonal does not affect the variance. Then for every bounded measurable $f : D \to \mathbb{R}$,

$$
h^{D_N}(f) \xrightarrow[N \to \infty]{\text{law}} \mathcal{N}(0, \sigma_f^2), \qquad \sigma_f^2 := \int_{D \times D} f(x) f(y)\, \widehat{G}^D(x, y)\, dx\, dy.
$$

Here $\mathcal N(0,0)$ is the point mass at zero.

## Depends on

- [Admissible lattice approximations of a planar domain](admissible-lattice-approximations.md)
- [Transition probabilities of simple random walk](../../percolation/phase-transition/locality-of-the-critical-probability/walk-prob.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Characteristic-function characterization of a Gaussian law](../../distributions/continuous/multivariate-normal-distribution/is-gaussian-iff-exists-char-fun-eq.md)
- [Convergence in distribution of real random variables](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Green-function asymptotics on admissible lattice approximations](admissible-lattice-green-function-asymptotics.md)
- [Logarithmic upper bound for the Green function on admissible lattice approximations](admissible-lattice-green-function-logarithmic-bound.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Bounded convergence theorem](../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Characteristic function of a Gaussian law](../../distributions/continuous/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Lévy’s continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Remarks

The source's claims beyond the statement above. "Formula (1.43) can be viewed as a projection of the field configuration onto a test function. Theorem 1.27 then implies that these projections admit a joint distributional limit." (p. 18). After defining a continuum Gaussian free field as a function-space-indexed Gaussian, it adds: "Theorem 1.27 shows that the DGFF scales to the CGFF in this sense" (Definition 1.29 and the paragraph after it, p. 18).

For weighted graphs whose random walks converge to Brownian motion, see [Scaling limit of the discrete GFF on graphs whose random walks converge to Brownian motion](dgff-scaling-limit-under-brownian-random-walk-limits.md).

## Sources

- M. Biskup, *Extrema of the two-dimensional discrete Gaussian free field*, in M. T. Barlow and G. Slade (eds.), *Random Graphs, Phase Transitions, and the Gaussian Free Field*, Springer Proc. Math. Stat. 304 (2020), 163–407, [DOI](https://doi.org/10.1007/978-3-030-32011-9_3); numbering and pages as in [arXiv:1712.09972v4](https://arxiv.org/abs/1712.09972v4): (1.3), p. 8, and Definition 1.6, p. 9; Definitions 1.14 and 1.16 and (1.28), pp. 12–13; Definition 1.24, p. 16; Theorem 1.27 and its proof, pp. 17–18.
