# Green-function asymptotics on admissible lattice approximations

On admissible lattice approximations $D_N$ of an admissible planar domain $D$, the Green function of simple random walk at the lattice points $\lfloor xN \rfloor$ is $\frac{2}{\pi}\log N$ plus a constant and a harmonic-measure term on the diagonal. Off the diagonal it converges to the continuum Green function in Biskup’s normalization.

Let $g := 2/\pi$. For $V \subsetneq \mathbb{Z}^2$ and $x, y \in \mathbb{Z}^2$ let

$$
G^V(x, y) := E^x\Bigl[\sum_{n=0}^{\tau_{V^c} - 1} 1_{\{X_n = y\}}\Bigr], \qquad \tau_{V^c} := \inf\{n \ge 0 : X_n \notin V\},
$$

where $(X_n)_{n \ge 0}$ is simple symmetric random walk on $\mathbb{Z}^2$ and $E^x$ is the expectation for $X_0 = x$. Each of its four nearest neighbors is chosen with probability $1/4$ at a step, and $1_A$ is $1$ on the event $A$ and $0$ otherwise. For $x \in \mathbb{R}^2$, identified with $\mathbb{C}$, write $\lfloor xN \rfloor \in \mathbb{Z}^2$ for the componentwise integer part of $xN$. For an open set $D \subset \mathbb{C}$ and $x \in D$, the harmonic measure $\Pi^D(x, \cdot)$ is the law of $B_{\tau_{D^c}}$. Here $B$ is a standard Brownian motion on $\mathbb{R}^2$ started at $x$, and $\tau_{D^c} := \inf\{t \ge 0 : B_t \notin D\}$. Then there is $c_0 \in \mathbb{R}$ such that for every admissible domain $D$, every sequence $(D_N)_{N \ge 1}$ of admissible lattice approximations of $D$ and every $x \in D$,

$$
G^{D_N}(\lfloor xN \rfloor, \lfloor xN \rfloor) = g \log N + c_0 + g \int_{\partial D} \Pi^D(x, dz) \log|x - z| + o(1),
$$

where $o(1) \to 0$ as $N \to \infty$ locally uniformly in $x \in D$. Moreover, for all $x, y \in D$ with $x \ne y$,

$$
G^{D_N}(\lfloor xN \rfloor, \lfloor yN \rfloor) = -g \log|x - y| + g \int_{\partial D} \Pi^D(x, dz) \log|y - z| + o(1),
$$

where $o(1) \to 0$ as $N \to \infty$ locally uniformly in $(x, y) \in D \times D$ with $x \ne y$. Here $|\cdot|$ is the Euclidean norm.

## Depends on

- [Admissible lattice approximations of a planar domain](admissible-lattice-approximations.md)
- [Transition probabilities of simple random walk](../../percolation/phase-transition/locality-of-the-critical-probability/walk-prob.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Optional stopping at a bounded stopping time](../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)
- [Bounded convergence theorem](../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)

## Expansion

Record the three inputs of the source's proof, with the source's notation:

- **The potential kernel.** For finite $V \subset \mathbb{Z}^2$ and $x, y \in V$, the Green function is $G^V(x, y) = -a(x - y) + \sum_{z \in \partial V} H^V(x, z)\, a(z - y)$ (Lemma 1.19, pp. 14–15). Its proof stops the bounded harmonic-function martingale at the exit time. Here $\partial V$ is the external vertex boundary of $V$ and $H^V(x, z)$ is the probability that the walk started at $x$ exits $V$ at $z$. The potential kernel is

    $$
    a(x) = \int_{(-\pi, \pi)^2} \frac{dk}{(2\pi)^2}\, \frac{1 - \cos(k \cdot x)}{\sin(k_1/2)^2 + \sin(k_2/2)^2},
    $$

    as in (1.31), p. 14.
- **Its asymptotic.** $a(x) = g \log|x| + c_0 + O(|x|^{-2})$ (Lemma 1.21, p. 15). The source credits this to Stöhr (1950).
- **Discrete harmonic measures.** $\sum_{z \in \partial D_N} H^{D_N}(\lfloor xN \rfloor, z)\, \delta_{z/N} \to \Pi^D(x, \cdot)$ weakly (Lemma 1.23, p. 15). The source refers its proof to the Appendix of Biskup and Louidor, where it is Lemma A.1.

## Sources

- M. Biskup, *Extrema of the two-dimensional discrete Gaussian free field*, in M. T. Barlow and G. Slade (eds.), *Random Graphs, Phase Transitions, and the Gaussian Free Field*, Springer Proc. Math. Stat. 304 (2020), 163–407, [DOI](https://doi.org/10.1007/978-3-030-32011-9_3); numbering and pages as in [arXiv:1712.09972v4](https://arxiv.org/abs/1712.09972v4): (1.3), p. 8; (1.28), p. 13; Theorem 1.17 and its proof, pp. 14–16, with Lemmas 1.19, 1.21 and 1.23, pp. 14–15.
- M. Biskup and O. Louidor, *Conformal symmetries in the extremal process of two-dimensional discrete Gaussian free field*, Comm. Math. Phys. 375 (2020), 175–235, [DOI](https://doi.org/10.1007/s00220-020-03698-0); read in [arXiv:1410.4676v3](https://arxiv.org/abs/1410.4676v3): Appendix, Lemma A.1, p. 55.
