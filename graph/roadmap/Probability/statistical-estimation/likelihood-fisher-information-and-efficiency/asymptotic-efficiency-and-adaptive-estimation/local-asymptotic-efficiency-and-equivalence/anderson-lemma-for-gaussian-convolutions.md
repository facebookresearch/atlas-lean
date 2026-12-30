# Anderson's lemma for Gaussian convolutions

Let $d \ge 1$ be an integer and let $G = N_d(0,S)$ be the centred Gaussian law on
$\mathbb R^d$ with real symmetric positive definite covariance matrix $S$.
The ATLAS roadmap presents the following two claims together, crediting the works below.

1. For every closed convex set $C \subseteq \mathbb R^d$ with $-C=C$ and every
   $y \in \mathbb R^d$, the translate $C+y=\{x+y:x\in C\}$ satisfies $G(C+y) \le G(C)$.
   This includes $C=\varnothing$ and $y=0$.
2. Let $\ell : \mathbb R^d \to [0,\infty)$ satisfy $\ell(-x)=\ell(x)$ for all $x$.
   Suppose $\{x : \ell(x) \le c\}$ is closed and convex for each $c \ge 0$.
   For every Borel probability measure $M$ on $\mathbb R^d$, additive convolution with $M$
   satisfies

    $$
    \int_{\mathbb R^d} \ell\,dG \le \int_{\mathbb R^d} \ell\,d(G*M).
    $$

    The loss is finite at each point, but either integral may be infinite.

## Informally uses

- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)
- [Prékopa–Leindler inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)
- [Brunn–Minkowski inequality](../../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/brunn-minkowski.md)

## Sources

- [ATLAS roadmap, *Anderson's lemma for Gaussian convolutions*, hypotheses and items 1 and 2 before the proof sketch](https://github.com/facebookresearch/atlas-lean/blob/915ba62653a12309ed6a4b62da3b0e8269398673/graph/roadmap/Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/anderson-lemma-for-gaussian-convolutions.md#L5-L24).
- T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set and some probability inequalities*, Proceedings of the American Mathematical Society 6(2) (1955), 170–176, Theorem 1 (not read; unverified).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 8.5 (not read; unverified).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Lemma 38.4 (not read; unverified).
