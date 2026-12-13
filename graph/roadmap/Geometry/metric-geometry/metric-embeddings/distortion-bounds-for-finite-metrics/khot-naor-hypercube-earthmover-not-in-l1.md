# Khot–Naor: earthmover distance on the hypercube does not embed into ℓ_1

The transportation cost (earthmover) distance between probability measures on the Hamming cube {0,1}^d requires ℓ_1 distortion of order d, proved by a Fourier-analytic Poincaré inequality on quotients of the cube by good linear codes.

**Theorem (Khot and Naor, 2006).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the least distortion of an embedding of $X$ into $Y$; by convention every map from a space with at most one point has distortion $1$. For $d \ge 1$ let $\mathcal{P}_d$ be the set of probability measures on the Hamming cube $\{0,1\}^d$ with the Hamming metric $\rho$, and let $W_1(\mu, \nu) = \min_{\pi} \sum_{x, y} \pi(x, y) \rho(x, y)$, the minimum over couplings $\pi$ of $\mu$ and $\nu$, be the transportation cost (earthmover) metric on $\mathcal{P}_d$. There is an absolute constant $c > 0$ such that for every $d \ge 1$ there is a finite set $M_d \subseteq \mathcal{P}_d$ of uniform measures on cosets of a linear code with

$$
c_{\ell_1}(M_d, W_1) \ge c\, d.
$$

In particular $(\mathcal{P}_d, W_1)$ admits no embedding into $\ell_1$, or into $L_1$, with distortion $o(d)$. The sets $M_d$ are isometric copies of the quotient metrics $\{0,1\}^d / C$ for suitable linear codes $C \subseteq \mathbb{F}_2^d$, whose $\ell_1$ distortion is itself $\Omega(d)$.

## Expansion

For a linear code $C \subseteq \mathbb{F}_2^d$, the quotient metric on cosets is $\rho_C(x + C, y + C) = \min_{c \in C} \rho(x, y + c)$. Mapping a coset to the uniform measure on it is an isometry into $(\mathcal{P}_d, W_1)$: the measure on $y + C$ is the translate of the one on $x + C$ by $y - x$, which gives $W_1 \le \rho_C$, and every coupling moves mass only between points at distance at least $\rho_C(x + C, y + C)$, which gives $W_1 \ge \rho_C$. So it suffices to bound $c_{\ell_1}$ of the quotient.

Choose $C$ with $\dim C \le d/4$ whose dual code $C^{\perp}$ has minimum distance $w \ge \delta d$ for an absolute $\delta > 0$ (such codes exist by the Gilbert–Varshamov bound, for $d$ larger than an absolute constant; smaller $d$ are absorbed into $c$). A cut of the quotient lifts to a $C$-invariant Boolean function $f$ on $\{0,1\}^d$, whose Fourier transform is supported on $C^{\perp}$, hence on sets of size $0$ or at least $w$. Therefore $\sum_{i=1}^{d} \mathbb{E}_x |f(x) - f(x + e_i)| \ge 2w \cdot \mathbb{E}_{x, y} |f(x) - f(y)|$, a Poincaré inequality that extends to all $\ell_1$-valued maps because $\ell_1$ metrics on finite sets are nonnegative combinations of cut metrics. In the quotient, cosets of neighbouring points are at distance at most $1$, while two independent uniformly random cosets are at distance $\Omega(d)$ with probability bounded below, by a volume count using $|C| \le 2^{d/4}$. Comparing both sides for an embedding of distortion $D$ gives $\Omega(d)/D \le d/(2w)$, that is $D = \Omega(w) = \Omega(d)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Transportation cost (earthmover, $W_1$) metric between finite probability measures
- $\ell_1$ distortion and the cut-cone representation of finite $\ell_1$ metrics
- Fourier–Walsh analysis on $\{0,1\}^d$ and Fourier support of functions invariant under a linear code
- Gilbert–Varshamov bound for linear codes and duality of codes

## Depends on

- [Earthmover value](../../../../Probability/not-yet-classified/part-17/finite-transport/earthmover.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)

## Proof depends on

- [Earthmover value](../../../../Probability/not-yet-classified/part-17/finite-transport/earthmover.md)
- [L1 distortion of a metric space](../doubling-and-bi-lipschitz-embeddings/c1.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Sources

- S. Khot and A. Naor, "Nonembeddability theorems via Fourier analysis", *Mathematische Annalen* 334(4) (2006), 821–852, [https://doi.org/10.1007/s00208-005-0745-0](https://doi.org/10.1007/s00208-005-0745-0) (transportation cost lower bound, stated in the abstract and introduction).
