# Reduction lemma for collapsing distributions

For a function built coordinatewise from a primitive and a collapsing input distribution, the information a protocol reveals about one coordinate is at least the conditional information complexity of the primitive.

Notation is as on the page on [conditional information complexity](information-cost-and-conditional-information-complexity.md). Let $L \subseteq \mathcal X \times \mathcal Y$.

- A function $f : L^n \to \{0, 1\}$ is *decomposable with primitive $h$* if $f(\mathbf x, \mathbf y) = g(h(x_1, y_1), \dots, h(x_n, y_n))$ for some $h : L \to \{0, 1\}$ and $g : \{0, 1\}^n \to \{0, 1\}$.
- For $\mathbf w \in L^n$, $j \in [n]$ and $u \in L$, $\mathrm{embed}(\mathbf w, j, u)$ is $\mathbf w$ with its $j$-th component replaced by $u$; this is applied to $\mathbf x$ and $\mathbf y$ separately.
- An input $(\mathbf x, \mathbf y) \in L^n$ is *collapsing* for such an $f$ if $f(\mathrm{embed}(\mathbf x, j, u), \mathrm{embed}(\mathbf y, j, v)) = h(u, v)$ for every $j \in [n]$ and every $(u, v) \in L$, and a distribution on $L^n$ is *collapsing* for $f$ if every input in its support is.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a $\delta$-error protocol for a function $f : L^n \to \{0, 1\}$ that is decomposable with primitive $h$. Let $\zeta$ be a mixture of product distributions on $L \times \mathcal D$, let $\eta = \zeta^n$, and let $((\mathbf X, \mathbf Y), \mathbf D) \sim \eta$. If the distribution of $(\mathbf X, \mathbf Y)$ is collapsing for $f$, then for every $j \in [n]$,

$$
I(X_j, Y_j; \Pi(\mathbf X, \mathbf Y) \mid \mathbf D) \ge \mathrm{CIC}_{\zeta, \delta}(h) .
$$

## Depends on

- [Information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 5, Definitions 5.2, 5.3 and 5.4 and Lemma 5.5 with its proof.
