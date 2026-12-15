# Gap orthogonality needs linear randomized communication

Telling nearly orthogonal pairs of sign vectors from pairs far from orthogonal needs $\Omega(n)$ bits of randomized communication.

*Gap orthogonality* is the partial Boolean function on $\{-1, +1\}^n \times \{-1, +1\}^n$ with

$$
\mathrm{ORT}_n(x, y) = \begin{cases} -1 & \text{if } |\langle x, y \rangle| \le \sqrt n, \\ +1 & \text{if } |\langle x, y \rangle| \ge 2\sqrt n, \end{cases}
$$

undefined otherwise, where $\langle x, y \rangle = \sum_i x_i y_i$.

**Theorem (Sherstov).** There are $c > 0$ and $n_0$ such that, for every $n \ge n_0$, the [randomized communication complexity](promise-rand-complexity.md) of $\mathrm{ORT}_n$ with error $1/3$ is at least $cn$.

## Depends on

- [Randomized communication complexity of a promise problem](promise-rand-complexity.md)

## Proof depends on

- [Yao's corruption bound](../randomized-and-distributional-communication/randomized-communication-protocols/yao-s-corruption-bound.md)
- [Rectangles of almost orthogonal pairs are exponentially small](almost-orthogonal-rectangles-are-exponentially-small.md)

## Proof sketch

Sherstov applies the corruption bound, with $\mu$ the uniform distribution, to the partial function $f_n$ on $\{-1, +1\}^n \times \{-1, +1\}^n$ that is $-1$ when $|\langle x, y \rangle| \le \sqrt n / 8$ and $+1$ when $|\langle x, y \rangle| \ge \sqrt n / 4$ (Section 4, proof of the Main Theorem). For a small enough constant $\varepsilon$, with $c$ the constant that the theorem on [rectangles of almost orthogonal pairs](almost-orthogonal-rectangles-are-exponentially-small.md) gives for it, every rectangle $R$ with $\mu(R) > e^{-cn}$ satisfies $\mu(R \cap f_n^{-1}(+1)) > \varepsilon\, \mu(R)$. The same proof notes that $\mu(f_n^{-1}(-1)) = \Theta(1)$, so the corruption bound with $\delta = e^{-cn}$, applied at a fixed error $\xi$ small enough that $\mu(f_n^{-1}(-1)) - \xi / \varepsilon$ stays above a positive constant, gives $R_\xi(f_n) = \Omega(n)$. Running a protocol with error $1/3$ a constant number of times with independent coins, and answering by majority vote, brings its error below $\xi$ at a constant factor in cost. This is the error reduction that the source recalls in Section 2 ("Communication complexity", p. 203), and it gives $R_{1/3}(f_n) = \Omega(n)$, the bound that the source's proof states (Section 4, p. 205). Finally $f_n(x, y) = \mathrm{ORT}_{64n}(x^{64}, y^{64})$, where $x^{64}$ is $x$ repeated $64$ times, which gives the theorem at the lengths $64n$. For the other lengths $N$, a padding step derived here, not in the source, gives it from the bound for $f_m$ with $m = \Theta(N)$: each input is repeated $65$ times, the remaining coordinates are filled so that their products cancel, and of the two integers with the parity of $N$ nearest to $64N/65^2$, one on each side, one is a length $m$ at which both promises carry over.

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 1.3, definition (1.3); Section 2, "Communication complexity" (p. 203), for error reduction; and Section 4, Main Theorem with its proof.
