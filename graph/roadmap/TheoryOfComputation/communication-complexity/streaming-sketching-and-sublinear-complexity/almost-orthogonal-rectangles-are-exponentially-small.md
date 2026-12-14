# Rectangles of almost orthogonal pairs are exponentially small

A product set of sign vectors in which almost every pair is nearly orthogonal has exponentially small density.

For $x, y \in \{-1, +1\}^n$ write $\langle x, y \rangle = \sum_i x_i y_i$.

**Theorem (Sherstov).** There is $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$ there is $c > 0$ with the following property. Let $n \ge 1$, and let $A, B \subseteq \{-1, +1\}^n$ be nonempty sets such that, for $x$ uniform on $A$ and $y$ uniform on $B$, independently,

$$
\Pr\big[\,|\langle x, y \rangle| \le \sqrt n / 4\,\big] \ge 1 - \varepsilon .
$$

Then $4^{-n} |A|\,|B| \le e^{-cn}$.

## Proof depends on

- [Talagrand's concentration inequality around a median](../../../Probability/concentration-inequalities/talagrand-s-concentration-inequality/talagrand-concentration-median.md)

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 3, Theorem 3.3 ("Let $\varepsilon > 0$ be a small enough constant. … Then $4^{-n}|A||B| = \exp(-\Omega(n))$"), with Lemmas 3.1 and 3.2 and Fact 2.2 (Talagrand).
