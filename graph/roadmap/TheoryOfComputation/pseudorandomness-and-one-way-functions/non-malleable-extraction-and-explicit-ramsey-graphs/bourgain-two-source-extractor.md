# Bourgain's two-source extractor below half entropy

Bourgain constructed the first explicit two-source extractor that works for min-entropy rate below one half, using the sum-product phenomenon in prime fields.

**Theorem (Bourgain, 2005).** There are absolute constants $\alpha, \beta > 0$ and an explicit polynomial-time computable function $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^{m}$ with $m = \Omega(n)$ such that for all independent random variables $X, Y$ on $\{0,1\}^n$ with min-entropy $H_\infty(X), H_\infty(Y) \ge (1/2 - \alpha) n$, the distribution $\mathrm{Ext}(X, Y)$ is within statistical distance $2^{-\beta n}$ of uniform on $\{0,1\}^m$.

## Expansion

Identify inputs with elements of a finite field and set $\mathrm{Ext}(x, y) = \langle f(x), f(y) \rangle$ for an explicit map $f$ into $\mathbb{F}_p^2$ of the form $x \mapsto (x, x^2)$ in suitable coordinates. Bourgain shows, via incidence bounds derived from the sum-product theorem in $\mathbb{F}_p$, that the inner product of two such images of high-entropy sets has exponentially small bias on every nontrivial character, which by Vazirani's XOR lemma gives the extractor.

Key unstated prerequisites needed before this node is ready for formalization:

- The sum-product theorem in prime fields and point–line incidence bounds over $\mathbb{F}_p$.
- The Chor–Goldreich inner-product extractor and the half-entropy barrier.

## Depends on

- [Inner-product extraction above half entropy and the half-entropy barrier](chor-goldreich-inner-product-extractor-and-half-entropy-barrier.md)

## Proof depends on

- [Inner-product extraction above half entropy and the half-entropy barrier](chor-goldreich-inner-product-extractor-and-half-entropy-barrier.md)

## Sources

- J. Bourgain, "More on the sum-product phenomenon in prime fields and its applications", International Journal of Number Theory 1(1) (2005), 1–32, [doi:10.1142/S1793042105000108](https://doi.org/10.1142/S1793042105000108) (main theorem, stated in the abstract and Section 1).
