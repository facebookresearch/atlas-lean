# Herglotz functions with the finite-measure bound are Stieltjes transforms

Let $F$ be a holomorphic function on the open upper half-plane $\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}$ with $\operatorname{Im}F(z)\ge0$ for every $z\in\mathbb C_+$. Suppose there is a finite constant $M\ge0$ with $|F(iy)|\le M/y$ for every $y>0$. Then there is exactly one finite positive Borel measure $\mu$ on $\mathbb R$ such that

$$F(z)=\int_{\mathbb R}\frac{d\mu(t)}{t-z}\qquad(z\in\mathbb C_+),$$

and its total mass is $\mu(\mathbb R)=\lim_{y\to\infty}(-iy)F(iy)$, which is at most $M$.

## Depends on

- [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): $F$ is holomorphic on $\mathbb C_+$.
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md): the integral above is the same transform, with the same sign convention, for a finite measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.22 with (3.103), printed p. 123, for the representation of a Herglotz function with this bound as the Borel transform of a finite measure; (3.102) on the same page for its total mass; Theorem 3.23 with the inversion formula (3.104), printed p. 123, for the uniqueness of the measure.
