# A penalty polynomial for the edge–triangle region

Let $g(u)=2u^2-u$, let $S=\{1-1/n:n=1,2,\ldots\}$, and let $L$ interpolate $g$ linearly between consecutive points of $S$. Write $R$ for the pairs $(u,v)$ with $0\le u<1$ and $L(u)\le v\le 1$.

Given a real polynomial $p(x_1,\ldots,x_k)=\sum_\alpha c_\alpha x^\alpha$ in $k\ge 1$ variables, put $M=100\deg(p)\sum_\alpha |c_\alpha|$ (take $M=0$ for the zero polynomial). Define

$$
q(x,y)=p(x)\prod_{i=1}^k(1-x_i)^6+M\sum_{i=1}^k\bigl(y_i-g(x_i)\bigr).
$$

Then $q(x,y)<0$ for some choice of $(x_i,y_i)\in R$ for all $i$ if and only if $p(x)<0$ for some $x\in S^k$.

## Proof sketch

At a grid point take $y_i=g(x_i)=L(x_i)$. The penalty vanishes and the product multiplying $p$ is positive.

Conversely, from a negative value of $q$, lower each $y_i$ to $L(x_i)$ and minimize on the product of the closed interpolation intervals containing the $x_i$. For nonconstant $p$, the derivative estimate (5.5) shows that an interior minimizing coordinate would lie so close to the midpoint of its interval that the gap $L(x_i)-g(x_i)$ makes the minimum nonnegative. Thus a negative minimum occurs at interval endpoints, where the penalty vanishes. For constant $p$ the sign test follows directly from the positive product.

## Depends on

- [Bollobás's piecewise-linear bound for triangle density](bollobas-triangle-density-bound.md)

## Proof depends on

- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Sources

- H. Hatami and S. Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *J. Amer. Math. Soc.* 24 (2011), 547–565, [doi:10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X). [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §5, pp. 12–13: Lemma 5.4, including estimate (5.5).
