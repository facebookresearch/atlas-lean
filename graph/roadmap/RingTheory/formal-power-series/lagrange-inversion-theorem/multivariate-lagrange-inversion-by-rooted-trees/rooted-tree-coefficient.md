# The Bender–Richmond rooted-tree coefficient formula

Let $d\ge1$, let $g,f_1,\ldots,f_d\in\mathbb C[[x_1,\ldots,x_d]]$, and suppose $f_i(0)\ne0$ for every $i$. Let $w(t)$ solve $w_i=t_i f_i(w)$. Choose integers $n_1,\ldots,n_d\ge1$, set $h_0=g$ and $h_j=f_j^{n_j}$ for $1\le j\le d$, and let $\mathbf1=(1,\ldots,1)$. Then

$$[t^n]g(w(t))=\frac{1}{\prod_{i=1}^d n_i}\,[x^{n-\mathbf1}]\sum_{T} W(T;h).$$

The sum ranges over all labelled spanning trees on $\{0,1,\ldots,d\}$ with edges directed toward $0$. In each tree, an edge $i\to j$ applies $\partial/\partial x_i$ to $h_j$. In particular the factor at the root is $g$, whereas a nonroot factor is the **whole power** $f_j^{n_j}$. Every exponent must be positive in this form of the formula.

## Depends on

- [The coupled series in multivariate inversion](coupled-series.md)
- [Differentiation assigned to the incoming edges](incoming-edge-derivatives.md)
- [Rooted-tree criterion](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree-iff.md), with arrows reversed: every nonroot label has one outgoing edge toward the root.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)

## Proof depends on

- [The determinant formula for coupled implicit series](determinantal-coefficient.md)
- [The cycle signs in the expansion of a determinant](partial-permutations.md)
- [Differentiation assigned to the incoming edges](incoming-edge-derivatives.md)
- [Cycle cancellation leaves only trees directed toward the root](cycle-cancellation.md)
- [Formal partial derivatives commute](../../partial-derivatives-of-multivariate-power-series/pderiv-pderiv.md)
- [Factorial-weighted coefficient of an iterated partial derivative](../../partial-derivatives-of-multivariate-power-series/factorial-smul-coeff-iterated-pderiv.md), for the coefficient shift when a missing variable derivative is introduced.

## Expansion

Expand the determinant using signed partial permutations. After shifting each exponent down by one, use formal differentiation and the power rule to absorb the factors $n_i$. Distribute the remaining derivatives across the factors by the product rule; the target of each edge records the factor chosen. The cycle cancellation leaves the rooted trees. The coefficient-level passage in equation (4) is the remaining bridge.

## Related results

- [Formal differentiation in one chosen variable](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/first-partial-as-a-derivation.md), for the product rule.
- [The coefficient shift for one formal partial derivative](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/coefficient-of-a-first-partial.md), for the first-partial coefficient shift.
- [The power rule for a formal partial derivative](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/power-rule-for-a-first-partial.md), for the derivative of the powered series.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, Theorem 2, equation (2), p. 2; §2, proof via (3)–(4), pp. 3–4.
