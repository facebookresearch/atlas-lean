# Spin O(n) model on a finite graph and on the planar torus

Let $n \ge 1$ and let $G = (V, E)$ be a finite simple graph. The **spin $O(n)$ model** on $G$ at inverse
temperature $\beta \in [0, \infty)$ is the probability measure on configurations
$\sigma \colon V \to \mathbb{S}^{n-1}$ given by

$$
d\mu_{G,n,\beta}(\sigma) = \frac{1}{Z_{G,n,\beta}} \exp\Bigl[\beta \sum_{\{u,v\} \in E} \langle \sigma_u, \sigma_v \rangle\Bigr]\, d\sigma ,
$$

where $\langle \cdot, \cdot \rangle$ is the inner product of $\mathbb{R}^n$, $d\sigma$ is the product over $V$ of the
uniform probability measures on $\mathbb{S}^{n-1}$, and $Z_{G,n,\beta}$ is the normalizing constant. For $n = 1$
the sphere is $\{-1, 1\}$ with equal weights. The **correlation** of two vertices $x, y$ is
$\rho_{x,y} = \mathbb{E}\langle \sigma_x, \sigma_y \rangle$.

For an integer $L \ge 1$, the **planar torus** $\mathbb{T}_L^2$ of side length $2L$ is the graph with vertex set
$\{-L+1, \dots, L\}^2$ in which two vertices are adjacent when they are equal in one coordinate and differ
by exactly $1$ modulo $2L$ in the other. Its graph distance is written $\|x - y\|_1$.

For a finite subgraph of the square lattice, with couplings that can depend on the edge, the model is
[The finite planar classical O(n) Gibbs law](classical-on-gibbs-law.md).

## Related results

- [Spin O(n) model with coupling constants on a finite graph](../continuous-spin-and-continuum-models/mermin-wagner-and-continuous-spins/spin-on-model-with-coupling-constants-on-a-finite-graph.md): the common generalization of this page and of the page for subgraphs of the square lattice

## Expansion

The model with one coupling constant per edge has a page, listed above. It remains to check the definition against the source below, in particular the convention for the torus: the side length, and for $L = 1$ whether the two steps in one coordinate count as one edge, as here, or as two.

## Depends on

- [The finite planar classical O(n) Gibbs law](classical-on-gibbs-law.md), for the same model on planar subgraphs

## Sources

- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.),
  *Sojourns in Probability Theory and Statistical Physics – I*, Springer (2019), 246–320,
  <https://doi.org/10.1007/978-981-15-0294-1_10>, Section 2.1 (not read; unverified).
