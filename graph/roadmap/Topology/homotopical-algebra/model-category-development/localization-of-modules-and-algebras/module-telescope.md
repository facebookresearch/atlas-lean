# The telescope of suspended coefficient actions

Let $R$ be a commutative algebra over the sphere spectrum $S$. Work in
$\mathcal D_R$, the derived category of $R$-modules, using modules $M$
of the homotopy type of cell $R$-modules. Write $S_R^d$ for the free
$R$-module on the sphere spectrum of degree $d\in\mathbb Z$. Use the
weak equivalence $S_R^0\to R$ when constructing with $R$ as a module.
The action of $x\in\pi_d R$ is the map $\Sigma^d M=S_R^d\wedge_R M\to M$
obtained by smashing a representative $S_R^d\to R$ with $M$ and using
the unit isomorphism.

Let $X$ be a set of homogeneous classes in $\pi_*R$ **with a countably
cofinal system of products**. Fix a sequence $y_1,y_2,\ldots$ of finite
products from $X$, ordered by divisibility, such that every finite
product from $X$ divides some $y_i$. Divisibility here is by products
from $X$, with repetitions and the empty product $1$ allowed. Put
$n_i=\deg y_i$, $q_0=0$ and
$q_i=q_{i-1}+n_i$. Represent $y_i$ by $S_R^0\to S_R^{-n_i}$. Smash
this map over $R$ with $M$ and shift by $-q_{i-1}$ to obtain the step

$$
S_R^{-q_{i-1}}\wedge_R M\longrightarrow S_R^{-q_i}\wedge_R M.
$$

The localization $M[X^{-1}]$ is the mapping telescope of these steps.
Its natural map $\lambda_M:M\to M[X^{-1}]$ is the inclusion of the first
stage, using $M\simeq S_R^0\wedge_R M$ in $\mathcal D_R$.

## Depends on

- [Topological models for sphere algebras and their modules](module-models.md)
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)
- [Diagram model structures and realization](../diagram-models-realization.md)
- [Homotopy groups of a spectrum](../../../algebraic-topology/stable-homotopy-theory/stable-homotopy-groups.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=107),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  V, Definition 1.12 and (1.11), p. 94; conventions and (1.1)–(1.3), pp. 91–92.
