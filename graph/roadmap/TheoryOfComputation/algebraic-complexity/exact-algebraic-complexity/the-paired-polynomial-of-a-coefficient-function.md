# The paired polynomial of a coefficient function

For $n\in\mathbb N$ let the variables be $X_{i,b}$ with $i\in[n]=\{0,\ldots,n-1\}$ and $b\in\{0,1\}$, so that there are $2n$ of them. Let $R$ be a commutative semiring and let $u$ assign to each length-$n$ bit word $x$ a coefficient $u(x)\in R$. The *paired polynomial* of $u$ is

$$Q_u=\sum_{x}u(x)\prod_{i\in[n]}X_{i,x_i}$$

Here the sum is over all $2^n$ words $x$; the monomial of $x$ takes exactly one variable from each pair $\{X_{i,0},X_{i,1}\}$, with the second index recording the bit $x_i$.

**Lemma.**

1. The coefficient of the monomial $\prod_iX_{i,x_i}$ in $Q_u$ is $u(x)$, for every word $x$ (different words give different monomials).
2. $Q_u$ is homogeneous of degree $n$.
3. Every variable occurs in $Q_u$ with degree at most $1$, in every characteristic.
4. If $u(x)\ne0$ for some word $x$, the total degree of $Q_u$ is exactly $n$.
5. For a ring homomorphism $f:R\to S$ into a commutative semiring $S$, mapping the coefficients of $Q_u$ by $f$ gives $Q_{f\circ u}$.

## Depends on


None.

## Proof depends on

None.

## Expansion

The page is not ready because nothing settles it: The repository's only documented check for this development is the comparator configuration [VPVNP.json](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.json), listed in `lean/formalization.yaml`, which names one statement, `OAI.Computability.VPVNP.Standalone.vp_ne_vnp`. Its proof ([`vp_ne_vnp_of_uniform_P`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/SeparationConsequences.lean#L61-L68)) uses `P_isVNP` and the lower-bound chain, not `explicit_complete_family`; I did not find the lemmas of this page in that chain. The README of the repository calls its manuscripts "raw research data" and says that unformalized results "could have issues", so the preprint does not settle anything either. The lemmas are proved in Lean at the cited lines; the page becomes ready once a documented check names them, or a chain from a checked theorem is shown, or the page is given a proof from a settled source.

## Sources

- OpenAI, [paired exponent vectors, the polynomial of equation (1.1), and the lemmas on its coefficients, homogeneity, multilinearity, base change and total degree](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairedFamily.lean#L20-L87): the file states that the coefficient and degree calculations hold for every coefficient function over a commutative semiring.
