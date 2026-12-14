# The Kock–Lawvere axiom

Let $\mathcal E$ be a braided cartesian monoidal category, let $R$ be a commutative ring
object, and let $D\hookrightarrow R$ be its [object of first-order infinitesimals](first-order-infinitesimals.md),
the chosen equalizer of $x\mapsto x\cdot x$ and $0$, assumed to exist and to carry a
[closed structure](../../../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md), so that the exponential $R^D$ exists. Define

$$
\alpha:R\times R\longrightarrow R^D,
\qquad \alpha(a,b)(d)=a+d\,b,
$$

as the exponential transpose of $((a,b),d)\mapsto a+d\,b$ (the [affine map](affine-map.md) of the coordinate of $D$). The **Kock–Lawvere axiom**
(Axiom 1) says that this specific morphism $\alpha$ is an isomorphism.

## Related topics

- [Constant Part](constant-part.md): under the axiom, $\beta = \operatorname{pr}_1 \circ \alpha^{-1} : R^D \to R$.
- [Slope](slope.md): under the axiom, $\gamma = \operatorname{pr}_2 \circ \alpha^{-1} : R^D \to R$.
- [Has Unique Affine Expansion](has-unique-affine-expansion.md): unique affine expansions $F(t, e) = a(t) + \varepsilon(e)\, b(t)$ of morphisms $T \times E \to R$, for a coordinate $\varepsilon : E \to R$.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, Axiom 1 and (1.1), (1.3); §II.5, Proposition 5.1 and
  (5.3)–(5.4).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
