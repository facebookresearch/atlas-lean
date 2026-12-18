# Dehn twist about a simple closed curve

The left Dehn twist $T_\alpha \in \mathrm{Mod}(S)$ about an isotopy class $\alpha$ of simple closed curves on an oriented surface $S$ is supported in an annular neighborhood of a representative $a \in \alpha$, where it performs one full $2\pi$ turn to the left as a crossing arc traverses the annulus, and acts on homology by the transvection $x \mapsto x + \hat{\imath}(x, [a])[a]$.

**Definition (Dehn twist — Farb–Margalit, Section 3.1).** Let $A = S^1 \times [0, 1]$ with coordinates $(\theta, t)$ ($\theta \in \mathbb{R}/2\pi\mathbb{Z}$, $t \in [0, 1]$) be the standard annulus oriented via its polar embedding $(\theta, t) \mapsto (t + 1)e^{i\theta} \in \mathbb{R}^2$, and define the **model left twist** $T : A \to A$ by

$$
T(\theta, t) = (\theta + 2\pi t,\, t),
$$

which is an orientation-preserving homeomorphism of $A$ fixing $\partial A$ pointwise (a crossing radial arc turns to the left as it enters $A$ from either boundary component). Given an isotopy class $\alpha$ of simple closed curves on an oriented surface $S$, choose a representative $a \in \alpha$ and an orientation-preserving embedding $\phi : A \hookrightarrow S$ mapping $S^1 \times \{\tfrac{1}{2}\}$ onto $a$. The **left Dehn twist** $T_\alpha \in \mathrm{Mod}(S)$ is the isotopy class of the homeomorphism $T_a : S \to S$ given by $\phi \circ T \circ \phi^{-1}$ on $\phi(A)$ and the identity on $S \setminus \phi(A)$.

**Basic properties.**

1. $T_\alpha$ depends only on the unoriented isotopy class $\alpha$ (independent of the representative $a$, the orientation of $a$, and the annular embedding $\phi$).
2. $T_\alpha = 1$ in $\mathrm{Mod}(S)$ if and only if $\alpha$ bounds an embedded disk or a once-punctured disk in $S$ (by contrast, twists about boundary-parallel curves are nontrivial in $\mathrm{Mod}(S)$ because homeomorphisms and isotopies fix $\partial S$ pointwise).
3. On $H_1(S; \mathbb{Z})$, $T_\alpha$ acts by the symplectic transvection $T_{\alpha, *}(x) = x + \hat{\imath}(x, [a])[a]$ (independent of the chosen orientation of $a$; note that Farb–Margalit Proposition 6.3 writes $\hat{\imath}$ with the arguments reversed, so their $\hat{\imath}([a], x)$ equals this page's $\hat{\imath}(x, [a])$, and for every $k \in \mathbb{Z}$, $T_\alpha^k$ acts by $x \mapsto x + k\,\hat{\imath}(x, [a])[a]$).

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)

## Proof depends on

None.

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 3 (Section 3.1) and Chapter 6 (Proposition 6.3).
