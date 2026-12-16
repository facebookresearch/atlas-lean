# Mapping class group of the torus is SL_2(Z)

The induced action of orientation-preserving homeomorphisms on $H_1(T^2; \mathbb{Z}) \cong \mathbb{Z}^2$ yields a canonical group isomorphism $\mathrm{Mod}(T^2) \xrightarrow{\sim} \mathrm{SL}_2(\mathbb{Z})$ (and $\mathrm{Mod}^{\pm}(T^2) \xrightarrow{\sim} \mathrm{GL}_2(\mathbb{Z})$), sending the left Dehn twists about a meridian and longitude to standard elementary transvections.

Let $T^2 = \mathbb{R}^2 / \mathbb{Z}^2$ be the oriented $2$-torus with positively oriented homology basis $\mu = [(1, 0)]$, $\lambda = [(0, 1)] \in H_1(T^2; \mathbb{Z}) \cong \mathbb{Z}^2$ (so $\hat{\imath}(\mu, \lambda) = +1$).

**Theorem (Farb–Margalit, Theorem 2.5 and §2.2.4).** The natural representation on first homology

$$
\Psi : \mathrm{Mod}(T^2) \xrightarrow{\;\sim\;} \mathrm{SL}_2(\mathbb{Z}),
\qquad
[f] \longmapsto f_* : H_1(T^2; \mathbb{Z}) \to H_1(T^2; \mathbb{Z}),
$$

is a group isomorphism (and extends to $\mathrm{Mod}^{\pm}(T^2) \xrightarrow{\sim} \mathrm{GL}_2(\mathbb{Z})$). Under $\Psi$ in the ordered basis $(\mu, \lambda)$, the left Dehn twists $T_\mu$ and $T_\lambda$ (acting by $x \mapsto x + \hat{\imath}(x, a)a$) map to the generating transvections

$$
\Psi(T_\mu) = \begin{pmatrix} 1 & -1 \\ 0 & 1 \end{pmatrix},
\qquad
\Psi(T_\lambda) = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},
$$

which satisfy the braid relation $T_\mu T_\lambda T_\mu = T_\lambda T_\mu T_\lambda$ (corresponding to the $90^\circ$ rotation matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$) and $(T_\mu T_\lambda)^6 = 1$ (since $(T_\mu T_\lambda T_\mu)^4 = 1$).

**Proof outline.** **Surjectivity:** every matrix $A \in \mathrm{SL}_2(\mathbb{Z})$ defines an orientation-preserving linear homeomorphism of $\mathbb{R}^2$ preserving $\mathbb{Z}^2$, descending to a homeomorphism $f_A : T^2 \to T^2$ with $\Psi([f_A]) = A$. **Injectivity:** if $f \in \operatorname{Homeo}^+(T^2)$ acts trivially on $H_1(T^2; \mathbb{Z}) = \pi_1(T^2)$, isotope $f$ to fix the basepoint $x_0 = (0, 0)$ and lift to a homeomorphism $\tilde{f} : \mathbb{R}^2 \to \mathbb{R}^2$ commuting with $\mathbb{Z}^2$-translations. After isotoping $f$ so that $f(\mu) = \mu$ and $f(\lambda) = \lambda$ pointwise (using the bigon criterion), $f$ restricts to a homeomorphism of the complementary open square $(0, 1)^2$ fixing its boundary pointwise, which is isotopic to the identity by the Alexander trick.

## Background

- [$\mathrm{SL}_2(\mathbb{Z})$ as an amalgamated free product](../ping-pong-and-free-subgroups/sl2z-as-an-amalgamated-free-product.md): amalgam splitting of $\mathrm{Mod}(T^2) \cong \mathrm{SL}_2(\mathbb{Z})$.

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Geometric and algebraic intersection numbers on a surface](geometric-and-algebraic-intersection-numbers.md)
- [Group isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Bigon criterion for minimal position of curves](bigon-criterion-for-minimal-position.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 2, Theorem 2.5 and Section 2.2.4.
