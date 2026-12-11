# The lantern relation in mapping class groups

In the mapping class group of a four-holed sphere $S_{0, 4}$ with outer boundary curve $d$, inner boundary curves $a, b, c$ arranged counterclockwise, and interior curves $x, y, z$ encircling $\{a, b\}$, $\{b, c\}$, $\{c, a\}$ respectively, the seven left Dehn twists satisfy the lantern relation $T_a T_b T_c T_d = T_x T_z T_y$.

**Theorem (Lantern Relation — Dehn, 1938; Johnson, 1979; Farb–Margalit, Proposition 5.1).** Let $S_{0, 4}$ be an oriented planar disk with three open subdisks removed, having outer boundary component $d$ and inner boundary components $a, b, c$ arranged in counterclockwise order. Let $x, y, z$ be the three essential simple closed curves in $S_{0, 4}$ encircling the pairs $\{a, b\}$, $\{b, c\}$, and $\{c, a\}$, respectively (each pairwise intersecting twice, $i(x, y) = i(y, z) = i(z, x) = 2$). Then in $\mathrm{Mod}(S_{0, 4})$ (and in $\mathrm{Mod}(S)$ for any oriented surface $S$ containing an embedded copy of $S_{0, 4}$),

$$
T_a T_b T_c T_d = T_x T_z T_y.
$$

Note that the four boundary twists $T_a, T_b, T_c, T_d$ are central in $\mathrm{Mod}(S_{0, 4})$ and commute with all seven twists, whereas the three interior twists $T_x, T_y, T_z$ do not commute, so only their cyclic order $(T_x T_z T_y = T_z T_y T_x = T_y T_x T_z)$ is preserved (and reversing the counterclockwise labeling $a, b, c$ swaps $T_x T_z T_y$ with $T_x T_y T_z$).

**Proof outline.** Apply the Alexander method to a collection of three pairwise disjoint arcs $\alpha_1, \alpha_2, \alpha_3$ connecting the outer boundary $d$ to the three inner boundary components $a, b, c$ (cutting $S_{0, 4}$ into a single disk), or evaluate the induced left-twist automorphisms on $\pi_1(S_{0, 4}) \cong F_3$: direct tracking confirms that $T_x T_z T_y$ and $T_a T_b T_c T_d$ induce the identical mapping on every arc (modulo boundary-fixing isotopy). The lantern relation is the key algebraic relation forcing the abelianization $H_1(\mathrm{Mod}(S_g); \mathbb{Z})$ to vanish for $g \ge 3$.

## Depends on

- [Dehn twist about a simple closed curve](dehn-twist.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Proof depends on

- [The Alexander method for mapping classes](alexander-method.md)
- [Dehn twist about a simple closed curve](dehn-twist.md)

## Sources

- Max Dehn, *Die Gruppe der Abbildungsklassen*, Acta Mathematica 69 (1938), 135–206, [DOI 10.1007/BF02547712](https://doi.org/10.1007/BF02547712).
- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 5, Section 5.1, Proposition 5.1.
- Dennis Johnson, *Homeomorphisms of a surface which act trivially on homology*, Proceedings of the American Mathematical Society 75 (1979), 119–125, [DOI 10.1090/S0002-9939-1979-0529227-4](https://doi.org/10.1090/S0002-9939-1979-0529227-4).
