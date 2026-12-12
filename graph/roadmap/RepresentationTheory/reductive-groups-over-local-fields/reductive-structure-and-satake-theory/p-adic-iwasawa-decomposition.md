# Iwasawa decomposition and Haar integration for p-adic reductive groups

For an unramified connected reductive group $G$ over a non-archimedean local field $F$ with Borel subgroup $B = TU$ and hyperspecial maximal compact subgroup $K$, one has $G(F) = B(F)K$ and an exact Iwasawa Haar integration formula.

Let $F$ be a non-archimedean local field with ring of integers $\mathcal{O}_F$, and let $\mathbf{G}$ be an unramified connected reductive group over $F$ (i.e. quasi-split over $F$ and split over an unramified finite extension of $F$), admitting a reductive smooth group scheme model $\mathcal{G}$ over $\mathcal{O}_F$ with hyperspecial maximal compact open subgroup $K = \mathcal{G}(\mathcal{O}_F) \subset G = \mathbf{G}(F)$. Let $B = TU$ be an $F$-rational Borel subgroup of $\mathbf{G}$ extending to a Borel subgroup scheme of $\mathcal{G}$ over $\mathcal{O}_F$, with maximal torus $T$ and unipotent radical $U$. Assume that $T$ is the generic fibre of a maximal torus of that Borel subgroup scheme. Let $\delta_B(t) = \lvert \det(\mathrm{Ad}(t)|_{\mathrm{Lie}(U)}) \rvert_F$ be the modulus character of $B(F)$.

Normalize Haar measures $dg$ on $G$, $dt$ on $T(F)$, $du$ on $U(F)$, and $dk$ on $K$ so that

$$\mathrm{vol}_{dg}(K) = \mathrm{vol}_{dt}(T(F) \cap K) = \mathrm{vol}_{du}(U(F) \cap K) = \mathrm{vol}_{dk}(K) = 1.$$

**Theorem ($p$-adic Iwasawa decomposition and integration formula).**

1. **Group decomposition.** Every element $g \in G(F)$ admits a factorization $g = b k = t u k$ with $b = tu \in B(F)$, $t \in T(F)$, $u \in U(F)$, and $k \in K$; hence $G(F) = B(F) K = T(F) U(F) K$. Moreover, $t$ is uniquely determined modulo $T(F) \cap K$.
2. **Haar integration formula.** For every $f \in L^1(G(F), dg)$ (in particular every $f \in C_c^\infty(G(F))$),

    $$\int_{G(F)} f(g)\,dg = \int_{T(F)} \int_{U(F)} \int_K f(t u k)\,dt\,du\,dk = \int_{U(F)} \int_{T(F)} \int_K f(u t k)\,\delta_B(t)^{-1}\,du\,dt\,dk.$$

Normalization check: under left multiplication by $b_0 = t_0 u_0 \in B(F)$, the product measure $dt\,du$ in $(t, u)$-coordinates ($b = tu$) is already a left Haar measure on $B(F)$, whereas in $(u, t)$-coordinates ($b = ut$) the change of variables $u' = t u t^{-1}$ satisfies $du' = \delta_B(t)\,du$, so $\delta_B(t)^{-1}\,du\,dt$ is the matching left Haar measure. Because $G(F)$ is unimodular and $K$ is compact, $dg = d_L b\,dk$ holds with no extra factor in $g = tuk$ coordinates and with $\delta_B(t)^{-1}$ in $g = utk$ coordinates. More generally, for any connected reductive group over $F$, minimal parabolic $P_0 = M_0 N_0$, and special maximal compact subgroup $\tilde{K}$ fixing a special vertex in the apartment of a maximal split torus $A_0 \subset M_0$, $G(F) = P_0(F)\tilde{K}$ holds with the same integration formula.

## Depends on

- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for connected reductive groups over non-archimedean local fields
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](../representations-of-p-adic-reductive-groups/parabolic-subgroups-buildings-and-moy-prasad-filtrations.md), for special and hyperspecial maximal compact subgroups and minimal parabolic subgroups
- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md), for parabolic subgroups and Levi decompositions
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for Haar measures and modulus characters on locally compact groups

## Proof depends on

- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](../representations-of-p-adic-reductive-groups/parabolic-subgroups-buildings-and-moy-prasad-filtrations.md), for the Bruhat–Tits building and transitivity of $K$ on chambers / minimal parabolics
- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md), for the rational Bruhat decomposition over the residue field and over $F$
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for the left Haar measure decomposition $dg = d_L b\,dk$ on $G = BK$

## Sources

- F. Bruhat and J. Tits, "Groupes réductifs sur un corps local. I", Publ. Math. IHÉS 41 (1972), 5–251, Proposition 4.4.3 and §4.4.4 ([Numdam](https://www.numdam.org/item/PMIHES_1972__41__5_0/)).
- P. Cartier, "Representations of p-adic groups: a survey", Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, pp. 111–155, §3.3 and §3.5 ([AMS](https://www.ams.org/books/pspum/033.1/)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.6 (Spherical representations, Iwasawa decomposition) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
