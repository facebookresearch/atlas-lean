# Enhanced oscillator representations

Let $F$ be a local field of characteristic $0$, $\psi : F \to \mathbb{C}^\times$ a nontrivial unitary character, $\epsilon \in \{1, -1\}$, and $D$ either $F$, a quadratic field extension of $F$, or a quaternion division algebra with centre $F$, with the involutive anti-automorphism $a \mapsto a^\iota$ of $D$ that is the identity, the nontrivial Galois automorphism, or the main involution, respectively. An $\epsilon$-Hermitian right $D$-vector space is a finite-dimensional right $D$-vector space $U$ with a nondegenerate $F$-bilinear map $\langle\ ,\ \rangle_U : U \times U \to D$ such that

$$\langle u, u'a \rangle_U = \langle u, u' \rangle_U\, a, \qquad \langle u, u' \rangle_U = \epsilon\, \langle u', u \rangle_U^\iota \qquad (u, u' \in U,\ a \in D);$$

$-\epsilon$-Hermitian left $D$-vector spaces $V$ are defined in the same way with left scalars. Let $G(U)$ be the isometry group of $U$. When $U$ is symplectic, that is $(D, \epsilon) = (F, -1)$, let $\bar G(U)$ be the [metaplectic](../metaplectic-group-and-local-weil-representation.md) double cover of $G(U)$, the topological central extension of $G(U)$ by $\{\pm 1\}$ that does not split unless $U = 0$ or $F \cong \mathbb{C}$, and let $\varepsilon_U$ be the nontrivial element of the kernel of $\bar G(U) \to G(U)$; otherwise let $\bar G(U) = G(U)$.

- For a symplectic $F$-space $(W, \langle\ ,\ \rangle_W)$, the Heisenberg group $\mathrm{H}(W)$ is $W \times F$ with the product $(w, t)(w', t') = (w + w',\ t + t' + \langle w, w' \rangle_W)$, as in the source; its centre is $\{0\} \times F \cong F$. The page [Stone–von Neumann theorem](../stone-von-neumann-theorem.md) writes the product with $\tfrac12 \langle w, w' \rangle_W$ instead, and $(w, t) \mapsto (w, t/2)$ is an isomorphism from the group here onto the group there.
- For $U$ and $V$ as above, $U \otimes_D V$ is a symplectic $F$-space under

    $$\langle u \otimes v, u' \otimes v' \rangle = \frac{\langle u, u' \rangle_U \langle v, v' \rangle_V^\iota + \langle v, v' \rangle_V \langle u, u' \rangle_U^\iota}{2},$$

    and $\bar G(U)$ acts on $\mathrm{H}(U \otimes_D V)$, through $G(U)$, by $g \cdot (\sum_i u_i \otimes v_i,\ t) = (\sum_i g(u_i) \otimes v_i,\ t)$. Write $\bar J_U(V) = \bar G(U) \ltimes \mathrm{H}(U \otimes_D V)$.
- A smooth oscillator representation of $\bar J_U(V)$ is a representation whose restriction to $\mathrm{H}(U \otimes_D V)$ is irreducible with central character $\psi$, taken among smooth representations when $F$ is non-archimedean and among moderate growth smooth Fréchet representations when $F$ is archimedean.

An enhanced oscillator representation of $\bar G(U)$ is a pair $(V, \omega)$ of a $-\epsilon$-Hermitian left $D$-vector space $V$ and a smooth oscillator representation $\omega$ of $\bar J_U(V)$ that is genuine: when $U$ is symplectic, $\varepsilon_U$ acts on $\omega$ as the scalar $(-1)^{\dim V}$. Two of them, $(V_1, \omega_1)$ and $(V_2, \omega_2)$, are isomorphic when some isometry $V_1 \to V_2$ makes $\omega_1$ isomorphic to $\omega_2$ through the induced isomorphism $\bar J_U(V_1) \cong \bar J_U(V_2)$. The isomorphism classes form a commutative monoid $\widehat{W}^+_U$ under

$$(V_1, \omega_1) + (V_2, \omega_2) = (V_1 \oplus V_2,\ \omega_1 \otimes \omega_2),$$

where $V_1 \oplus V_2$ is the orthogonal direct sum and $(g, (w_1 + w_2,\ t_1 + t_2))$, for $g \in \bar G(U)$, $w_i \in U \otimes_D V_i$ and $t_i \in F$, acts on $\omega_1 \otimes \omega_2$ as $(g, (w_1, t_1)) \otimes (g, (w_2, t_2))$.

## Depends on

- [Metaplectic group and the local Weil representation](../metaplectic-group-and-local-weil-representation.md), for the metaplectic cover
- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for the Heisenberg group, in the normalization noted above
- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth representations of the groups $\bar J_U(V)$ when $F$ is non-archimedean
- [Casselman–Wallach globalization theorem](../../../reductive-groups-over-local-fields/representations-of-real-reductive-groups/casselman-wallach-globalization.md), for moderate growth smooth Fréchet representations when $F$ is archimedean, which the source uses for the almost linear Nash groups $\bar J_U(V)$

## Proof depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for the sum of two enhanced oscillator representations when $F$ is non-archimedean (its items 1 and 3)

## Expansion

A good expansion adds a page stating the smooth form of the Stone–von Neumann theorem for Heisenberg groups over archimedean $F$, for moderate growth smooth Fréchet representations, which the source cites from du Cloux (§7.2, p. 43).

## Sources

- B. Sun and C.-B. Zhu, Conservation relations for local theta correspondence, arXiv:1204.2969v3 (2014), <https://arxiv.org/abs/1204.2969v3>; the arXiv listing states that the paper is to appear in J. Amer. Math. Soc. (listing read 2026-12-29): §1.1, pp. 1–2, for $(F, D, \epsilon)$, the spaces, equation (1), Definition 1.1 and $\bar G(U)$; §1.2, Definition 1.3, p. 3; §1.4, Definition 1.8 and the monoid $\widehat{W}^+_U$, pp. 5–6; §7.1, pp. 41–42, for the archimedean versions.
- F. du Cloux, Représentations tempérées des groupes de Lie nilpotents, J. Funct. Anal. 85 (1989), 420–457, for the smooth Stone–von Neumann theorem over archimedean $F$, cited in Sun and Zhu, §7.2, p. 43 (not read; unverified).
