# The coinduction unit followed by the norm is multiplication by the index

Let $k$ be a commutative ring, $G$ a group, $H$ a subgroup of $G$ of finite index $(G : H)$ and $A$ a $k$-linear representation of $G$. Let $\iota_A \colon A \to \operatorname{Coind}_H^G(\operatorname{Res}_H A)$ be the unit at $A$ of the adjunction in which coinduction is right adjoint to restriction to $H$, and let $\nu_A \colon \operatorname{Coind}_H^G(\operatorname{Res}_H A) \to A$ be the counit at $A$ of the adjunction in which coinduction is left adjoint to restriction to $H$ (an adjunction defined given a decision procedure for whether two elements of $G$ lie in the same right coset of $H$). Then $\nu_A \circ \iota_A = (G : H) \cdot \mathrm{id}_A$ as morphisms of representations $A \to A$.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, Chapter II, proof of Proposition 1.30, p. 70, which shows, for a $G$-module $M$, that the map $M \to \operatorname{Ind}_H^G(M)$ sending $m$ to $g \mapsto gm$, followed by the map $\varphi \mapsto \sum_s s\,\varphi(s^{-1})$ back to $M$, the sum over representatives $s$ of the left cosets of $H$, is multiplication by $(G : H)$; the identification of these maps with the unit and the counit of the two adjunctions, and the form for $k$-linear representations, are derived here.
