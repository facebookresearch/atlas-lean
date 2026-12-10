# Graded commutativity of the cup product

Let $Y\subseteq X$ be any subspace and $R$ a commutative ring with identity. For classes $a\in H^p(X,Y;R)$ and $b\in H^q(X,Y;R)$ the **relative** cup product satisfies

$$a\smile b=(-1)^{pq}b\smile a\quad\text{in }H^{p+q}(X,Y;R).$$

The same sign interchanges the two mixed products, with one class absolute and one relative. Taking $Y=\varnothing$ gives the usual statement for $H^*(X;R)$. No openness or CW assumption on $Y$ is needed.

## Proof sketch

**Why the products exist.** The absolute cup product supplies the ordered faces, Leibniz rule and absolute unit. Relative cochains form the subcomplex cut out by restriction to a subspace: here it is the kernel of restriction to $Y$. In the front-face/back-face formula for $u\smile v$, if a simplex lies in $Y$, both of its faces do too. Thus it suffices that **one** factor vanish on chains in $Y$. Relative cochains form a two-sided differential ideal in the absolute cochain algebra. The signed Leibniz rule descends to products on cohomology: with the other factor a cocycle, changing either factor by a coboundary changes the product by a coboundary, relative whenever required. Change representatives one at a time. Associativity comes from cutting the simplex at two vertices. For a map of pairs $f:(X,Y)\to(X',Y')$, cutting a simplex and postcomposing with $f$ commute, so $f^*(a\smile b)=f^*a\smile f^*b$ for all three products. The absolute unit acts on the relative groups; it need not be a relative class. Nor does the cohomology of this ideal have to embed in absolute cohomology: by [the pair sequence](cohomology-long-exact-sequence-pair.md), $H^1([0,1],\{0,1\};\mathbb Z)\cong\mathbb Z$ but $H^1([0,1];\mathbb Z)=0$.

**Why the sign holds in the relative group.** Reverse the order of the vertices of each singular $n$-simplex, multiplying by $\epsilon_n=(-1)^{n(n+1)/2}$. The resulting chain map $\rho$ interchanges the two faces of a cut, reversing each face. Commutativity in $R$ and $\epsilon_{p+q}=(-1)^{pq}\epsilon_p\epsilon_q$ therefore give

$$\rho^*u\smile\rho^*v=(-1)^{pq}\rho^*(v\smile u).$$

The prism chain homotopy from the identity to $\rho$ uses, on a simplex $\sigma$, only simplices factoring through $\sigma$. Thus **both** $\rho$ and its homotopy preserve chains in $Y$. The dual homotopy restricts to cochains vanishing on $Y$, so $\rho^*$ acts as the identity on relative as well as absolute cohomology. This proves the formula in the claimed target, not merely after forgetting $Y$. The original ordered cochain multiplication is not itself graded commutative: a $0$-cochain to the left of a $1$-cochain samples the initial vertex of an edge; on the right it samples the final vertex.

## Depends on

- [The cup product in singular cohomology](cup-product.md)
- [Relative singular cohomology](relative-cohomology.md)

## Expansion

Formalize the signed vertex-reversal chain map and a chain homotopy from the identity to it that sends every chain in $Y$ to a chain in $Y$. Dualize the homotopy on the kernel of restriction to $Y$. Then use the parity of reversal in degrees $p$, $q$ and $p+q$ to prove the signed interchange in relative cohomology, first between the absolute–relative and relative–absolute products and then for the product of two relative classes of the same pair.

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=170), ENS 2009–10, «Version très préliminaire», §7.3, pp.170–172: the face formula, Proposition 7.5 and descent, three relative products, Proposition 7.6. The proof of 7.6 is referred out, not given there.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=218), §3.2, printed pp.209–212, relative products, Proposition 3.10 and Theorem 3.11 (3.14 in the original numbering): the signed reversal and its chain homotopy preserve the subspace. The case here has a single relative subspace; no construction with two different supports is required.
- [Tau Ceti, *Algebraic topology of spaces and manifolds*](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/AlgebraicTopology/README.md#62-products-and-category), §6.2: roadmap scope for absolute-relative and same-pair cup products.
