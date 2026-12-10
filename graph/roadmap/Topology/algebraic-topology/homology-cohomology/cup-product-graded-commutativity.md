# Graded commutativity of the cup product

Let $Y\subseteq X$ be any subspace and $R$ a commutative ring with identity. For classes $a\in H^p(X,Y;R)$ and $b\in H^q(X,Y;R)$ the **relative** cup product satisfies

$$a\smile b=(-1)^{pq}b\smile a\quad\text{in }H^{p+q}(X,Y;R).$$

Taking $Y=\varnothing$ gives the usual statement for $H^*(X;R)$. No openness or CW assumption on $Y$ is needed.

## Proof sketch

**Why the products exist.** The cup product of cochains is $(\varphi\smile\psi)(\sigma)=\varphi(\sigma|[v_0,\dots,v_p])\,\psi(\sigma|[v_p,\dots,v_{p+q}])$. The coboundary is an antiderivation for it, so the product of two cocycles is a cocycle and its class depends only on the classes of the factors. If $\varphi$ or $\psi$ vanishes on chains in $Y$, then so does $\varphi\smile\psi$. This gives the three relative products $H^p(X;R)\times H^q(X,Y;R)\to H^{p+q}(X,Y;R)$, $H^p(X,Y;R)\times H^q(X;R)\to H^{p+q}(X,Y;R)$ and $H^p(X,Y;R)\times H^q(X,Y;R)\to H^{p+q}(X,Y;R)$, for an arbitrary subspace $Y$. Induced maps preserve cup products, in the relative case too.

**Why the sign holds in the relative group.** For a singular $n$-simplex $\sigma$, let $\bar\sigma$ be $\sigma$ preceded by the linear homeomorphism of the simplex that reverses the order of its vertices, and put $\rho(\sigma)=\epsilon_n\bar\sigma$ with $\epsilon_n=(-1)^{n(n+1)/2}$. Since $R$ is commutative and $\epsilon_{p+q}=(-1)^{pq}\epsilon_p\epsilon_q$,

$$\rho^*\varphi\smile\rho^*\psi=(-1)^{pq}\rho^*(\psi\smile\varphi).$$

The map $\rho$ is a chain map, and a prism operator $P$ gives a chain homotopy from the identity to $\rho$, so $\rho^*$ acts as the identity on cohomology. Both $\rho$ and $P$ take chains in $Y$ to chains in $Y$, so their duals act on relative cochains, and the formula holds in $H^{p+q}(X,Y;R)$ itself.

## Depends on

- [The cup product in singular cohomology](cup-product.md)
- [Relative singular cohomology](relative-cohomology.md)

## Expansion

Derived here, not stated by the cited sources:

- The same sign interchanges the two mixed products, with one class absolute and one relative: the dual of the homotopy above acts on absolute and relative cochains alike.
- Relative cochains, the kernel of restriction to $Y$, form a two-sided differential ideal in the absolute cochain algebra: in the front-face/back-face formula, a simplex in $Y$ has both of its faces in $Y$. With the other factor a cocycle, changing either factor by a coboundary changes the product by a coboundary, relative whenever required; change representatives one at a time. Associativity comes from cutting the simplex at two vertices. The absolute unit acts on the relative groups; it need not be a relative class. Nor does the cohomology of this ideal have to embed in absolute cohomology: by [the pair sequence](cohomology-long-exact-sequence-pair.md), $H^1([0,1],\{0,1\};\mathbb Z)\cong\mathbb Z$ but $H^1([0,1];\mathbb Z)=0$.
- The original ordered cochain multiplication is not itself graded commutative: a $0$-cochain to the left of a $1$-cochain samples the initial vertex of an edge; on the right it samples the final vertex.
- To formalize the result, define the signed vertex-reversal chain map and a chain homotopy from the identity to it that sends every chain in $Y$ to a chain in $Y$. Dualize the homotopy on the kernel of restriction to $Y$. Then use the parity of reversal in degrees $p$, $q$ and $p+q$ to prove the signed interchange in relative cohomology, first between the absolute–relative and relative–absolute products and then for the product of two relative classes of the same pair.

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=170), ENS 2009–10, «Version très préliminaire», §7.3, pp.170–172: the face formula, Proposition 7.5 and descent, the three relative products, and Proposition 7.6, stated for a commutative ring with unit and any subspace. The proof of 7.6 is referred out, not given there.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=218), §3.2, printed pp.209–212: relative products, Proposition 3.10, and Theorem 3.11 (3.14 in the original numbering) with its proof, in which the signed reversal and its chain homotopy preserve chains in the subspace.
