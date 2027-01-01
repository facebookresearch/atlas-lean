# Hausdorff separation

- [A compact subset of a Hausdorff space is closed](compact-in-hausdorff-closed.md)
- [Hausdorff space](hausdorff-space.md)
- [Products of Hausdorff spaces are Hausdorff](products-hausdorff.md)
- [In a Hausdorff space a compact set and a point outside it have disjoint open neighbourhoods](compact-point-separation-hausdorff.md)
- [The set where two continuous maps into a Hausdorff space agree is closed](hausdorff-agreement-set-closed.md)
- [A continuous map into a Hausdorff space has a closed graph](closed-graph-of-a-continuous-map.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](continuous-maps-agree-on-dense.md)
- [Separated neighbourhoods of two sets](separated-neighbourhoods-of-two-sets/README.md)

## When an action fails to descend to the Hausdorff reflection

The Hausdorff reflection $q_X:X\to X_{\mathrm{sep}}$ identifies two points exactly when every continuous map to a Hausdorff space takes the same value on them. Give the result the quotient topology. If a topological group $G$ acts continuously on $X$, each translation preserves this relation. There is only one possible action downstairs: $g\cdot q_X(x)=q_X(g\cdot x)$. Each translation is continuous by descent through $q_X$, and each orbit map is continuous by fixing $x$ upstairs. **Joint** continuity asks for more.

When $G$ is locally compact Hausdorff, [product with $G$ preserves quotient maps](../../not-yet-classified/quotient-product/prod-map-right.md). Since the composite of the proposed action with $\mathrm{id}_G\times q_X$ is continuous, the [quotient-map test](../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md) gives joint continuity. Here is what can happen without local compactness.

**A reflection with a fan as its image.** In a space $Y$ take isolated points $z$ and $a_{nm}$ for $n,m\ge1$. Add a point $b_n$ to each row $n$, with basic neighbourhoods $\{b_n,z\}\cup\{a_{nm}:m\ge M\}$. The constant sequence at $z$ converges to every $b_n$, so all their images agree under any continuous map into a Hausdorff space. Collapse just these points to an apex $*$, obtaining $q:Y\to F$. The other points remain isolated, and a neighbourhood of $*$ contains a tail in every row, with its own cutoff. This quotient is Hausdorff: a tail can omit any specified row point. Thus $q$ really is the Hausdorff reflection.

**Two topologies on the same set.** Let $G=(\mathbb Q,+)$ with its usual topology and $X=G\times Y$. Write $P$ for the set $G\times F$ with the quotient topology for $p=\mathrm{id}_G\times q$. This is $X_{\mathrm{sep}}$: its topology contains the [Hausdorff product topology](products-hausdorff.md), and every Hausdorff-valued continuous map on $X$ is constant on each $p$-fibre by restriction to a slice $\{t\}\times Y$, so factors continuously through $P$.

In fact $P$ has strictly more closed sets than the ordinary product. For each $n$ choose rationals $r_{nm}$ tending, as $m\to\infty$, to $s_n=\sqrt2/(n+1)$. The set $D=\{(r_{nm},q(a_{nm})):n,m\ge1\}$ is closed in $P$. To see that its preimage is closed, at $(t,b_n)$ choose a rational interval about $t$ whose real closure misses $s_n$, then discard the finitely many row terms in that interval. Over $z$ the preimage is empty, and over each isolated $a_{nm}$ its section is a singleton. In the ordinary product, however, $(0,*)$ is in the closure of $D$ but not in $D$: given an interval about zero and a fan neighbourhood, first choose $s_n$ inside the corresponding real interval, then take $m$ late enough for both the interval and the tail of row $n$.

**Why this obstructs an action.** Let $G$ act on $X$ by $h\cdot(t,y)=(h+t,y)$, jointly continuously. The map $j:F\to P$, $j(u)=(0,u)$, is continuous: $j\circ q$ is the continuous map $y\mapsto p(0,y)$ and $q$ is quotient. If the descended action on $P$ were jointly continuous, then $(h,u)\mapsto h\cdot j(u)=(h,u)$ would be continuous from the ordinary product $G\times F$ to $P$. Its preimage of $D$ is not closed. Thus the descended action is separately but not jointly continuous. Since $\mathbb Q$ is already Hausdorff, replacing the acting group by its own Hausdorff reflection changes nothing here.

[Paulin, *Topologie, analyse et calcul différentiel*, E.94, pp.283–284](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=283) poses the product and action assertions; the counterexample is the deduction above, not the book’s indication. For the positive quotient-product theorem see [E. Michael, *Bi-quotient maps and cartesian products of quotient maps*, p.288, discussion of Whitehead’s lemma](https://www.numdam.org/item/10.5802/aif.301.pdf#page=3).
