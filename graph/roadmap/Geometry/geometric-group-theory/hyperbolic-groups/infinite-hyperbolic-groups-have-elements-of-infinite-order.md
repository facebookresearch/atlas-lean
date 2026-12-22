# Every infinite word-hyperbolic group has an element of infinite order

Every infinite word-hyperbolic group contains an element of infinite order.

## Depends on

- [Word-hyperbolic groups](is-hyperbolic.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

- [Hyperbolicity does not depend on the finite generating set](is-delta-hyperbolic-of-is-hyperbolic.md)
- [Geodesic triangles in a hyperbolic space are thin](../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)

## Expansion

- Define a geodesic triangle in a metric space to be $\delta$-slim if each of its sides lies within distance $\delta$ of the union of the other two (Löh, 2022, Definition 6.2.1).
- Prove that if $G$ is word-hyperbolic, then for every finite generating set $S$ there is $\delta\ge0$ such that every geodesic triangle in the geometric realisation of $\mathrm{Cay}(G,S)$ is $\delta$-slim (not covered in Löh, 2022, §6.3).
- Define, for a finite generating set $S$ of $G$ and $g\in G$, the cone type $\mathrm{Cone}_S(g)=\{h\in G : d_S(e,gh)\ge d_S(e,g)+d_S(e,h)\}$ (Löh, 2022, Definition 6.5.2).
- Define, for $r\ge0$ and $g\in G$, the $r$-past $P^r_S(g)=\{h\in G : d_S(e,h)\le r,\ d_S(e,gh)\le d_S(e,g)\}$ (Löh, 2022, proof of Proposition 6.5.4).
- Prove that if every geodesic triangle in a geodesic space $X$ is $\delta$-slim, and two geodesics $\gamma\colon[0,\ell]\to X$ and $\gamma'\colon[0,\ell']\to X$ start at the same point and end at distance at most $D$, then $d(\gamma(t),\gamma'(t))\le 2\delta+D$ for all $t\le\min(\ell,\ell')$ (stated without proof in Löh, 2022, Lemma 6.5.5).
- Prove that if every geodesic triangle in the geometric realisation of $\mathrm{Cay}(G,S)$ is $\delta$-slim and $r=2\delta+2$, then any two elements of $G$ with the same $r$-past have the same cone type (Löh, 2022, proof of Proposition 6.5.4).
- Prove that such a group $G$ has only finitely many cone types with respect to $S$ (Löh, 2022, Proposition 6.5.4).
- Prove that if $G$ is infinite and has only finitely many cone types with respect to $S$, then some $g\in G$ factors as $g=g'hg''$ with $h\ne e$, $d_S(e,g)=d_S(e,g')+d_S(e,h)+d_S(e,g'')$ and $\mathrm{Cone}_S(g')=\mathrm{Cone}_S(g'h)$ (Löh, 2022, proof of Proposition 6.5.6).
- Prove that for such $g'$ and $h$, $d_S(e,g'h^n)\ge d_S(e,g')+n\,d_S(e,h)$ for every $n\ge1$ (Löh, 2022, proof of Proposition 6.5.6).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 6.5.1 with Propositions 6.5.4 and 6.5.6.
