# Birkhoff's representation theorem for finite distributive lattices

Every finite distributive lattice is isomorphic to the lattice of down-sets of the poset of its join-irreducible elements, ordered by inclusion; conversely the down-sets of any finite poset form a distributive lattice.

A *lattice* is a partially ordered set $(D,\le)$ in which any two elements $x,y$ have a least upper bound $x\vee y$ and a greatest lower bound $x\wedge y$; it is *distributive* if $x\wedge(y\vee z)=(x\wedge y)\vee(x\wedge z)$ for all $x,y,z$. An element $j$ of a finite lattice $D$ is *join-irreducible* if $j$ is not the least element of $D$ and $j=x\vee y$ implies $j=x$ or $j=y$; let $J(D)$ be the set of join-irreducible elements with the order of $D$. For a finite poset $P$, a *down-set* (order ideal) is a subset $I\subseteq P$ with $y\le x\in I\Rightarrow y\in I$, and $\mathcal O(P)$ is the set of down-sets ordered by inclusion, a lattice with $\vee=\cup$ and $\wedge=\cap$.

**Theorem.**

1. For every finite poset $P$, $\mathcal O(P)$ is a distributive lattice, and $J(\mathcal O(P))$ is isomorphic to $P$, via $x\mapsto\{y\in P:y\le x\}$.
2. For every finite distributive lattice $D$, the map

$$D\to\mathcal O(J(D)),\qquad x\mapsto\{j\in J(D):j\le x\},$$

is an isomorphism of lattices.

Consequently $P\mapsto\mathcal O(P)$ is a bijection from isomorphism classes of finite posets to isomorphism classes of finite distributive lattices. The empty poset gives the one-element lattice.

## Context

Undergraduate-to-graduate lattice theory. Birkhoff's theorem, also called the fundamental theorem for finite distributive lattices, reduces finite distributive lattices to finite posets and is the standard way to realize a distributive lattice arising in combinatorics as a lattice of down-sets.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Down-sets are closed under union and intersection, which distribute over each other, so $\mathcal O(P)$ is a distributive lattice; a down-set is join-irreducible exactly when it has a unique maximal element $x$, that is when it is $\{y:y\le x\}$. For a finite distributive lattice $D$, every element is the join of the join-irreducibles below it, so the map is injective and preserves order in both directions; it preserves meets by definition, and preserves joins because distributivity makes a join-irreducible $j\le x\vee y$ satisfy $j=(j\wedge x)\vee(j\wedge y)$, hence $j\le x$ or $j\le y$. Surjectivity: a down-set $I$ of $J(D)$ is the image of $\bigvee I$, since a join-irreducible below $\bigvee I$ lies below some element of $I$ by the same argument.

## Sources

- Garrett Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), no. 3, 443–454. <https://doi.org/10.1215/s0012-7094-37-00334-x>
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2011, Ch. 3, Section 3.4, Theorem 3.4.1. <https://doi.org/10.1017/CBO9781139058520>
