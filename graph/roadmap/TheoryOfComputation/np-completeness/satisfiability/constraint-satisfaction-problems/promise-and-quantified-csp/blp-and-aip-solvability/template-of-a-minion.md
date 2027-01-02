# The template of a minion with a bounded left domain

Every nonempty minion gives, for each size $r$ of the left domain and each arity $h\ge r$, a promise template with one relation. If the minion has rank at most $r$, its polymorphisms imitate the minion up to arity $h$, as the [theorem on this template](bounded-arity-template.md) says.

Let $\mathscr M$ be a [minion](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md) with $\mathscr M^{(n)}\ne\emptyset$ for some $n$; then $\mathscr M^{(n)}\ne\emptyset$ for every $n\ge1$, as there is a map from $[n]$ to $[m]$ for all $n,m\ge1$. Let $h\ge r\ge1$ be integers. The template $\mathbb T_{r,h}(\mathscr M)=(\mathbb A,\mathbb B)$ consists of two structures with one relation symbol $R$, whose coordinates are indexed by the set $[r]^{[h]}$ of all maps $a\colon[h]\to[r]$, so that $R$ has arity $r^h$:

- $A=[r]$, and $R^{\mathbb A}=\{t_1,\dots,t_h\}$, where the coordinate of $t_i$ at $a$ is $a(i)$;
- $B=\mathscr M^{(r)}$, and $R^{\mathbb B}=\{(f^a)_{a\in[r]^{[h]}}:f\in\mathscr M^{(h)}\}$, where $f^a\in\mathscr M^{(r)}$ is the minor of $f$ along $a$.

So $|R^{\mathbb A}|\le h$, with equality for $r\ge2$. For $f\in\mathscr M^{(1)}$ the map $A\to B$ that sends $j$ to the minor of $f$ along the map $[1]\to[r]$, $1\mapsto j$, is a homomorphism $\mathbb A\to\mathbb B$. If $\mathscr M^{(r)}$ is finite, then $\mathbb B$ is finite. If it is infinite, the template is one in the wider sense that allows an infinite right side, and $\mathrm{Pol}(\mathbb A,\mathbb B)$ is defined by the same condition as for [finite templates](../polymorphism-minion-of-a-promise-template.md).

## Depends on

- [Minions, minion homomorphisms and pp-constructions](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)
- [The polymorphism minion Pol(A,B) of a promise template](../polymorphism-minion-of-a-promise-template.md)

## Proof depends on

- [Minions, minion homomorphisms and pp-constructions](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md), for the composition of minors

## Expansion

First compare this template with the one that the cited article uses. A good expansion states the homomorphism $\mathbb A\to\mathbb B$ as a lemma of its own.

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §7, for templates that represent the elements of a minion of bounded arity.
- The template in this form is derived here.
