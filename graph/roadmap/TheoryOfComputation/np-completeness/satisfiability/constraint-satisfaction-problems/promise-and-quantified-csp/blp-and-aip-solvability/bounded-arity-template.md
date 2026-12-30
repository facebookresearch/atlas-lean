# Representing bounded-arity minors by a promise template

Let $h\ge r\ge1$ be integers and let $\mathscr M$ be a [minion](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md) with $\mathscr M^{(n)}\ne\emptyset$ for some $n$, of rank at most $r$: for every $n$, any two distinct elements of $\mathscr M^{(n)}$ have distinct minors along some map $[n]\to[r]$. Let $(\mathbb A,\mathbb B)$ be the [template $\mathbb T_{r,h}(\mathscr M)$](template-of-a-minion.md). So $|A|=r$ and $|R^{\mathbb A}|\le h$ for its relation symbol $R$. It has the following properties.

- The restrictions of $\mathscr M$ and $\mathrm{Pol}(\mathbb A,\mathbb B)$ to arities at most $h$ are isomorphic, with the minor maps between those arities. The isomorphism sends $f\in\mathscr M^{(n)}$ to the polymorphism $A^n\to B$ whose value at $a\in[r]^n$, read as a map $a\colon[n]\to[r]$, is the minor $f^a$.
- For every minion $\mathscr N$, a homomorphism $\mathscr N\to\mathrm{Pol}(\mathbb A,\mathbb B)$ exists exactly when there is a homomorphism from $\mathscr N$ to $\mathscr M$ up to arity $h$. The latter map is defined on all elements of arity at most $h$ and commutes with minors between those arities.

If $\mathscr M$ is locally finite (each arity has finitely many elements), then $\mathbb B$ is finite. The bound on $|R^{\mathbb A}|$ counts tuples, not coordinates of a tuple. It is the rank bound $r$, rather than the truncation arity $h$, that bounds the left domain in the reductions.

## Depends on

- [The template of a minion with a bounded left domain](template-of-a-minion.md)
- [Minions and minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)
- [The polymorphism minion of a template](../polymorphism-minion-of-a-promise-template.md)

## Proof depends on

- [The template of a minion with a bounded left domain](template-of-a-minion.md)
- [Minions, minion homomorphisms and pp-constructions](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md), for the composition of minors
- [The polymorphism minion Pol(A,B) of a promise template](../polymorphism-minion-of-a-promise-template.md), for polymorphisms as maps that preserve the relation coordinatewise, and their minors

## Expansion

First compare the statement with the cited theorem and corollary. The proof given with this page is short: a function $g\colon A^n\to B$ is a polymorphism exactly when for every map $s\colon[n]\to[h]$ some $f\in\mathscr M^{(h)}$ has $g(a\circ s)=f^a$ for all $a\colon[h]\to[r]$. A good expansion states this description as a lemma.

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §7, Theorem 7.1 and Corollary 7.6.
- The proof, with this template, is derived here.
