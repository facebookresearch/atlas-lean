# Representing bounded-arity minors by a promise template, as a statement

Let $h\ge r\ge1$ be integers and let $\mathscr M$ be a nonempty minion of rank at most $r$: any two distinct $n$-ary elements have distinct minors along some map $[n]\to[r]$. Here a template is a pair $(\mathbb A,\mathbb B)$ of structures of the same finite relational signature with a homomorphism $\mathbb A\to\mathbb B$, where $\mathbb B$ is not required to be finite, and $\mathrm{Pol}(\mathbb A,\mathbb B)$ is defined as for finite templates: in arity $n$ it consists of the homomorphisms $\mathbb A^n\to\mathbb B$. This is the statement that there is a template $(\mathbb A,\mathbb B)$ with $|A|=r$ and $|R^{\mathbb A}|\le h$ for every relation symbol $R$, with both of the following properties:

- The restrictions of $\mathscr M$ and $\mathrm{Pol}(\mathbb A,\mathbb B)$ to arities at most $h$ are isomorphic, with the minor maps between those arities.
- For every minion $\mathscr N$, a homomorphism $\mathscr N\to\mathrm{Pol}(\mathbb A,\mathbb B)$ exists exactly when there is a homomorphism from $\mathscr N$ to $\mathscr M$ up to arity $h$. The latter map is defined on all elements of arity at most $h$ and commutes with minors between those arities.

It also states that, if $\mathscr M$ is locally finite (each arity has finitely many elements), $\mathbb B$ can be taken finite. The bound on $|R^{\mathbb A}|$ counts tuples, not coordinates of a tuple. It is the rank bound $r$, rather than the truncation arity $h$, that bounds the left domain in the reductions. This is a result of Larrauri (arXiv:2504.04639) (not read; unverified).

## Expansion

A good expansion adds pages for the steps of the source's proof (Propositions 7.4–7.5), each citing its locator.

## Depends on

- [Minions and minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)
- [The polymorphism minion of a template](../polymorphism-minion-of-a-promise-template.md)

## Proof depends on

None.

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §7, Theorem 7.1 and Corollary 7.6, stated there for every minion of rank at most $r$; this page adds the hypothesis that $\mathscr M$ is nonempty. Templates and their polymorphism minions are defined in §2 of the article, without the requirement that the two structures be finite.
