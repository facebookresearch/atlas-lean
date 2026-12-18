# Equivalence of an AAPA and an H_μ formula over a Kripke structure

Let $\mathcal K$ be a finite Kripke structure with state set $S$, one initial state, a transition relation with no dead ends, and a labeling by subsets of a finite set of atomic propositions. Let $\psi$ be a quantifier-free $H_\mu$ formula over distinct path variables $\pi_1,\ldots,\pi_n$, where $n\ge 1$, with distinct free predicate names $X_1,\ldots,X_m$, where $m\ge 0$. Let $A$ be an $n$-tape AAPA over $S$ with exactly those holes. A path assignment $\Pi$ sends each path variable to an infinite state path from the initial state of $\mathcal K$. For $v\in\mathbb N^n$, let $w_\Pi[v]\in(S^n)^\omega$ be obtained by taking the suffix of path $\Pi(\pi_i)$ starting at position $v_i$ for each $1\le i\le n$ and grouping their states position by position, with positions numbered from zero.

A predicate valuation $V$ assigns a set $V(X_j)(\Pi)\subseteq\mathbb N^n$ to each free predicate and path assignment. It is well formed if, for every $1\le j\le m$, every pair of path assignments $\Pi,\Pi'$ and all offsets $v,v'\in\mathbb N^n$, equality $w_\Pi[v]=w_{\Pi'}[v']$ implies that $v\in V(X_j)(\Pi)$ exactly when $v'\in V(X_j)(\Pi')$. For each such $V$ and $\Pi$, put $B_j=\{w_\Pi[u]:u\in V(X_j)(\Pi)\}$. The automaton $A$ is $\mathcal K$-equivalent to $\psi$ if, for every $\Pi$, well-formed $V$, and $v\in\mathbb N^n$, the formula $\psi$ holds at offsets $v$ under $\Pi,V$ in the unrestricted $H_\mu$ path semantics exactly when $w_\Pi[v]\in L(A;B_1,\ldots,B_m)$.

## Depends on

- [Alternating asynchronous parity automata with holes](aapa-with-holes.md)
- [The fixpoint calculus H_μ for asynchronous hyperproperties](the-fixpoint-calculus-h-mu.md)

## Proof depends on

None.

## Sources

- J. O. Gutsfeld, M. Müller-Olm and C. Ohrem, "Automata and Fixpoints for Asynchronous Hyperproperties", Proceedings of the ACM on Programming Languages 5 (POPL), 2021, doi:10.1145/3434319, arXiv:2010.11605v1, Section 5, Definition 5.1 and the preceding definition of well-formed valuations.
