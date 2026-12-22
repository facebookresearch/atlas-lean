# Deterministic higher-order recursion scheme

A deterministic higher-order recursion scheme is a tuple $G=(N,\Sigma,R,S)$. Here $\Sigma$ is a finite set of terminals, each with an arity $m\in\{0,1,2,\ldots\}$ and type $\iota\to\cdots\to\iota\to\iota$ with $m$ argument types, where $m=0$ gives type $\iota$. The set $N$ is a finite set of nonterminals, disjoint from $\Sigma$, each assigned a simple type over $\iota$. The start symbol $S\in N$ has type $\iota$.

For each $F\in N$ of type $\sigma_1\to\cdots\to\sigma_n\to\iota$, $R$ gives exactly one rule $F=\lambda x_1\cdots x_n.\,t_F$. Its parameters are distinct variables from a finite set disjoint from $N\cup\Sigma$, with $x_i$ of type $\sigma_i$ for $1\le i\le n$. The body $t_F$ is a finite term of type $\iota$ built from the terminals, nonterminals, and these parameters by typed application: applying a term of type $\sigma\to\tau$ to a term of type $\sigma$ gives a term of type $\tau$. For $n=0$ the rule has no parameters and is written $F=t_F$.

## Depends on

- [Simple types over the tree sort](simple-types-over-tree-sort.md)

## Proof depends on

None.

## Sources

- J. Jochems, "Reducing Higher-Order Recursion Scheme Equivalence to Coinductive Higher-Order Constrained Horn Clauses", Proceedings of the 8th Workshop on Horn Clauses for Verification and Synthesis (HCVS 2021), EPTCS 344 (2021), doi:10.4204/EPTCS.344.4, Sections 2.2–2.2.2, pp. 41–42 (scheme syntax, terminal types, and finite ranked alphabet).
