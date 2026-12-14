# Adding constants, and removing constants of low order, preserves unifiability

Enlarging the signature of constants does not change which $n$-th-order unification instances are solvable, and constants whose types have order below $n$ can be removed by a computable transformation of the instance.

Let $C \subseteq D$ be two sets of constants with type signatures that agree on $C$.

**Lemma (Spies and Forster).** For every $n \ge 1$:

1. an instance of [$n$-th-order unification](higher-order-unification-and-its-order.md) whose constants are drawn from $C$ is solvable over $C$ if and only if it is solvable over $D$;
2. if every constant of $D$ not in $C$ has a type of order less than $n$, then $n$-th-order unification over $D$ reduces to $n$-th-order unification over $C$ by a computable transformation of instances.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Proof sketch

For the first item, a solution that uses constants outside $C$ is turned into one over $C$ by replacing each such constant with an inhabitant of its type built from a fresh variable. For the second, each constant $d_1, \ldots, d_m$ of the instance outside $C$ is replaced by a fresh variable $x_i$, every term is abstracted over $x_1, \ldots, x_m$, and every free variable $x$ is replaced by $x\, x_1 \cdots x_m$; the order bound keeps the transformed instance of order $n$.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, doi:[10.1145/3372885.3373832](https://doi.org/10.1145/3372885.3373832), read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 6 (Lemmas 6.1 to 6.3 on introducing constants; Lemmas 6.4 and 6.5 on eliminating constants of order below $n$; Corollary 6.6).
