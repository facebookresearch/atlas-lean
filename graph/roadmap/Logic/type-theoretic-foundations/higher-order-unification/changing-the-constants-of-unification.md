# Adding and removing constants in n-th-order unification

Let $C \subseteq D$ be sets of typed constants and $n \ge 1$.

1. An instance of [$n$-th-order unification](higher-order-unification-and-its-order.md) whose constants all lie in $C$ is solvable with substitutions over $C$ if and only if it is solvable with substitutions over $D$.
2. If every constant of $D \setminus C$ has a type of order less than $n$, there is a computable function sending each instance of $n$-th-order unification over $D$ to an instance over $C$ that is solvable exactly when the first is.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 6, Lemma 6.3 (introduction of constants) and Section 6.2, Lemma 6.5 (elimination of constants of smaller order).
