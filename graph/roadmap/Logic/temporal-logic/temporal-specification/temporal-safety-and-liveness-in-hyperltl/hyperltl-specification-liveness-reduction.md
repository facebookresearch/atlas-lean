# Effective reduction of HyperLTL specifications to liveness

There is a single computable transformation on HyperLTL specifications with the following guarantees. Consider any input $(\psi,Q.\,\phi)$ over a finite set $A$ of atomic propositions, where $Q$ consists of $n\ge 0$ universal trace quantifiers followed by $m\ge 0$ existential trace quantifiers on distinct variables, with $n$ and $m$ integers. Suppose $\psi$ is satisfiable as an LTL formula over $A$ and $\phi$ is satisfiable as an LTL formula over the disjoint copies of $A$ indexed by the variables of $Q$. This latter test treats the indexed propositions as independent LTL atoms. The transformation returns a specification $(\psi',Q.\,\phi')$ over a finite extension of $A$ that is equisatisfiable with the input, and both $\psi'$ and the indexed LTL body $\phi'$ describe liveness properties. If the input trace requirement is the constant $\top$, the output trace requirement is also $\top$, so $Q.\,\phi$ and $Q.\,\phi'$ are equisatisfiable as standalone HyperLTL formulas. A liveness property admits an infinite satisfying extension of every finite word over its alphabet. Satisfiability of a specification requires a nonempty trace set that satisfies the HyperLTL formula and whose every trace satisfies the LTL requirement.

## Depends on

- [HyperLTL](../hyperltl.md)
- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)
- [Temporal liveness HyperLTL formulas](temporal-liveness-hyperltl-formulas.md)

## Proof depends on

- [A last-marker eventuality is an LTL liveness property](last-marker-eventuality-is-live.md)
- [Last-marker synchronization of HyperLTL witnesses](last-marker-witness-synchronization.md)

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding Hyperproperties Combined with Functional Specifications", LICS 2022 (ACM, 2022), doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 4.2, Theorem 4.3 and its application to Theorem 4.2.
