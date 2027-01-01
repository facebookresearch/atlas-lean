# Atomic Kripke models

Let a group $G$ act on a set $A$ of atoms, on a set $X$ (the ambient carrier) and on a set $P$ of basic propositions; for example $G$ is the group of all permutations of a countably infinite set (*equality atoms*) or of all order automorphisms of $(\mathbb Q, <)$ (*ordered atoms*). A finite set $S \subseteq A$ *supports* an element if every $g \in G$ fixing $S$ pointwise fixes it; it supports a relation if every such $g$, applied to both arguments, preserves the relation. An *atomic Kripke model* consists of a [Kripke model](../../modal-logic/kripke-semantics/kripke-model.md) on $X$, with a nonempty carrier, a transition relation $\to$ and a valuation $\models \subseteq X \times P$, together with a set $K \subseteq X$ of *states*, such that:

- every transition goes from a state to a state, and every point $x \in X$ that satisfies some basic proposition is a state, that is, $x \models p$ implies $x \in K$;
- every state and every basic proposition has a finite support;
- one finite set of atoms supports the set $K$, the transition relation and the valuation.

The set of states may be empty and need not be invariant under all of $G$.

## Related topics

- [Atomic Kripke models on sets with atoms](atomic-kripke-models-on-sets-with-atoms.md)
- [Sets with atoms](sets-with-atoms.md)
- [Orbit-finite atomic Kripke model](orbit-finite-atomic-kripke-model.md)
- [Deterministic atomic Kripke model](deterministic-atomic-kripke-model.md)
- [Classical Kripke models as atomic Kripke models](classical-kripke-models-as-atomic-kripke-models.md)

## Sources

- B. Klin and M. Łełyk, "Scalar and Vectorial mu-calculus with Atoms", *Logical Methods in Computer Science* 15(4), 2019, paper 5, <https://doi.org/10.23638/LMCS-15(4:5)2019>; numbers from arXiv:1803.06752v3, <https://arxiv.org/abs/1803.06752v3>: Section 2 (deterministic Kripke models, in the paragraph on LTL after Definition 2.5), Section 3 (sets with atoms, equality and ordered atoms, Example 3.3) and Section 4 (Definition 4.4).
