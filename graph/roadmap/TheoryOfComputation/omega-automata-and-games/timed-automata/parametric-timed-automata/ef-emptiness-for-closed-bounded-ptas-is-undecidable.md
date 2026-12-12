# EF-emptiness of closed bounded parametric timed automata is undecidable

Requiring every guard and invariant to be non-strict does not recover decidability.

**Theorem.** The EF-emptiness problem is undecidable for bounded PTAs whose guards and invariants use only non-strict inequalities, with the single parameter ranging over $[0, 1]$. Automata, valuations and EF-emptiness are as in [parametric timed automata](parametric-timed-automata.md).

This is the source's "closed bounded PTA" in the sense of its Section 3, a parametric timed automaton using only non-strict inequalities, which differs from the folder page's Definition 2.7, where a bounded automaton is one whose parameters range over closed intervals. The source's proof ends by observing that all its gadgets use non-strict inequalities.

## Expansion

The source's proof is a new construction, not a corollary of the bounded case: the initial guard is dropped, the strict test on one clock becomes a non-strict test on another under an equality, and a final gadget excludes the degenerate parameter value $0$ without any strict inequality, which the source calls the cornerstone of the proof. Those gadgets are in the source's figures, so this breakdown does not state them; a page for the rewritten gadgets, and a page for the argument excluding the degenerate value, are what this result needs to rest on fully.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [EF-emptiness of bounded parametric timed automata is undecidable](ef-emptiness-for-bounded-ptas-is-undecidable.md)

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); read in arXiv:2004.09171v4 ([arXiv](https://arxiv.org/abs/2004.09171v4)), which carries the journal's own header and pagination 31:1–31:41, so its numbering is the published one: Theorem 4.3 with its proof, which modifies the encoding of Theorem 4.1.
