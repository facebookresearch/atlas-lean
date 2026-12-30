# The Lambek calculus with an exponential under Lambek's restriction is undecidable

**Theorem (Kanovich, Kuznetsov and Scedrov).** No multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether a given sequent is derivable in the [calculus $\mathbf{EL}^-$](el-minus.md), the product-free Lambek calculus with the exponential $!$ under Lambek's restriction. The same holds for its right-division fragment $\mathbf{EL}^-_{/}$, whose sequents have types built from primitive types by $/$ and $!$ alone.

## Depends on

- [The calculus EL⁻: an exponential under Lambek's restriction](el-minus.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding special non-logical axioms by the exponential under Lambek's restriction](encoding-axioms-by-the-exponential.md)
- [A fixed finite set of special non-logical axioms with undecidable derivability](undecidable-fixed-axiom-set.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. The same construction with left division in place of right division shows that the left-division fragments of $\mathbf{EL}^-$ and of the [marked calculus](marked-calculus-el-mk.md) are undecidable as well (§9, p. 20).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §9, p. 17 (Theorem 11), proved there by encoding the axioms of Theorem 10 with Lemma 9.1 (pp. 17–20).
