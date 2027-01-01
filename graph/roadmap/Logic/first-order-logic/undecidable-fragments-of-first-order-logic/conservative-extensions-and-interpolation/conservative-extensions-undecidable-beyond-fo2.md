# Conservative extensions are undecidable in fragments containing two-variable logic

For every fragment of first-order logic that contains two-variable logic $\mathrm{FO}^2$, no algorithm decides whether one sentence conservatively extends another, and the same holds for $\Sigma$-inseparability, $\Sigma$-entailment and strong $\Sigma$-entailment.

**Theorem (Jung, Lutz, Martel, Schneider and Wolter; stated in ICALP 2017, Theorem 8, §3, p. 6).** Let $F$ be a fragment of first-order logic that contains every sentence of [two-variable logic](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$. Then none of the following four problems for $F$ is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): whether $\varphi_1 \wedge \varphi_2$ is a conservative extension of $\varphi_1$, given $F$-sentences $\varphi_1, \varphi_2$; whether $\varphi_1$ and $\varphi_2$ are $\Sigma$-inseparable, whether $\varphi_1$ $\Sigma$-entails $\varphi_2$, and whether $\varphi_1$ strongly $\Sigma$-entails $\varphi_2$, given $F$-sentences $\varphi_1, \varphi_2$ and a signature $\Sigma$. The notions are those of [conservative extensions and $\Sigma$-entailment](conservative-extensions-and-sigma-entailment.md) for the fragment $F$. The predicate symbols of each arity are taken from a fixed list indexed by the natural numbers. Sentences are coded by a standard Gödel numbering, primitive recursive in both directions, and signatures, finite sets of predicate symbols, as well as pairs and triples of inputs, by the standard primitive recursive list and pairing encodings. A problem is decidable when the set of codes of its yes-instances is. These codings are this page's own.

## Remarks

The source's claims beyond the statement above.

- The source notes that the proof of the theorem also shows that conservative extensions in the sense of $\mathrm{FO}^2$ are undecidable for ALC-TBoxes, and that its later results make the same question decidable when the witnesses come from the two-variable guarded fragment (§3, p. 6; Appendix, p. 17). The source states both in §3 without proof; for the first, its appendix (p. 17) only sketches how the reduction's sentences become ALC-TBoxes.

## Depends on

- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bordered domino systems reduce to conservative extensions in two-variable logic](bordered-dominoes-reduce-to-fo2-conservative-extensions.md)
- [The bordered finite-rectangle domino problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

A good expansion adds a refereed proof that settles the theorem.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: §3, Theorem 8 and the remark after it, p. 6; Appendix, its proof by a reduction from the tiling problem of Definition 18, pp. 15–17. The source uses the undecidability of this tiling problem without proving it (p. 15). The source supplies the base construction, in the appendix of its arXiv long version; the modification is derived here.
