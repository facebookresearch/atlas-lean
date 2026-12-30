# Freeze LTL as a fragment of TPTL

A TPTL formula over a finite set $P$ of propositions belongs to *freeze LTL* if and only if every register test in it has the form $x\in[0,0]$. Such a test says that the current datum equals the datum stored in $x$. The restriction is on the tests, not on the number of distinct registers in the formula.

Here satisfaction uses infinite data words and registers initially set to the first datum. Compare the [freeze quantifier on data words](../temporal-logics-on-data-words/freeze-ltl-with-past-or-two-registers.md) and the [attribute-based syntax](../temporal-logics-on-data-words/formula.md) with its [finite-word semantics](../temporal-logics-on-data-words/satisfies-at.md).

## Depends on

- [TPTL formulas with registers](tptl-formulas.md)
- [TPTL satisfaction on ω-data words](tptl-satisfaction.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
