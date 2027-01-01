# Unary TPTL

Over a finite set $P$ of propositions, *unary TPTL* retains the propositional atoms, register tests, Boolean connectives and register binders of TPTL. Its only temporal operators are next $\mathsf X$ and eventually $\mathsf F$. For a unary formula $\alpha$, the corresponding abbreviations in the syntax with strict until are

$$
\mathsf X\alpha=\bot\,\mathsf U\,\alpha,
\qquad
\mathsf F\alpha=\top\,\mathsf U\,\alpha,
$$

where $\bot$ and $\top$ stand for a Boolean contradiction and its negation, respectively (for instance, $q\wedge\neg q$ and $\neg(q\wedge\neg q)$ for the register test $q=(x\in[0,0])$). At a position $i$ in an $\omega$-data word, $\mathsf X\alpha$ requires $\alpha$ at $i+1$ and $\mathsf F\alpha$ requires $\alpha$ at some $j>i$, in each case with the same register valuation.

## Depends on

- [TPTL formulas with registers](tptl-formulas.md)
- [TPTL satisfaction on ω-data words](tptl-satisfaction.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
