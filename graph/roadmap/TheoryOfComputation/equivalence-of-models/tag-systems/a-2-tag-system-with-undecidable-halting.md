# Some tag system with deletion number 2 and appendants of length 1 to 3 has an undecidable halting problem

There is a [tag system](tag-systems-and-cyclic-tag-systems.md) $T$ over a finite alphabet $\mathcal{A}$ that deletes $2$ letters at each step and whose appendants $\omega_a$ satisfy $1 \leq |\omega_a| \leq 3$ for every letter $a \in \mathcal{A}$, such that the set of words $\alpha \in \mathcal{A}^*$ on which $T$ [halts](halting-of-a-tag-system.md) is not decidable.

The page assumes that words over $\mathcal{A}$ are coded by natural numbers through a coding computable in both directions: the code of a word is computable from the word, and from a number one can compute whether it codes a word and, if it does, the word. A set of words is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The statement is Theorem 5 of the source (p. 70), which gives the constants $\beta = 2$, $\varepsilon = 3$ and $\varepsilon^- = 1$. The source defines a tag system by rules that, on a string with a given first symbol, remove the first $\beta$ symbols and append a string, with $\varepsilon$ and $\varepsilon^-$ the maximum and the minimum length of the appended strings (p. 65), defines halting and the halting problem (pp. 65–66), and restricts itself to tag systems with one rule for each symbol of the alphabet (p. 66). The source fixes no coding of words; the page adds the coding above.

Bokov, citing the source, attributes to Wang a tag system with $d = 2$ and $1 \leq |\omega_i| \leq 3$ whose halting problem is undecidable (p. 5), right after his Theorem 3.2, which credits Minsky with a tag system whose halting problem is undecidable (p. 5).

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Halting of a tag system](halting-of-a-tag-system.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- H. Wang, "Tag systems and lag systems", *Mathematische Annalen* 152(1):65–74, 1963, [doi:10.1007/BF01343730](https://doi.org/10.1007/BF01343730); read in the published pages, in the Göttingen State and University Library's [digitization of volume 152](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0152): the introduction and Section 1, pp. 65–66 (tag systems, the constants $\beta$, $\varepsilon$, $\varepsilon^-$, halting and the restriction $\varrho = \sigma$), and Section 4, Theorem 5 and its proof, pp. 70–73.
- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there *Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi*, whose page and theorem numbers are used here: Section 3.1, Theorem 3.2 and the remark on Wang's tag system, p. 5.
