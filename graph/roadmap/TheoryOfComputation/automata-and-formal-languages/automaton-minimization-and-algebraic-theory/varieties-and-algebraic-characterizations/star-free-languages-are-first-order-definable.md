# Star-free languages are first-order definable

Let $\Sigma$ be a finite alphabet. If a language $L\subseteq\Sigma^*$ is [star-free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) then it is [first-order definable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md): some first-order sentence over the order of positions and the letter predicates is satisfied by exactly the words of $L$, a word being the finite linear order of its positions with a unary predicate for each letter, and the empty word the structure with no positions.

## Depends on

- [Is Star Free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Is FODefinable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md)

## Proof depends on

None.

## Sources

- H. Straubing and P. Weil, *An introduction to finite automata and their connection to logic*, arXiv:1011.6491v1 (2010), <https://arxiv.org/abs/1011.6491v1>: proof of Theorem 1.8, the implication from (1) to (2), p. 39, with the semantics of first-order formulas on words, empty word included, in Section 1.3.1, pp. 13–15.
- V. Diekert and P. Gastin, *First-order definable languages*, in J. Flum, E. Grädel and T. Wilke (eds.), *Logic and Automata: History and Perspectives*, Texts in Logic and Games 2, Amsterdam University Press (2007), 261–306, author's copy <http://www.lsv.fr/Publis/PAPERS/PDF/DG-WT08.pdf>: Remark 4.1, p. 268.
