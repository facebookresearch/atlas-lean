# Every first-order definable language of finite words is star-free

Let $\Sigma$ be a finite alphabet. Every [first-order definable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md) language $L\subseteq\Sigma^*$, defined by a first-order sentence over the order of positions and the letter predicates, a word being the finite linear order of its positions with a unary predicate for each letter, and the empty word the structure with no positions, is [star-free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md).

## Depends on

- [Is FODefinable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md)
- [Is Star Free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)

## Proof depends on

None.

## Expansion

Diekert and Gastin prove this directly, in two steps that a sound expansion puts on pages of their own.

- The splitting lemma: for disjoint subalphabets $A,B\subseteq\Sigma$ and a star-free language $L$, the language $L\cap B^*AB^*$ equals a finite union $\bigcup_i K_i\,a_i\,L_i$ with $a_i\in A$ and $K_i$, $L_i$ star-free languages over $B$ (Lemma 3.2, pp. 267–268, stated there for finite and infinite words).
- A formula whose free variables lie in a finite set $V$ defines a set of words over the larger alphabet $\Sigma\times\{0,1\}^V$; such words encode a word together with an assignment of its positions to the variables. Each such language is star-free (Proposition 4.2, pp. 269–270).

Straubing and Weil take another route (proof of Theorem 1.8, the implication from (2) to (4), pp. 39–40).

## Sources

- V. Diekert and P. Gastin, *First-order definable languages*, in J. Flum, E. Grädel and T. Wilke (eds.), *Logic and Automata: History and Perspectives*, Texts in Logic and Games 2, Amsterdam University Press (2007), 261–306, author's copy <http://www.lsv.fr/Publis/PAPERS/PDF/DG-WT08.pdf>: Section 3.1, Lemma 3.2, and Section 4, Proposition 4.2 and Corollary 4.3, pp. 267–270.
- H. Straubing and P. Weil, *An introduction to finite automata and their connection to logic*, arXiv:1011.6491v1 (2010), <https://arxiv.org/abs/1011.6491v1>: proof of Theorem 1.8, the implications from (2) to (4) and from (3) to (1), pp. 37–40.
