# First-order definable, star-free and aperiodic word languages coincide

Let $\Sigma$ be a finite alphabet and $L\subseteq\Sigma^*$ a language of finite words (the empty word included). View a word as a finite linear order of positions with a unary predicate for each letter, the empty word being the structure with no positions, and call $L$ [first-order definable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md) when it is the set of words satisfying a first-order sentence over the order and the letter predicates. Call $L$ [star-free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md) when it belongs to the smallest family of languages that contains the empty language and every one-letter language $\{a\}$ with $a\in\Sigma$ and is closed under finite union, complement in $\Sigma^*$ and concatenation (no Kleene star). Call $L$ aperiodic when it is [recognized](../syntactic-monoid/recognizes.md) by a morphism from $\Sigma^*$ to a finite [aperiodic monoid](aperiodic-finite-monoids.md), one in which every element $x$ satisfies $x^{n}=x^{n+1}$ for some $n$. Then the following are equivalent: $L$ is first-order definable; $L$ is star-free; $L$ is aperiodic. McNaughton and Papert proved the first equivalence, and Schützenberger proved that star-freeness and aperiodicity agree.

## Depends on

- [Is FODefinable](../../tree-weighted-and-data-automata/positive-first-order-definability/is-fodefinable.md)
- [Is Star Free](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-star-free.md)
- [Recognition of a language by a monoid morphism](../syntactic-monoid/recognizes.md)
- [Aperiodic finite monoids](aperiodic-finite-monoids.md)

## Proof depends on

- [McNaughton–Papert theorem: first-order definable word languages are the star-free languages](mcnaughton-papert-theorem.md)
- [Star-free languages have aperiodic syntactic monoids](eilenberg-varieties-pseudovarieties-and-sch-tzen/aperiodic-syntactic-monoid.md)
- [Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies star-free](../schutzenberger-converse.md)
- [Recognition by a finite aperiodic monoid is aperiodicity of the syntactic monoid](eilenberg-varieties-pseudovarieties-and-sch-tzen/recognition-by-finite-aperiodic-monoids.md)
- [Star-free languages are regular](eilenberg-varieties-pseudovarieties-and-sch-tzen/is-regular.md)
- [Regular languages are those with finite syntactic monoid](../transition-monoids-and-regularity/is-regular-iff-finite-syntactic-monoid.md)

## Sources

- V. Diekert and P. Gastin, *First-order definable languages*, in J. Flum, E. Grädel and T. Wilke (eds.), *Logic and Automata: History and Perspectives*, Texts in Logic and Games 2, Amsterdam University Press (2007), 261–306, author's copy <http://www.lsv.fr/Publis/PAPERS/PDF/DG-WT08.pdf>: Theorem 1.1, the equivalence of assertions 1, 2 and 3, p. 262, and the attributions in Section 1, p. 263.
- H. Straubing and P. Weil, *An introduction to finite automata and their connection to logic*, arXiv:1011.6491v1 (2010), <https://arxiv.org/abs/1011.6491v1>: Theorem 1.8, p. 36, with its proof, pp. 37–40.
