# Separability of automatic relations by k products of regular languages is undecidable

For every $k \ge 2$, no algorithm decides whether two binary automatic relations can be separated by a union of $k$ products of regular
languages, nor whether an automatic graph has a proper coloring with $k$ colors that are regular languages.

**Automatic and recognizable relations.** Let $\mathbb{A}$ be a finite alphabet and $\bot \notin \mathbb{A}$. For words $w_1, w_2 \in \mathbb{A}^*$, the *convolution* $w_1 \otimes w_2$ is the word over $(\mathbb{A} \cup \{\bot\})^2$ obtained by padding the
shorter word with $\bot$ and reading both letter by letter. A relation $R \subseteq \mathbb{A}^* \times \mathbb{A}^*$ is *automatic* if $\{u \otimes v : (u, v) \in R\}$ is a regular language, and *recognizable* if
$R = \bigcup_{i=1}^n A_i \times B_i$ for regular languages $A_i, B_i \subseteq \mathbb{A}^*$; for fixed $k$, $k\text{-PROD}$ is the class of recognizable relations that are unions of at most $k$ such products. As inputs, automatic relations and the vertex sets of automatic graphs are given by finite automata for the corresponding regular languages. A relation $S$
*separates* $R$ from $R'$ if $R \subseteq S$ and $R' \cap S = \emptyset$.

**Automatic graphs.** An *automatic graph* has as vertices a regular set of words and as edges a binary automatic relation. A *$k$-regular coloring* is a proper coloring of its vertices with $k$ colors in
which every color class is a regular language.

**Theorem.** For every $k \ge 2$:

1. it is undecidable, given an automatic graph, whether it has a $k$-regular coloring; more precisely, the problem is recursively enumerable-complete, also for connected automatic graphs;
2. it is undecidable, given binary automatic relations $R$ and $R'$, whether some relation in $k\text{-PROD}$ separates $R$ from $R'$.

For $k = 1$ the separability question is decidable: a relation in $1\text{-PROD}$ separates $R$ from $R'$ exactly when the product of the two projections of $R$ does. Whether two automatic relations can be separated by some recognizable relation, with no bound on the number of products, was open when the source appeared (2023); the source shows
it is polynomial-time equivalent to deciding whether an automatic graph has a finite coloring by regular languages. In contrast, the source shows that definability, whether a single automatic relation
equals a relation of a bounded class, is decidable for its hierarchy of bounded recognizable relations.

## Depends on

- [Regular relations](regular-relations.md)
- [Automatic structure](../../../../undecidable-problems/automata-over-data-and-structures/isomorphism-of-automatic-structures/automatic-structure.md)
- [Automatic graphs and regular colorings](regular-colorings.md)
- [Separators with a bounded number of products](product-separators.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [m-complete for the recursively enumerable sets](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Halting of deterministic reversible Turing machines is undecidable](reversible-machine-halting.md)
- [Regularity of the reachable configurations is undecidable](reachable-regularity.md)
- [Automatic presentations of configuration graphs](automatic-configuration-graphs.md)
- [Finding the vertices without predecessors in an automatic graph](vertices-without-predecessors.md)
- [From reachable regularity to regular coloring of connected graphs](reachable-regularity-to-coloring.md)
- [Existential projection preserves recursive enumerability](../../../../computability/decidable-and-recognizable-predicates/exists.md)
- [Symmetric two-product separators from the identity](symmetric-two-product-separators.md)
- [Two-product separation from the identity and regular two-coloring](two-products-and-regular-colorings.md)
- [Separability by two products of regular languages is undecidable](two-product-separability.md)
- [Raising the product bound in a separation problem](padding-product-separators.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

**Coloring.** In the numbering of arXiv:2305.08727v2, Proposition 4.1 concerns reversible
halting. Lemma 4.2 reduces it to regularity of the reachable configurations. The lower bound
in Theorem 4.4 uses Fact 4.3 to connect the paths of the configuration graph after making
two copies of each vertex. One color on the first copy then picks out the reachable words.
A clique reserves the extra colors when $k>2$.

For the completeness claim, track the reduction from an r.e.-complete problem through the
reversible simulation, including the guarantee of connected output. For the upper bound,
break out the test in Theorem 4.4: enumerate complete deterministic finite automata whose
states carry colors and check by automaton equivalence whether every edge has differently
colored endpoints.

**Separation.** Lemma 5.3 and Corollary 5.4 relate regular two-colorings to separation
from the identity for symmetric relations. Lemma 5.5 uses the symmetric closure of the edge
relation to obtain the case $k=2$. For larger $k$, the reduction in Theorem 5.6 introduces
$k-2$ new pairs that must be covered by distinct products.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, in *48th International Symposium on Mathematical Foundations of Computer Science (MFCS 2023)*, LIPIcs 272, paper 17, 2023, doi:10.4230/LIPIcs.MFCS.2023.17. All locators refer to the full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2): §2 (definitions), §3, Theorem 3.1 (equivalence), §4.1, Proposition 4.1 and Lemma 4.2, §4.2, Fact 4.3 and Theorem 4.4 (colorability), §5, Proposition 5.2 ($k=1$), Lemma 5.3, Corollary 5.4, Lemma 5.5 and Theorem 5.6 (bounded separation), and §6, Corollaries 6.2 and 6.4 (definability).
