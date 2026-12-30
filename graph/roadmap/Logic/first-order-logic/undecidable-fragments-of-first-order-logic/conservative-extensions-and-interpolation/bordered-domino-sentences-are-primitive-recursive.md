# The sentences of a bordered domino system are computed primitive recursively

Let $U_0, U_1, \ldots$ be pairwise distinct unary predicates and $B_0, B_1, \ldots$ pairwise distinct binary ones. For a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) $\mathcal D = (S, H, V, R, L, U, B)$ whose tiles are natural numbers, write its [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$ and the signature $\Sigma_{\mathcal D}$ of $\varphi_1^{\mathcal D}$ with these predicates: $G, O, E_{\rightarrow}, E_{\leftarrow}, E_{\uparrow}, E_{\downarrow}, P, Q$ are $U_0, \ldots, U_7$ in this order, the predicate of a tile $s$ is $U_{8+s}$, and $R_h, R_v, S_h, S_v$ are $B_0, \ldots, B_3$.

**Codes.** Pairs and lists of natural numbers are coded by natural numbers in a standard primitive recursive way. A finite set of natural numbers, or of codes of pairs, is coded by the list of its elements in increasing order. The system $\mathcal D$ is coded by the codes of its seven sets, in the order above, and $\Sigma_{\mathcal D}$ by the pair of the set of the $n$ with $U_n \in \Sigma_{\mathcal D}$ and the set of the $n$ with $B_n \in \Sigma_{\mathcal D}$. The formulas needed here are built from the atomic formulas $U_n x$, $U_n y$, $B_n xy$ and $B_n yx$ and the constants $\top$ and $\bot$ by $\neg, \wedge, \vee, \to$ and the quantifiers $\exists x, \exists y, \forall x, \forall y$. Their codes $\ulcorner \varphi \urcorner$ are natural numbers such that the codes of the four atomic formulas are primitive recursive functions of $n$ and the code of a compound formula is, for each connective and each quantifier, a primitive recursive function of the codes of its parts.

**Conjunctions and disjunctions.** Over a list $a_1, \ldots, a_k$, the conjunction of the formulas $\chi_{a_i}$ is $\chi_{a_1} \wedge (\chi_{a_2} \wedge (\cdots (\chi_{a_k} \wedge \top) \cdots))$, and the disjunction is formed in the same way with $\vee$ and $\bot$; they are $\top$ and $\bot$ when $k = 0$. The conjunctions and disjunctions over sets of tiles or of pairs in $\varphi_1^{\mathcal D}$ run over the lists that code these sets, without the entries that the index excludes: the tile $s$ in a conjunction over $S \setminus \{s\}$, and the pairs whose first tile is not $s$ in a disjunction over the pairs $(s, s')$ of $H$ or of $V$ with $s$ fixed. The conjuncts of $\varphi_1^{\mathcal D}$ are taken in the order in which its definition lists them.

**Lemma.** There are primitive recursive functions $f, g : \mathbb N \to \mathbb N$ such that, for every bordered domino system $\mathcal D$ whose tiles are natural numbers, with code $d$, $f(d) = \ulcorner \varphi_1^{\mathcal D} \urcorner$ and $g(d)$ is the code of $\Sigma_{\mathcal D}$. The sentence $\varphi_2^{\mathcal D}$ is the same for all these $\mathcal D$.

So the codes of the pairs $(\varphi_1^{\mathcal D}, \varphi_2^{\mathcal D})$ and of the triples $(\varphi_1^{\mathcal D}, \varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D}, \Sigma_{\mathcal D})$ are primitive recursive functions of $d$ too.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)

## Proof depends on

- [Pairing natural numbers is primitive recursive](../../../proof-theory/heyting-arithmetic/primitive-recursive-pairing.md)
- A function defined by a right fold over a list, by applying a function to every element of a list, by appending two lists, or by a case distinction on a primitive recursive condition is primitive recursive when its ingredients are (`Primrec.list_foldr`, `Primrec.list_map`, `Primrec.list_append` and `Primrec.ite` in Mathlib).

## Expansion

The codings are this page's own. A Lean version needs the two-variable formulas as an encodable type; the sentences themselves are to be compared with the paper cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). In the numbering of the long version arXiv:1705.10115v1: Appendix, Definition 18, p. 15, and the sentences $\varphi_1$ and $\varphi_2$, pp. 15–16, for the tiling systems and the base form of the sentences.
- The codings, the lemma and its proof are derived here.
