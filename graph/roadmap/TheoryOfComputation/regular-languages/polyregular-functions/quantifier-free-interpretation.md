# Quantifier-free and linear MSO interpretations

An interpretation in the sense of the [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) is called quantifier-free when none of its formulas quantifies, and linear when its dimension is at most one; both notions are used with structures that also have partial functions, such as the [Simon structure of a tree](simon-structure-of-a-tree.md).

An *MSO interpretation* $f \colon \mathcal{C} \to \mathcal{D}$ between classes of structures consists of finitely many *components*, each with a dimension in $\{0, 1, \dots\}$, a universe formula whose number of free variables is the dimension of the component, and, for each output relation name $R$ of arity $\ell$ and components $q_1, \dots, q_\ell$, a formula, whose free variables are the concatenation of tuples of variables, one for each $q_i$ with as many variables as its dimension, that says when $R$ holds of the corresponding elements of the output universe. All formulas are monadic second-order formulas over the vocabulary of the input class $\mathcal{C}$, their free variables range over elements, and the output universe is the disjoint union over the components of the tuples satisfying the universe formulas. An interpretation is

- *linear* if its dimension, the maximal dimension of its components, is at most one;
- *quantifier-free* if all its formulas are quantifier-free;
- a *first-order interpretation* if all its formulas are first-order.

Partial functions are handled as follows. When the input vocabulary has function symbols, the formulas may use them, with the convention that an atomic formula holds only if all the partial functions in it are defined. When the output vocabulary has function symbols, each function with $\ell$ arguments is represented by the relation of arity $\ell + 1$ that is its graph. The interpretations considered are never both quantifier-free and equipped with output functions.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)
- [Simon structure of a tree](simon-structure-of-a-tree.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.1, Definition 2.2 (MSO interpretations with components); Section 2.2, the opening paragraph (a quantifier-free interpretation is an MSO interpretation all of whose formulas are quantifier-free), Theorem 2.5 (linear means dimension at most one) and the text after it (partial functions in the input and output structures, footnote 3).
- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 2.1, Definition 1 (first-order and MSO interpretations of dimension $k$).
