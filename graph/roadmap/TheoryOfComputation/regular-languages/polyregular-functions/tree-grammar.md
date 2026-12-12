# Tree grammar

A tree grammar generates a set of trees whose height is bounded by the size of the alphabet, which is what makes the Simon structures of its trees amenable to quantifier elimination.

A *tree grammar* consists of a finite set of labels $\Sigma$ with a distinguished *root label* and a finite set of rules, each of one of four kinds, where $a, b, c \in \Sigma$:

- a *nullary rule* $a \to$;
- a *unary rule* $a \to b$;
- a *binary rule* $a \to b\,c$;
- a *star rule* $a \to b^*$.

The rules are *acyclic*: there is a pre-order on the labels such that, for every rule, the label before the arrow is strictly bigger than every label after the arrow. The grammar generates a set of ordered trees with nodes labeled by $\Sigma$ in the natural way: a tree generated from the label $a$ has a root labeled $a$ whose children, from left to right, are the roots of trees generated from the labels on the right-hand side of a rule for $a$: none for a nullary rule, one tree generated from $b$ for a unary rule, a tree generated from $b$ followed by a tree generated from $c$ for a binary rule, and a sequence of trees generated from $b$ for a star rule. The *trees of the grammar* are those generated from the root label.

Acyclicity ensures that the height of the trees of the grammar is bounded by the size of the alphabet. The set of trees of a tree grammar is regarded as a class of structures through the [Simon structure](simon-structure-of-a-tree.md).

## Depends on

- [Simon structure of a tree](simon-structure-of-a-tree.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.2, the paragraph "Tree grammars" (the four kinds of rules, acyclicity, the semantics "defined in the natural way" and explained by a picture, the bound on the height, and the use of the Simon representation for the generated trees).
