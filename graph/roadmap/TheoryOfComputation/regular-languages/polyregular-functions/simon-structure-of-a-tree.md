# Simon structure of a tree

The Simon structure of a tree is a structure with partial functions and relations on the nodes of the tree.

**Trees.** The trees considered here are finite, node-labeled and sibling-ordered: every node carries a label from a fixed finite alphabet $\Sigma$, and the children of each node are linearly ordered. The *height* of a tree is the maximal number of edges on a root-to-leaf path. The *yield* of a tree is the string of the labels of its leaves, read from left to right. The *sibling successor* is the binary relation that connects a node with the next node in the list of its siblings, and the *sibling order* is its reflexive transitive closure, a union of total orders, one for each set of siblings. The sibling successor is a partial function, but it is treated as a relation.

**Vocabularies with function symbols.** A vocabulary may contain function symbols, each with an arity in $\{0, 1, \dots\}$, besides relation names; a function symbol of arity $\ell$ is interpreted in a structure with universe $A$ as a partial function $A^\ell \to A$ (a constant is a function symbol of arity zero). An atomic formula holds if all the partial functions used in it have defined values and the corresponding relation is satisfied. For example, if a constant $c$ is undefined, then $R(c, c)$ and $c = c$ are false.

**Definition (Simon structure of a tree).** For a tree with nodes labeled by an alphabet $\Sigma$, its *Simon structure* has the tree nodes as its universe and is equipped with:

1. a constant for the root;
2. a unary function that maps each node to its parent, undefined for the root;
3. a unary relation selecting the nodes with label $a$, for each $a \in \Sigma$;
4. a unary relation selecting the leftmost siblings;
5. a unary relation selecting the rightmost siblings;
6. a binary relation for the sibling order;
7. a binary relation for the sibling successor.

**Remarks.** The source's claims beyond the statement above. Section 2.2, before Definition 2.4: "The structure is chosen so that all relevant information from the point of view of this theorem can be accessed in a quantifier-free way." Section 2.2, paragraph "Trees": "Although the sibling successor is a partial function, we view it as a relation, since otherwise quantifier-free formulas could iterate the sibling successor to look arbitrarily far in the tree." Section 2.2, after Definition 2.4: "For example, the quantifier-free formula $\text{sibling-successor}(\text{parent}(x), \text{parent}(y))$ says that the parents of nodes $x$ and $y$ are sibling successors. In particular, $x$ and $y$ have the same grandparent."

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.2, the paragraphs "Function symbols" (partial functions in vocabularies) and "Trees" (node-labeled sibling-ordered trees, sibling order), the paragraph beginning "We intend to use trees" (height), the sentence before Theorem 2.5 (yield), and Definition 2.4 (Simon representation of a tree).
