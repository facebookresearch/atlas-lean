# Weakly definable tree languages

A set $L$ of infinite binary trees is definable in weak monadic second-order logic over the binary tree, where set quantifiers range only
over finite sets of nodes, if and only if both $L$ and its complement are [languages of Büchi tree automata](infinite-tree-automata-model/buchi-tree-automata/language.md)
(Rabin). These form a proper subclass of the [recognizable tree languages](infinite-tree-automata-model/is-recognizable.md).

## Depends on

- [Tree](infinite-tree-automata-model/tree.md)
- [Monadic second-order logic of two successors](monadic-second-order-logic-of-two-successors.md)
- [Buchi Tree Automaton](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Language](infinite-tree-automata-model/buchi-tree-automata/language.md)
- [Is Recognizable](infinite-tree-automata-model/is-recognizable.md)

## Proof depends on

- [Büchi tree automata are weaker than Muller tree automata](buchi-tree-automata-are-weaker-than-muller-tree-automata.md)

## Expansion

- Weak satisfaction on labelled binary trees: the free predicates read the node labels and may be infinite, while set quantifiers range only over finite sets of nodes.
- Both directions of the characterization credited to M. O. Rabin, "Weakly definable relations and special automata", in *Mathematical Logic and Foundations of Set Theory*, North-Holland, 1970 (not read; unverified):
  - Büchi recognition of every weakly definable tree language and of its complement.
  - Weak definability of $L$ whenever Büchi tree automata recognize $L$ and its complement.

## Related topics

- [Weak monadic second-order logic of $k$ successors](../logic-and-tree-automata/weak-monadic-second-order-logic-of-k-successors.md)
- [Satisfaction in WSkS](../logic-and-tree-automata/wsks-syntax-and-semantics/realize.md)
- [Mem of Labels](mem-of-labels.md)
- [Mem tree Language](mem-tree-language.md)
- [Monadic second-order formulas over the binary tree and tree automata](mso-formulas-over-the-binary-tree-and-tree-automata.md)
- [Rabin Tree Automaton](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md)
- [Complementation of parity tree automata](complementation-of-parity-tree-automata.md)
- [Rabin's tree theorem](rabin-s-tree-theorem.md)

## Sources

- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): Section 6.3, the paragraph after the proof of Theorem 6.19, crediting the result to Rabin (1970).
