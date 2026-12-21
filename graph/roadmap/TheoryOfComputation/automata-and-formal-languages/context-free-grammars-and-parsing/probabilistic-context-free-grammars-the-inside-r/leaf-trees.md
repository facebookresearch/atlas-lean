# Leaf trees contributing to the inside value

For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a nonterminal $A$ and a
word $w$, the set of leaf trees is the singleton containing the leaf for $A \to a$ when $w$ is the
one-letter word $a$ and $A \to a$ is a rule of the grammar, and is empty in every other case
(including the empty word and words of length at least two).
