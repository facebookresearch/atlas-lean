# A derivation tree is no deeper than its yield is long

For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. The depth of a leaf is $1$,
and the depth of a node is one more than the larger depth of its subtrees. For every derivation
tree, its depth is at most the length of its yield.
