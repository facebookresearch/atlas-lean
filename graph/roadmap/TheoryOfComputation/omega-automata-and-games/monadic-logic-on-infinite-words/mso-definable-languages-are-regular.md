# MSO-definable languages are regular

Over a finite alphabet $\Sigma$, view a nonempty word $w = a_0 \cdots a_{n-1}$ as the structure with domain $\{0, \dots, n-1\}$, the successor relation, the order $<$ and a unary predicate $P_a$ for each letter $a$. A language of nonempty words is definable by a sentence of monadic second-order logic over these structures if and only if it is regular (the Büchi–Elgot–Trakhtenbrot theorem). From an automaton one writes an existential monadic sentence whose set variables guess the run; from a sentence one builds an automaton by induction, using closure of regular languages under Boolean operations and under projection of an extended alphabet for set quantifiers. The construction from sentences has nonelementary worst-case size.

## Depends on

- [Monadic second-order logic over words](../logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [Word model of a nonempty word](../logic-and-tree-automata/word-models-and-satisfaction/word-model.md)
- [Satisfaction of a sentence by a word](../logic-and-tree-automata/word-models-and-satisfaction/word-holds.md)
- [Language of a deterministic automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)

## Proof depends on

- [Union by a product automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-union.md)
- [Intersection by a product automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-intersection.md)
- [Complementation of a deterministic automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-complement.md)
- [Alphabet preimage](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/alphabet-preimage.md)
- [Regular languages are closed under alphabet preimages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/alphabet-preimage-2.md)
- [The ε-NFA for the homomorphic image](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/nfa.md)
- [Homomorphic images of regular languages over finite alphabets are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)
- [Distinguishable words](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/distinguishable.md)
- [Distinguishable words reach different DFA states](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/eval-ne-of-distinguishable.md)

## Sources

- *Logic*, lecture 21 notes, Chennai Mathematical Institute, 3 November 2015, the Büchi–Elgot–Trakhtenbrot theorem with both directions of its proof and the complexity remark, <https://www.cmi.ac.in/~madhavan/courses/logic2015/lectures/lecture21-03nov2015.txt>
- W. Thomas, *Applied Automata Theory*, lecture notes, RWTH Aachen University, Chapters 0 and 1
