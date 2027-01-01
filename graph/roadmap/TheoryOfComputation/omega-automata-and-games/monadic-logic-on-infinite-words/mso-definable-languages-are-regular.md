# MSO-definable languages are regular

Over a finite alphabet $\Sigma$, view a word $w = a_0 \cdots a_{n-1}$ as the structure with domain $\{0, \dots, n-1\}$, the successor relation, the order $<$ and, for each letter $a$, the unary predicate $P_a = \{i : a_i = a\}$; the empty word is the empty structure, as in [monadic second-order logic over words](../logic-and-tree-automata/monadic-second-order-logic-over-words.md). A language $L \subseteq \Sigma^*$ is definable by a sentence of monadic second-order logic over these structures if and only if it is regular, that is, recognized by a finite automaton (the Büchi–Elgot–Trakhtenbrot theorem). In particular, a language of nonempty words is definable by a sentence over the structures of nonempty words if and only if it is regular. Both conversions are effective. From an automaton one writes an existential monadic sentence whose set variables, one for each state, guess an accepting run; from a sentence one builds an automaton by induction on the formula, using closure of regular languages under Boolean operations and under projection of an extended alphabet for set quantifiers. The construction from sentences has nonelementary worst-case size.

## Depends on

- [Monadic second-order logic over words](../logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [Word model of a nonempty word](../logic-and-tree-automata/word-models-and-satisfaction/word-model.md)
- [Satisfaction of a sentence by a word](../logic-and-tree-automata/word-models-and-satisfaction/word-holds.md)
- [Language of a deterministic automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)

## Proof depends on

- [Union by a product automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-union.md)
- [Intersection by a product automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-intersection.md)
- [Complementation of a deterministic automaton](../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa-complement.md)
- [Regular languages are closed under union](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/regular-languages-are-closed-under-union.md)
- [Regular languages are closed under intersection](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/regular-languages-are-closed-under-intersection.md)
- [Complements of regular languages are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/complements-of-regular-languages-are-regular.md)
- [Alphabet preimage](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/alphabet-preimage.md)
- [Regular languages are closed under alphabet preimages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/alphabet-preimage-2.md)
- [The ε-NFA for the homomorphic image](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/nfa.md)
- [Homomorphic images of regular languages over finite alphabets are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)
- [Distinguishable words](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/distinguishable.md)
- [Distinguishable words reach different DFA states](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/eval-ne-of-distinguishable.md)

## Remarks

The source's claims beyond the statement above. Thomas (§3.1) notes that even for first-order formulas the conversion has nonelementary worst-case complexity.

## Sources

- *Logic*, lecture 21 notes, Chennai Mathematical Institute, 3 November 2015, the Büchi–Elgot–Trakhtenbrot theorem with both directions of its proof and the complexity remark, <https://www.cmi.ac.in/~madhavan/courses/logic2015/lectures/lecture21-03nov2015.txt>
- W. Thomas, *Applied Automata Theory*, lecture notes, RWTH Aachen University, Chapters 0 and 1
- J. R. Büchi, "Weak second-order arithmetic and finite automata", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 6:66–92, 1960
- W. Thomas, "Languages, automata, and logic", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997, pp. 389–455, doi:10.1007/978-3-642-59126-6_7; numbering of the preprint, Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996, <https://www.cs.cornell.edu/courses/cs6860/2010fa/Handouts/thomas.pdf>: §3.1, Theorem 3.1 and proof; §2 for the empty word and MSO interdefinability of order and successor.
