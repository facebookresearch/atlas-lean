# Büchi–Elgot–Trakhtenbrot theorem

Let $\Sigma$ be a finite alphabet and view a word $w = a_1 \cdots a_n$ over $\Sigma$ as the structure with universe $\{1, \dots, n\}$, the order $<$ and, for each $a \in \Sigma$, the unary predicate $P_a = \{i : a_i = a\}$; the empty word is the empty structure, as in [monadic second-order logic over words](monadic-second-order-logic-over-words.md). A language $L \subseteq \Sigma^*$ is defined by a sentence of monadic second-order logic over these structures if and only if $L$ is regular, that is, recognized by a finite automaton. Both conversions are effective: a formula is translated into a finite automaton by induction on the formula, using closure of the regular languages under union, complement and projection, and an automaton into a formula that guesses an accepting run with one set variable per state.

## Depends on

- [Monadic second-order logic over words](monadic-second-order-logic-over-words.md)

## Proof depends on

- [Regular languages are closed under union](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-of-regular-languages/regular-languages-are-closed-under-union.md)
- [Regular languages are closed under intersection](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-of-regular-languages/regular-languages-are-closed-under-intersection.md)
- [Regular languages are closed under complement](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-of-regular-languages/regular-languages-are-closed-under-complement.md)
- [Homomorphic images of regular languages over finite alphabets are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-of-regular-languages/hom-image.md)

## Remarks

The source's claims beyond the statement above. Thomas writes that the direction from formulas to automata "amounts to the proof that the class of recognizable languages shares well-known closure properties, namely closure under complement, under union, and under projection" (proof of Theorem 3.1), and that "The time complexity of any algorithm converting MSO-formulas (even FO[S,<]-formulas) to equivalent finite automata cannot be bounded by an elementary function" (Section 3.1).

## Sources

- J. R. Büchi, "Weak second-order arithmetic and finite automata", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 6:66–92, 1960
- W. Thomas, "Languages, automata, and logic", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997, doi:10.1007/978-3-642-59126-6_7; numbering of the preprint, Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996, <https://www.cs.cornell.edu/courses/cs6860/2010fa/Handouts/thomas.pdf>: Section 3.1, "Theorem 3.1 (Büchi [Bü60], Elgot [Elg61]) A language of finite words is recognizable by a finite automaton iff it is MSO[S]-definable, and both conversions, from automata to formulas and vice versa, are effective.", with its proof; Section 2, where the empty word is admitted as a model and "in MSO-logic the order relation < over words becomes definable in terms of successor S", while S is first-order definable from <.
