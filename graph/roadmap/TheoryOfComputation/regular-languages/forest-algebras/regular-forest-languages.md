# Regular forest languages

The regular forest languages are the forest languages that finite automata on unranked ordered forests recognize, and equally the ones that monadic second-order logic defines.

Over a finite alphabet $A$, call a forest language $L \subseteq H_A$ *regular* when it is [MSO-definable](monadic-second-order-logic-over-forests.md): $L = L_\varphi$ for a sentence $\varphi$ of monadic second-order logic over forests, which has the letter predicates, the ancestor relation and the order of siblings.

## Remarks

The source's claims beyond the statement above. The sources define regularity through automata and state its agreement with this logic:

- "There are several notions of automata for unranked ordered trees, see for instance [8, chapter 8]. They all recognize the same class of forest languages, called regular, which also corresponds to definability in MSO as defined below." (Bojańczyk, Segoufin and Straubing, Section 2, paragraph "Regular forest languages"; the reference [8] there is Comon et al., *Tree automata techniques and applications*.)
- "In particular a language is definable in MSO$(<, <_h)$ iff it is regular [8, chapter 8]." (the same paper, Section 2, paragraph "Logic", where "$<_h$" is the sibling relation.)
- "We can define regular forest languages by means of an automaton model that is a minor modification of the standard bottom-up tree automaton. The transition function has to be altered to cope with unbounded branching, and the acceptance condition needs to take account of the sequence of states in the roots of all the trees in the forest. See [3] for a precise definition of such an automaton model. The usual equivalence between monadic second-order logic and regularity holds in this setting." (Bojańczyk, Straubing and Walukiewicz, Section 3, opening paragraph; the reference [3] there is Bojańczyk and Walukiewicz, "Forest algebras".)

## Depends on

- [Monadic second-order logic over forests](monadic-second-order-logic-over-forests.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 2, paragraphs "Regular forest languages" and "Logic" (regular languages are those definable in MSO with the ancestor and sibling orders).
- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 3, opening paragraph (regular forest languages by automata, and their agreement with monadic second-order logic).
