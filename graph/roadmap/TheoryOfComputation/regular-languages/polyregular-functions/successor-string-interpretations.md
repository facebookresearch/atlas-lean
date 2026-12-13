# String-to-string interpretations with successor word models

For a word over a finite alphabet, its **successor model** has the word positions as elements and a unary predicate for each letter, as in the ordered model. In place of the order it has only the binary relation $S(x,y)$ saying that $y$ is the position immediately after $x$.

A successor-MSO string-to-string interpretation is a function $f:\Sigma^*\to\Gamma^*$ for which a fixed positive-dimensional MSO interpretation transforms the successor model of each input word $w$ of length at least two into a structure isomorphic to the successor model of $f(w)$. In particular, what the binary output formula must define on the selected tuples is **successor**, not the whole output order. A successor-first-order string-to-string interpretation uses first-order formulas instead.

## Depends on

- [Fixed-dimensional MSO interpretations of relational structures](fixed-dimensional-mso-interpretations.md)
- [Monadic second-order logic over words](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Definition 2 and “Successor instead of order”, pp. 106:4–106:5.
