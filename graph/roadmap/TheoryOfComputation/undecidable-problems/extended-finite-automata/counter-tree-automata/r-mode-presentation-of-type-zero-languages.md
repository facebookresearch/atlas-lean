# R-mode presentation of a type-0 language

The starting point of the single-counter simulation is a grammar with an **unrestricted finite index alphabet**. The construction to expand here takes a language presented by a type-0 grammar (an unrestricted string-rewriting grammar) and presents the same language by an indexed grammar in R-mode. In R-mode the leftmost nonterminal is rewritten and the unused part of its index word is passed to the next leftmost nonterminal, not copied to every new nonterminal.

The required normal form uses $A\to BC$, $A\to a$, $A\to Bf$, and $Af\to B$, where $A,B,C$ are nonterminals, $f$ is an index symbol, and $a$ is a terminal or the empty word. A breakdown should give an algorithm taking the finite production list of a type-0 grammar to the finite production list of an equivalent R-mode indexed grammar in these four forms, including the normalization step. Equality of the two language classes alone does not supply that algorithm. Encoding that finite index alphabet by a counter is a separate step.

## Depends on

- [Language of an unrestricted grammar](../../../context-sensitive-languages/context-sensitive-grammars/language.md)

## Proof depends on

None.

## Sources

- R. Parchmann and J. Duske, [“Grammars, derivation modes and properties of indexed and type-0 languages”](https://doi.org/10.1016/0304-3975(87)90099-5), *Theoretical Computer Science* 49 (1987), 23–42 (derivation modes and the type-0 characterization).
- J. Duske, M. Middendorf and R. Parchmann, [“Indexed counter languages”](https://doi.org/10.1051/ita/1992260100931), *RAIRO – Theoretical Informatics and Applications* 26 (1992), §5, p. 111, opening of the proof of Theorem 5.1, forms (a)–(d).
