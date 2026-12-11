# Regular restriction of nested word languages is undecidable

Let $K,L$ be two regular languages of nested words over the same finite alphabet, given by nested word automata. Identify each nested word with its word over the tagged alphabet, in which calls, returns and internal positions have distinct letter types. It is undecidable whether there is a regular **word** language $R$ over that tagged alphabet for which

$$
R\cap K=L.
$$

Here $K$ and $L$ need not be disjoint. Regularity of the input languages is regularity for nested words; the restricting language $R$ is recognized by an ordinary finite automaton.

## Proof idea

Kopczyński answers Alur's restriction question using separation. For disjoint nested word languages $A,B$, a regular word language separates $B$ from $A$ precisely when it cuts $A\cup B$ down to $B$. The union is again regular as a nested word language.

## Depends on

- [Nested words, tagged encodings and nested word automata](nested-words-and-nested-word-automata.md)
- [Regular word languages](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Regular separation of visibly pushdown languages is undecidable](separation-of-visibly-pushdown-languages.md)
- [Closure of visibly pushdown languages under union](closure-properties-of-visibly-pushdown-languages.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), §1, Alur's question and the paragraph on regular restrictions immediately after it.
