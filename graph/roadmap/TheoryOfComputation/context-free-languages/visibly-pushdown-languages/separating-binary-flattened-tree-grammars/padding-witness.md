# The common padding witness in the binary grammar reduction

Let $G_1,G_2$ be context-free grammars in Chomsky normal form over a finite alphabet $\Sigma$, with disjoint languages containing no word of length less than two. Let $G'_1,G'_2$ be their bracketed grammars with empty filler trees, and fix a regular word language $R$ separating $L(G'_1)$ from $L(G'_2)$ over the extended alphabet.

The construction to verify is a choice of three words $e_L,e,e_R$ over the two bracket symbols, common to both grammars and independent of the input word. For each $i\in\{1,2\}$ and each $w=t_1\cdots t_n\in L(G_i)$, the required witness is a word $w'\in L(G'_i)$ syntactically equivalent for $R$ to

$$
e_Lt_1et_2e\cdots et_ne_R.
$$

An expansion should give sourced bracket contexts derivable around the two children of each binary production, then verify the syntactic identities that reduce repeated left and right blocks to the fixed padding. Both derivability in the grammar and equivalence in every surrounding word are needed.

## Depends on

- [The bracketed grammar with empty filler trees](bracketed-grammar.md)
- [Regular separation of two word languages](regular-separation.md)
- [Syntactic equivalence](../../../regular-languages/syntactic-monoids/syntactic-monoid/syntactic-rel.md)

## Proof depends on

- [A common idempotent exponent for syntactic equivalence](syntactic-exponent.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Lemma 3.5 and its proof, in particular (7)–(14) and the four syntactic equivalences that follow.
