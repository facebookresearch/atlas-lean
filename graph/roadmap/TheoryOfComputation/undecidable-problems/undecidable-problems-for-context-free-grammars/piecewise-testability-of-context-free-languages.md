# Piecewise testability of context-free languages is undecidable

There is a finite alphabet $A$ such that no algorithm decides, for a
[context-free grammar](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
$G$ over $A$, whether its [language](../../decision-procedures/encodings-of-context-free-grammars/language.md)
$L(G) \subseteq A^*$ is [piecewise testable](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md).
That is, the question is whether $L(G)$ is a finite Boolean combination of languages of the form
$A^* a_1 A^* \cdots a_k A^*$, where $k \ge 0$ and $a_1,\ldots,a_k \in A$.

## Depends on

- [Context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Encoded context-free grammars](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
- [Language of an encoded grammar](../../decision-procedures/encodings-of-context-free-grammars/language.md)
- [Piecewise testable languages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Whether a context-free grammar generates every word is undecidable](exists-not-tm2-decidable-univ.md)
- [Grammar of the reduction from universality to regularity](../regularity-problem-for-context-free-languages/reg-grammar.md)
- [Universality many-one reduces to regularity of context-free languages](../regularity-problem-for-context-free-languages/many-one-reducible-univ-is-regular.md)
- [The language of the regularity grammar](../regularity-problem-for-context-free-languages/language-reg-grammar.md)
- [Unique decomposition at the separator](../regularity-problem-for-context-free-languages/eq-of-map-tl-append-sep.md)
- [Regular languages are closed under alphabet preimages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/inverse-homomorphic-images-of-regular-languages/alphabet-preimage-2.md)
- [The language $\{0^n 1^n\}$ is not regular](../regularity-problem-for-context-free-languages/not-is-regular-zero-one.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Informally uses

- [The Post correspondence problem is undecidable](../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [The language $a^n b^n$ is context-free](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/non-closure-of-context-free-languages/eq-pow-lang-is-context-free.md)
- [Rational transductions preserve regular and context-free languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-transductions-preserve-regular-and-context-free.md)

## Expansion

A good expansion links a page stating that piecewise testable languages are closed under residuals
(left and right quotients by a word). It also links pages stating that every piecewise testable
language is regular and that $T^* \# \{0,1\}^*$ is piecewise testable for any finite alphabet $T$
and three distinct new letters $\#,0,1$.

For $T$ with decidable equality and a primitive recursive encoding, the map from an encoded
context-free grammar $g$ over $T$ to its regularity grammar is
[computable](../regularity-problem-for-context-free-languages/many-one-reducible-univ-is-regular.md).
**Proof depends on** refers to this construction, in which the language of the regularity grammar
has [left quotient](../regularity-problem-for-context-free-languages/not-is-regular-reg-lang.md)
$\{0^n 1^n : n \ge 0\}$ by $w\#$ for $w \in T^* \setminus L(g)$, whereas **Informally uses** lists
prerequisites for the full-trio argument of Czerwiński et al. (Lemma 6.1, Proposition 6.2 and Corollary 6.3).

## Remarks

The source's claims beyond the statement above. Czerwiński et al. (§6, Proposition 6.2, crediting
Thomas Place) establish the same undecidability for every full trio containing
$\{a^n b^n : n \ge 0\}$ for distinct letters $a,b$. A full trio is a class containing a nonempty
language and effectively closed under rational transductions (§2.2). The result applies, for example,
to languages of labelled Petri nets (§§5–6).

In contrast, for the classes in §5, including context-free languages, separation by a piecewise
testable language is decidable: given two languages $K,L$ in the class, does some piecewise testable
language contain $K$ and have empty intersection with $L$?

## Sources

- Source: [W. Czerwiński, W. Martens, L. van Rooijen, M. Zeitoun and G. Zetzsche, "A characterization for decidable separability by piecewise testable languages", *Discrete Mathematics and Theoretical Computer Science* 19(4), FCT '15 special issue, article 1, 2017, doi:10.23638/DMTCS-19-4-1; Corollary 6.3 of the version arXiv:1410.1042v4, with Lemma 6.1 and Proposition 6.2 and their proofs][czerwinski2017separability].
