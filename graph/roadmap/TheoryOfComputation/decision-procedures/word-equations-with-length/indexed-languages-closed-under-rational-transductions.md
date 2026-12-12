# Indexed languages are effectively closed under rational transductions

Let $L \subseteq \Sigma^*$ be an indexed language given by an indexed grammar and let $\tau$ be a rational transduction from $\Sigma^*$ to $\Gamma^*$ given by a transducer. Then the language $\tau(L) = \bigcup_{x \in L} \tau(x) \subseteq \Gamma^*$ is indexed, and an indexed grammar for it can be computed from the two descriptions.

## Depends on

- [Indexed grammars and indexed languages](indexed-grammars.md)
- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Expansion

The only source available here states the result without a proof or a reference: "It is well-known that indexed languages are (effectively) closed under applying rational transductions. In other words, for every indexed language $L$, we can compute an indexed grammar for the language $RL$" (Ciobanu and Zetzsche, Section 4, "Transductions", where $RL$ is the image of $L$ under the rational relation $R$). A good expansion supplies a refereed source that proves the closure and its effectiveness, for instance through the closure properties of Aho's indexed languages, or proves it directly by a construction of an indexed grammar from the grammar and the transducer. The page of the same kind for context-free languages is [Rational transductions preserve regular and context-free languages](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-transductions-preserve-regular-and-context-free.md).

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4 ("Transductions"): the statement, not proved there.
