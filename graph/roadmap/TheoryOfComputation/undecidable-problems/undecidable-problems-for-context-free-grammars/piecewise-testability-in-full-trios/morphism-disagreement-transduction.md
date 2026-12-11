# A rational transduction for disagreement with a morphism

Let $A$ be a finite nonempty alphabet disjoint from $\{0,1\}$ and $\gamma:A^*\to\{0,1\}^*$ a monoid morphism. Write $L_{ab}=\{a^n b^n:n\geq 0\}$ for two distinct input letters $a,b$. From the images of the letters under $\gamma$ one can construct a rational transduction $R_\gamma$ with

$$
R_\gamma(L_{ab})=\{uv:u\in A^+,\ v\in\{0,1\}^*,\ v\ne\gamma(u)\}.
$$

## Depends on

- [Rational relations and transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [The language $a^n b^n$](../../../context-free-languages/closure-and-pumping/non-closure-of-context-free-languages/eq-pow-lang.md)

## Proof depends on

- [Transducers realize exactly the rational transductions](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/transducers-realize-exactly-the-rational-transductions.md)

## Sources

- W. Czerwiński, W. Martens, L. van Rooijen, M. Zeitoun and G. Zetzsche, “A characterization for decidable separability by piecewise testable languages”, *Discrete Mathematics & Theoretical Computer Science* 19(4), article 1 (2017), [doi:10.23638/DMTCS-19-4-1](https://doi.org/10.23638/DMTCS-19-4-1), [arXiv:1410.1042v4](https://arxiv.org/abs/1410.1042v4), proof of Lemma 6.1, equation (6.1) and its construction, pp. 21–22.
