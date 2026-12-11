# Piecewise testability of context-free languages is undecidable

No algorithm decides, given a context-free grammar $G$ over a finite nonempty alphabet $A$, whether its language $L(G)$ is piecewise testable. Here piecewise testable means a finite Boolean combination of languages $A^*a_1A^*\cdots a_kA^*$, where the $a_i$ are letters of $A$.

## Depends on

- [Context-free languages](../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)
- [Piecewise testable languages](../../regular-languages/syntactic-monoids/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of piecewise testability in full trios containing $L_{ab}$](piecewise-testability-in-full-trios/undecidability-in-full-trios.md)
- [Rational transductions preserve regular and context-free languages](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-transductions-preserve-regular-and-context-free.md)
- [The language $a^n b^n$ is context-free](../../context-free-languages/closure-and-pumping/non-closure-of-context-free-languages/eq-pow-lang-is-context-free.md)

## Proof

The context-free languages form a full trio and contain $\{a^n b^n:n\geq 0\}$ for distinct letters $a,b$, so the undecidability theorem for full trios applies.

## Sources

- W. Czerwiński, W. Martens, L. van Rooijen, M. Zeitoun and G. Zetzsche, “A characterization for decidable separability by piecewise testable languages”, *Discrete Mathematics & Theoretical Computer Science* 19(4), article 1 (2017), [doi:10.23638/DMTCS-19-4-1](https://doi.org/10.23638/DMTCS-19-4-1), [arXiv:1410.1042v4](https://arxiv.org/abs/1410.1042v4), Corollary 6.3 and the sentence preceding it, p. 23; §2, p. 5, for the definitions.
