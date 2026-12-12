# Piecewise-testable separability is equivalent to the diagonal problem for full trios

Let $\mathcal C$ be a language class that contains at least one nonempty language and has the following effective closures. If $L \in \mathcal C$ is over an alphabet $A$ and $B$ is any finite alphabet, then $\mathcal C$ effectively contains the $B$-projection of $L$, a language over $A \cap B$, and the $B$-upward closure of $L$, a language over $A \cup B$ obtained by inserting arbitrary letters of $B$; $\mathcal C$ is also effectively closed under intersection with regular languages. For a language $L \subseteq \{a_1, \dots, a_m\}^*$, the *diagonal problem* asks whether, for every $k \in \mathbb N$, the Parikh image of some word of $L$ has at least $k$ occurrences of every $a_i$.

The following four properties of $\mathcal C$ are equivalent:

1. separability of two languages in $\mathcal C$ by a piecewise testable language is decidable;
2. the diagonal problem is decidable for $\mathcal C$;
3. the simultaneous unboundedness problem, the diagonal problem restricted to languages in $a_1^* \cdots a_m^*$, is decidable for $\mathcal C$; and
4. a finite automaton for the downward closure of each language in $\mathcal C$ can be computed effectively.

In particular, a full trio with effectively computable semilinear Parikh images has decidable piecewise-testable separability: the diagonal problem is decidable from a finite semilinear representation.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [Piecewise testable languages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)
- [Parikh image of a language](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear set of vectors](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Sources

- W. Czerwiński, W. Martens, L. van Rooijen, M. Zeitoun and G. Zetzsche, "A characterization for decidable separability by piecewise testable languages", *Discrete Mathematics & Theoretical Computer Science* 19(4), paper 1, 2017, doi:[10.23638/DMTCS-19-4-1](https://doi.org/10.23638/DMTCS-19-4-1): Section 2.2, Definition 2.3 and Theorem 2.6 (the four equivalent properties), Section 4 (proof of Theorem 2.6), and Section 5, "Effectively semilinear Parikh images" (deciding the diagonal problem from a semilinear representation).
