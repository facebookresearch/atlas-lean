# Alon–Roichman closed-walk probability bound

Let $G$ be a finite group of order $n\ge 2$, and use the random Cayley graph and word assignment of the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md). Let $k\ge 1$ be the number of generators, and let $m\ge 1$ be an integer with $n>2m$. Let $P_{2m}$ be the probability, conditional on the graph, that a random walk of length $2m$ is closed.

Put

$$
L=2m\left(1-\frac{\ln\ln(2m)}{\ln(2m)}\right).
$$

Then, as $m/n\to 0$,

$$
E(P_{2m})
\le
2^{2m}\left(\frac{2}{k}\right)^{m\ln\ln(2m)/\ln(2m)}
+
2^L\left(\frac{m}{k}\right)^{L/2}
+
\frac{1}{n}
+
O\left(\frac{m}{n^2}\right).
$$

Here $E$ is expectation over the random graph and $\ln$ is the natural logarithm.

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)

## Proof depends on

- The equivalence of the dynamic word experiment with first choosing the graph and then a walk, in Section 2.1, construction (a)–(c).
- The event-covering inequality $E(P_{2m})\le \Pr(A)+\Pr(B)+\Pr(C)$, Section 2.1, equation (2).
- [Alon–Roichman short reduced-word bound](alon-roichman-short-reduced-word-bound.md)
- [Alon–Roichman bound for words without a singleton](alon-roichman-no-singleton-word-bound.md)
- [Alon–Roichman singleton-assignment bound](alon-roichman-singleton-assignment-bound.md)

## Expansion

Resolve the identity-sequence Fact cited as [BS] or [Lu], Section 4.5, through [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md). Resolve the exposure and sampling dependencies of the bounds for $B$ and $C$, and identify the graph model for the word-experiment equivalence. Preserve the source's omitted-rounding convention when relating integral $k$ to $c\log_2 n$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, Lemma 1 and equations (2)–(5), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
