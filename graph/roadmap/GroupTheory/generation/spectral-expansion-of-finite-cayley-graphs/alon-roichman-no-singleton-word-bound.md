# Alon–Roichman bound for words without a singleton

In the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let $k,m\ge 1$, and put
$L=2m(1-\ln\ln(2m)/\ln(2m))$. Let $B$ be the event that the reduced word has length at least $L$ and no generator occurs exactly once, counting a generator and its formal inverse together. Then

$$
\Pr(B)\le 2^L\left(\frac{m}{k}\right)^{L/2}.
$$

Here $\Pr$ is the probability of the free-word experiment and $\ln$ is the natural logarithm.

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

- The first-occurrence and remaining-letter exposure estimate in Section 2.1, equation (4).
- The decreasing-function or trivial-bound argument replacing the variable reduced length by $L$, in the concluding paragraph of the proof of Lemma 1.

## Expansion

State the first-occurrence exposure estimate as a separate result with its precise probability space. Equation (4) is written using the variable reduced length; its passage to this unconditional bound must be recorded without assuming an unsupported conditional distribution of reduced words.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, equation (4) and the concluding paragraph of the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
