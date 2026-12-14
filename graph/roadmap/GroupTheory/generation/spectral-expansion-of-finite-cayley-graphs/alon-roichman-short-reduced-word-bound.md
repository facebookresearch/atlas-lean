# Alon–Roichman short reduced-word bound

In the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let $k,m\ge 1$ be the numbers of generators and half the word length, respectively. Let $A$ be the event that the reduced word has length below
$L=2m(1-\ln\ln(2m)/\ln(2m))$. Then

$$
\Pr(A)\le
2^{2m}\left(\frac{2}{k}\right)^{m\ln\ln(2m)/\ln(2m)}.
$$

Here $\Pr$ is the probability of the uniformly chosen free word, and $\ln$ is the natural logarithm.

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

- [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md)
- The count of at most $2^{2m}$ possible positions for an identity subsequence, and its length estimate, in Section 2.1, immediately before equation (3).

## Expansion

Resolve the proof dependency of [Identity probability for a random free word](alon-roichman-free-word-identity-bound.md), the Fact cited by Alon–Roichman as [BS] or [Lu], Section 4.5.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, equation (3), in the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
