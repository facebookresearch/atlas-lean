# Alon–Roichman singleton-assignment bound

Let $G$ have order $n\ge 2$. Use the group-assignment step in the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), with word length $2m$ for a positive integer $m$. Assume $n>2m$.

Let $C$ be the event that the reduced word has length at least
$L=2m(1-\ln\ln(2m)/\ln(2m))$, has a generator occurring exactly once, counting its formal inverse as the same generator, and evaluates to $1_G$ after assignment. Then

$$
\Pr(C)\le \frac{1}{n-2m}.
$$

Consequently, as $m/n\to 0$,

$$
\Pr(C)\le \frac{1}{n}+O\left(\frac{m}{n^2}\right).
$$

Here $\Pr$ includes the random word and the group assignments; $\ln$ is the natural logarithm.

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)

## Proof depends on

- The exposure of all assignments except a generator occurring once, reducing the return event to $g x(\tau)h=1_G$ for known $g,h\in G$, in Section 2.1, immediately before equation (5).

## Expansion

Resolve the sampling convention of the group-assignment step and record its singleton exposure bound. The denominator $n-2m$ is positive only when $n>2m$. The source's $O(m/n^2)$ notation supplies no exact finite-parameter constant.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, singleton exposure argument and equation (5), in the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
