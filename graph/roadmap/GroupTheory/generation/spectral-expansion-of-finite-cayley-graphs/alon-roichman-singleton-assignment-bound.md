# Alon–Roichman singleton-assignment bound

Let the [group](../../group-basics/group.md) $G$ have order $n\ge 2$. Use the group-assignment step in the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), with word length $2m$ for a positive integer $m$. Assume $n>2m$.

Let $C$ be the event that the [reduced word](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md) has length at least
$L=2m(1-\ln\ln(2m)/\ln(2m))$, has a generator occurring exactly once, counting its formal inverse as the same generator, and evaluates to $1_G$ after assignment. Then

$$
\Pr(C)\le \frac{1}{n-2m}.
$$

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Group](../../group-basics/group.md)

## Proof depends on

None.

## Expansion

- Prove that, for a generator $\tau$ occurring exactly once in $W$, after exposing the assignments of the other generators occurring in $W$, the conditional probability of $g x(\tau)h=1_G$ is at most $1/(n-2m)$ for the known elements $g,h\in G$ (Alon and Roichman, 1994, Section 2.1, proof of Lemma 1, bound (5)).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, singleton exposure argument and equation (5), in the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
