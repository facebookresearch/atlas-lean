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

- [Subadditivity of reduced-word length](../../free-groups/reduced-word-length-in-a-free-group/length-of-product.md)
- [Evaluation of free words by a group homomorphism](../../free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md)
- [Falling factorial count for embeddings](../../../Combinatorics/elementary-enumeration/counting-injections-between-finite-types/falling-factorial-count-for-embeddings.md)
- [Conditional probability as a ratio of event weights](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/prob-cond-weights.md)
- [Additivity of event weights over the fibres of a map](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/sum-prob-filter-eq.md)

## Expansion

- Conditional uniformity of a singleton generator's image on the unused elements of $G$, given the reduced word and a feasible assignment to the other generators occurring in it.
- Uniqueness, if it exists, of the image of a singleton generator that makes the reduced word evaluate to $1_G$, for either sign of its occurrence and fixed images of the other generators in the word.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, singleton exposure argument and equation (5), in the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
