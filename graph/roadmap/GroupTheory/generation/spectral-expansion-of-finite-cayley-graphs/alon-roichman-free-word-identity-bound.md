# Identity probability for a random free word

Let $d\ge 1$ be an integer and let $t$ be a nonnegative integer. Let $U$ be a [uniformly random](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md) word of length $2t$ in the free monoid on $d$ generators and their formal inverses. An identity sequence is a word whose [reduced form](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md) in the [free group](../../free-groups/free-group.md) $F_d$ is empty. Then

$$
\Pr(U\text{ is an identity sequence})\le \left(\frac{2}{d}\right)^t.
$$

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Uniform distribution on a finite set](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)

## Proof depends on

- [Words with prescribed reduced prefix lengths](free-word-prefix-length-count.md): the number of words with a given length profile.
- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md)
- [Counting finite subsets of a finite type](../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-finite-subsets-of-a-finite-type/counting-finite-subsets-of-a-finite-type.md)
- [Uniform distribution on the whole finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset-univ.md)
- [Probability of an event under the uniform distribution](../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)

## Expansion

- A bound of $\binom{2t}{t}$ on the number of distinct profiles of reduced prefix lengths among identity sequences of length $2t$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, Fact in the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
- A. Broder and E. Shamir, *On the second eigenvalue of random regular graphs*, Proc. 28th IEEE FOCS (1987), 286–294 (not read; unverified), cited by Alon and Roichman for the Fact.
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, §4.5 (not read; unverified), cited by Alon and Roichman for the Fact.
