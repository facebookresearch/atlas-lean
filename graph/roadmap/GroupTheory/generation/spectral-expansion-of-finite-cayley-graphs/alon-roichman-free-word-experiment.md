# Alon–Roichman free-word experiment

Let $G$ be a finite [group](../../group-basics/group.md) of order $n\ge 2$, and let $k,m$ be positive integers with $k\le n$. The free monoid on the alphabet
$\{a_1,a_1^{-1},\ldots,a_k,a_k^{-1}\}$ consists of words in these formal symbols, including the empty word. Choose a random word $U$ of length $2m$ [uniformly](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md) from this alphabet, and reduce it in the [free group](../../free-groups/free-group.md) $F_k$ to a [reduced word](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md) $W$. Write $\ell(W)$ for its reduced length, with $\ell(W)=0$ for the empty word.

In the group-assignment step, choose $(x_1,\ldots,x_k)$ [uniformly](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md) from the ordered $k$-tuples of pairwise distinct elements of $G$, [independently](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md) of the word $U$ (used without proof in Alon and Roichman, 1994, Section 2.1, proof of Lemma 1, step c). Evaluate each generator $a_i$ as $x_i$ and its formal inverse $a_i^{-1}$ as $x_i^{-1}$. The evaluated word is denoted $W(x_1,\ldots,x_k)$, with the empty word evaluated as the identity $1_G$.

Put

$$
L=2m\left(1-\frac{\ln\ln(2m)}{\ln(2m)}\right),
$$

and define the following events:

- $A$: $\ell(W)<L$.
- $B$: $\ell(W)\ge L$ and no generator occurs exactly once in $W$, counting a generator and its formal inverse together.
- $C$: neither $A$ nor $B$ occurs, and $W(x_1,\ldots,x_k)=1_G$.

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Group](../../group-basics/group.md)
- [Uniform distribution on a finite set](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

None.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, Lemma 1, construction (a)–(c) and events A–C, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
