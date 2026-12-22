# Alon–Roichman bound for words without a singleton

In the [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md), let $k,m\ge 1$, and put
$L=2m(1-\ln\ln(2m)/\ln(2m))$. Let $B$ be the event that the [reduced word](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md) has length at least $L$ and no generator occurs exactly once, counting a generator and its formal inverse together. Then

$$
\Pr(B)\le 2^L\left(\frac{m}{k}\right)^{L/2}.
$$

## Depends on

- [Alon–Roichman free-word experiment](alon-roichman-free-word-experiment.md)
- [Free group](../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Counting letters in the reduced representative](../../free-groups/reduced-word-length-in-a-free-group/counting-letters.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Counting finite subsets of a finite type](../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-finite-subsets-of-a-finite-type/counting-finite-subsets-of-a-finite-type.md)
- [Real power of a product](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md)
- [Real power with a product exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md)
- [Monotonicity of real powers in the base](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow.md)
- [Real powers of a base at most one decrease with the exponent](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow-of-exponent-ge.md)

## Expansion

- **Uniformity at fixed length.** For each integer $r\ge L$ with $\Pr(\ell(W)=r)>0$, the conditional distribution of $W$ given $\ell(W)=r$ is uniform on the reduced words of length $r$.
- **First-occurrence pattern bound.** In a uniformly chosen reduced word of length $r\ge 1$ on $k$ generators and their inverses, let $S$ be the set of positions where a generator first appears, ignoring signs. For each $T\subseteq\{1,\ldots,r\}$ with $|T|\le r/2$, the probability that $S=T$ is at most $(r/(2k))^{r/2}$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, equation (4) and the concluding paragraph of the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
