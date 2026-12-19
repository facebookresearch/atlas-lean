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

## Proof depends on

None.

## Expansion

- Prove that for every integer $l\ge L$, conditional on $\ell(W)=l$, the probability that no generator occurs exactly once in $W$, counting a generator and its formal inverse together, is at most $2^{l}(l/(2k))^{l/2}\le 2^{l}(m/k)^{l/2}$ (Alon and Roichman, 1994, Section 2.1, equation (4)).
- Prove that $2^{l}(m/k)^{l/2}\le 2^{L}(m/k)^{L/2}$ for every $l\ge L$ whenever $2^{L}(m/k)^{L/2}\le 1$ (Alon and Roichman, 1994, Section 2.1, the remark closing the proof of Lemma 1).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Section 2.1, equation (4) and the concluding paragraph of the proof of Lemma 1, [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
