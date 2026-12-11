# The prefix-function strong bimonoid

Let $\Delta$ be a finite nonempty alphabet, $\Delta^*$ its finite words and
$X=\Delta^*\cup\{\infty\}$, where $\infty\notin\Delta^*$. Extend longest common prefix to $X$ by
$\operatorname{lcp}(w,\infty)=\operatorname{lcp}(\infty,w)=w$ for every $w\in X$.

The carrier $F(X)$ consists of all computable maps $f:X\to X$ with $f(\infty)=\infty$. Addition is
pointwise longest common prefix: $(f\oplus g)(w)=\operatorname{lcp}(f(w),g(w))$. Multiplication is
composition. The zero is the constant map with value $\infty$, and the one is the identity map on
$X$. These operations form a strong bimonoid with idempotent addition.

## Depends on

- [Longest common prefix](../../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/radix-trie/common-prefix.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Expansion

Separate the longest-common-prefix monoid on $X$ from its pointwise lift to functions fixing
$\infty$. For use of this algebra as input to the reductions, distinguish those algebraic laws from
the recursive-carrier and computable-operations requirements at the beginning of §8.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.1, p. 37 (construction before Lemma 8.2).
