# Omitting a leaf box loses the Muller game

Let $C$ be a finite nonempty color set and let $C\in\mathcal F\subseteq 2^C$. Form the Zielonka tree using all maximal subsets of opposite acceptance at each node, including $\varnothing$ when it is such a subset (Dziembowski, Jurdziński and Walukiewicz, Definition 2). Retain all children at accepting nodes and one at each nonleaf rejecting node, choosing a subtree $T$ with the maximum number $m_{\mathcal F}>1$ of leaves. In its [leaf-box arena](muller-leaf-box-arena.md) a final accepting–rejecting pair with empty rejecting label is retained. Fix a strategy $\sigma$ for Eve from the hub. If there is a leaf $s$ whose box is never visited on **any** play from the hub consistent with $\sigma$, then $\sigma$ is not winning for Eve.

## Proof idea

Adam compares Eve's chosen leaf with the omitted leaf. At their first differing child he uses his two color choices to make the set of colors recurring infinitely often equal to a rejecting label on the path to the omitted leaf.

## Depends on

- [The leaf-box arena for the Muller memory lower bound](muller-leaf-box-arena.md)
- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Proof depends on

None.

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=8), *LICS* (1997), §4.1, Claim 14.2 and its counter-strategy in the proof of Theorem 14.
