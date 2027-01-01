# Rejection bounds common prefixes

Let $M$ be a total deterministic two-counter decider and $k\in\mathbb N$. Suppose its run from the start configuration $(q_0,k,0)$ reaches the rejecting configuration $(q_{\mathrm{rej}},0,0)$ in $n$ instructions. Let $A_1,A_2$ be the [one-counter projections](counter-projections.md) for $k$ over the instruction alphabet $\Sigma$. For $i\in\{1,2\}$ put

$$
P_i=\{u\in\Sigma^*: \text{there exists }v\in\Sigma^*\text{ with }uv\in L(A_i)\}.
$$

Every $u\in P_1\cap P_2$ satisfies $|u|<n$. In particular the bound excludes length $n$ itself. The extensions witnessing membership in the two prefix sets need not coincide.

## Depends on

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [The two one-counter projections](counter-projections.md)
- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)

## Proof depends on

- [Enabled steps](../tr-iff.md)
- [Exact-configuration acceptance](../mem-language-iff.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §7, proof of Proposition 31, p. 20:24 (prefix sets in case (b)).
