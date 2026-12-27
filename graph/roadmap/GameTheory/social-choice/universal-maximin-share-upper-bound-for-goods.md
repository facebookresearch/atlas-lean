# The universal maximin-share guarantee for goods is at most 20/21

Call $\alpha\in[0,1]$ **universal** if, for every integer $n\ge 1$, every finite additive goods instance with $n$ equally entitled agents and positive maximin shares $\mu_i$ admits an allocation $B$ satisfying $v_i(B_i)\ge\alpha\mu_i$ for every agent $i$. Let $\alpha^{\mathrm{MMS}}$ be the supremum of these universal factors. Then

$$
\alpha^{\mathrm{MMS}}\le\frac{20}{21}.
$$

More precisely, there exists an instance with four agents, eleven goods, and positive maximin shares such that for every allocation $B$ there is an agent $i\in\{1,2,3,4\}$ with $v_i(B_i)\le(20/21)\mu_i$. The bound rules out factors strictly greater than $20/21$; it does not assert that $20/21$ is universal.

## Depends on

- [Maximin shares for additive goods](maximin-shares-for-additive-goods.md)

## Proof depends on

- [Each agent in the eleven-good instance has maximin share 21](eleven-good-instance-has-maximin-shares-of-21.md)
- [The best minimum received value in the eleven-good instance is 20](eleven-good-instance-has-best-minimum-value-20.md)

## Sources

- Tomer Ezra and Tamar Garbuz, *Improved Impossibility Bounds for Maximin Share Allocations*, arXiv:2609.15085v2 (2026), §1.1, worst-case goods approximation ratio; §1.2, Theorem 2; §3, four-agent witness. <https://arxiv.org/abs/2609.15085v2>
