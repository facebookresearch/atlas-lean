# Barbera-Sonnenschein-Zhou voting by committees

When voters choose a set of objects and their preferences are separable, the strategy-proof rules that can reach every set are exactly the voting-by-committees rules, which decide each object separately by the coalition of voters who find it good.

**Setting.** Let $N=\{1,\dots,n\}$ and $K$ a finite nonempty set of objects. Let $\mathcal S$ be the set of separable linear orders on $2^K$ and, for $\succ_i\in\mathcal S$, let $G(\succ_i)$ be its set of good objects, as in [Voting by committees](voting-by-committees-rule.md). A social choice function $f:\mathcal S^N\to 2^K$ satisfies *voter sovereignty* if it is onto and is strategy-proof if for all $i$, $\succ$ and $\succ'_i$,

$$
f(\succ)\ \succeq_i\ f(\succ'_i,\succ_{-i}).
$$

**Theorem (Barberà-Sonnenschein-Zhou 1991).** $f$ is strategy-proof and onto if and only if it is voting by committees: there are committees $(\mathcal W_x)_{x\in K}$ with $f(\succ)=\{x : \{i : x\in G(\succ_i)\}\in\mathcal W_x\}$ for every profile.

## Expansion

- Show strategy-proofness and ontoness give dependence only on each voter's set of good objects.
- Show for each object that whether it is chosen depends only on which voters regard it as good, and is monotone in that set.
- Define the committee of each object as the coalitions that force it in, and check the empty coalition is losing and the family is nonempty.
- Verify that voting by committees is strategy-proof and onto on separable preferences.

## Depends on

- [Voting by committees](voting-by-committees-rule.md)

## Proof depends on

- [Voting by committees](voting-by-committees-rule.md)

## Sources

- [Barberà, Sonnenschein and Zhou (1991), Voting by committees, Econometrica 59, 595-609](https://doi.org/10.2307/2938220)
