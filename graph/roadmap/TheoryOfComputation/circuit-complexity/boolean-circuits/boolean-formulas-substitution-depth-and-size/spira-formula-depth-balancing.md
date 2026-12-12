# Spira's theorem: logarithmic-depth balancing of Boolean formulas

Every Boolean formula can be restructured into an equivalent formula of depth logarithmic in its size, proving that formula depth and logarithm of formula size coincide up to constant factors.

**Theorem (Spira, 1971).** Let $F$ be any Boolean formula over the de Morgan basis $\{\land, \lor, \neg\}$ (or over the full binary basis $B_2$) with $S \ge 2$ leaves. Then there exists an equivalent Boolean formula $F'$ computing the same Boolean function whose depth satisfies

$$
\mathrm{depth}(F') \le c \log_2 S
$$

for a universal constant $c > 0$ (specifically $c = 2 / \log_2(3/2) < 3.42$ in Spira's construction), while keeping size polynomial in $S$.

## Depends on

- [Boolean formula](boolean-formula.md)
- [Size](size.md)
- [Depth](depth.md)

## Proof depends on

- [Boolean formula](boolean-formula.md)
- [Size](size.md)
- [Depth](depth.md)

## Expansion

Prove the tree-separator lemma for rooted binary trees: every binary tree with $S \ge 2$ leaves contains an internal node $v$ whose rooted subtree $T_v$ has between $\lceil S/3 \rceil$ and $\lfloor 2S/3 \rfloor$ leaves. Given a formula $F$ of size $S$, locate such a subformula $G$ and form the two residual formulas $F_{G \leftarrow 0}$ and $F_{G \leftarrow 1}$ obtained by substituting $0$ and $1$ for $G$; each has size at most $2S/3$, and $F \equiv (G \land F_{G \leftarrow 1}) \lor (\neg G \land F_{G \leftarrow 0})$. Recursively balance $G$, $F_{G \leftarrow 0}$, and $F_{G \leftarrow 1}$ to bound the depth by $2 \log_{3/2} S + O(1)$.

## Sources

- P. M. Spira, "On time-hardware complexity tradeoffs for Boolean functions", *Proceedings of the 4th Hawaii International Symposium on System Sciences* (1971), 525–527.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner, 1987.
