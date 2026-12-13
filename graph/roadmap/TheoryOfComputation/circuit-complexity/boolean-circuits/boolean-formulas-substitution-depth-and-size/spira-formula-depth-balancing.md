# Spira's theorem: logarithmic-depth balancing of Boolean formulas

Every Boolean formula can be restructured into an equivalent formula whose depth is logarithmic in the original leaf count, establishing that formula depth is tightly controlled by formula size.

**Theorem (Spira, 1971).** Let $F$ be a De Morgan Boolean formula tree (over binary $\land, \lor$ and unary $\neg$, with $L(F) \ge 1$ input-leaf occurrences). Then there exists an equivalent De Morgan Boolean formula tree $F'$ computing the same Boolean function whose depth satisfies

$$
\mathrm{depth}(F') \le 2 \log_{3/2} L(F) = O(\log L(F)).
$$

## Depends on

- [Boolean formula](boolean-formula.md)
- [Evaluation of a Boolean formula](eval.md)
- [Depth](depth.md)

## Proof depends on

- [Substitution into a Boolean formula](subst.md)
- [Evaluation of a substituted formula](eval-subst.md)

## Expansion

Add a planned definition page for leaf count $L(F)$ on Boolean formula trees (so both depth and leaf count live on the same formula-tree model) and a planned proof-prerequisite lemma for the binary-tree centroid separator: every rooted binary tree $T$ with $L \ge 2$ leaves contains a subtree $T_v$ with $\frac{1}{3} L \le L(T_v) \le \frac{2}{3} L$. Given a formula tree $F$ with $L(F) \ge 2$, choose a separator subformula $G$ with $\frac{1}{3} L(F) \le L(G) \le \frac{2}{3} L(F)$, let $F_0$ and $F_1$ be the formulas obtained by substituting constants $0$ and $1$ for $G$ ([formula substitution](subst.md) and [evaluation of substitution](eval-subst.md)), recursively balance $G$, $F_0$, and $F_1$ in parallel, and combine via the multiplexer identity $F \equiv (G \land F_1) \lor (\neg G \land F_0)$, increasing depth by at most $2$ while reducing leaf count by a factor of at least $2/3$.

## Sources

- P. M. Spira, "On time-hardware complexity tradeoffs for Boolean functions", *Proceedings of the 4th Hawaii International Symposium on System Sciences* (1971), 525–527.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner, 1987, Chapter 8.
