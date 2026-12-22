# Spira's theorem: logarithmic-depth balancing of Boolean formulas

Every Boolean formula can be restructured into an equivalent formula whose depth is logarithmic in the original leaf count, establishing that formula depth is tightly controlled by formula size.

**Theorem (Spira, 1971).** Let $F$ be a De Morgan Boolean formula tree (over binary $\land, \lor$ and unary $\neg$, where each gate including $\neg$ contributes $1$ to depth and $L(F) \ge 1$ counts input-leaf occurrences). Then there exists an equivalent De Morgan Boolean formula tree $F'$ computing the same Boolean function whose depth satisfies

$$
\mathrm{depth}(F') \le 2 \log_{3/2} L(F) + 1 = O(\log L(F)).
$$

## Depends on

- [Boolean formula](boolean-formula.md)
- [Evaluation of a Boolean formula](eval.md)
- [Depth](depth.md)

## Proof depends on

- [Substitution into a Boolean formula](subst.md)
- [Evaluation of a substituted formula](eval-subst.md)

## Expansion

Add a planned definition page for leaf count $L(F)$ on Boolean formula trees (so both depth and leaf count live on the same formula-tree model) and a planned proof-prerequisite lemma for the binary-tree centroid separator: every rooted binary tree $T$ with $L \ge 2$ leaves contains a subtree $T_v$ with $\frac{1}{3} L \le L(T_v) \le \frac{2}{3} L$. Prove the recurrence $d(L) \le 2 + d(\lfloor 2L/3 \rfloor)$ with base case $d(1) \le 1$ (a formula with one input leaf simplifies to a literal $x_i$, $\neg x_i$, or a constant, of depth at most $1$). For $L(F) \ge 2$, push negations to leaves by De Morgan's laws (without increasing leaf count), pick a separator subformula $G$ with $\frac{1}{3} L(F) \le L(G) \le \frac{2}{3} L(F)$, factor $F$ as a one-hole context $C$ with a fresh variable $y$ occurring once ($F = C[y \mapsto G]$), substitute constants $0$ and $1$ for $y$ via [formula substitution](subst.md) and [evaluation of substitution](eval-subst.md), and constant-propagate to obtain $F_0, F_1$ with $L(F_0), L(F_1) \le \frac{2}{3} L(F)$. Recursively balance $G$ (producing both $G'$ and its De Morgan dual $\overline{G'}$ of the same depth, avoiding an extra $\neg$ layer), $F_0$, and $F_1$ in parallel, and combine as $(G' \land F'_1) \lor (\overline{G'} \land F'_0)$, adding depth $2$ per level to yield $\mathrm{depth}(F') \le 2 \log_{3/2} L(F) + 1$.

## Sources

- P. M. Spira, "On time-hardware complexity tradeoffs for Boolean functions", *Proceedings of the 4th Hawaii International Symposium on System Sciences* (1971), 525–527.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner, 1987, Chapter 8.
