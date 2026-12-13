# Spira's theorem: logarithmic-depth balancing of Boolean formulas

Every Boolean formula can be restructured into an equivalent formula of depth logarithmic in its leaf size, showing that formula depth and the logarithm of formula leaf size coincide up to constant factors.

**Theorem (Spira, 1971).** Let $F$ be any Boolean formula over the de Morgan basis $\{\land, \lor, \neg\}$ (or over the full binary basis $B_2$) with $S \ge 1$ leaves (input-leaf occurrences, as in `leaf-size.md`; for a de Morgan formula with negations at leaves, $S \le \mathrm{size}(F) + 1$). Then there exists an equivalent Boolean formula $F'$ computing the same Boolean function whose depth satisfies

$$
\mathrm{depth}(F') \le 2 \log_{3/2}(S) + O(1) = O(\log S),
$$

while keeping size polynomial in $S$.

## Depends on

- [Boolean formula](boolean-formula.md)
- [Depth](depth.md)
- [Leaf Size](../../minimum-circuit-size-problem/leaf-size.md)
- [Is Formula](../../minimum-circuit-size-problem/is-formula.md)

## Proof depends on

- [Evaluation of a Boolean formula](eval.md)
- [Substitution into a Boolean formula](subst.md)
- [Evaluation of a substituted formula](eval-subst.md)
- [Size of a substituted formula, tight form](size-subst-le-tight.md)

## Expansion

Add a planned lemma page for the $1/3$–$2/3$ rooted binary tree-separator lemma: every rooted binary tree with $S \ge 3$ leaves contains a node $v$ whose rooted subtree $T_v$ has between $\lceil S/3 \rceil$ and $\lfloor 2S/3 \rfloor$ leaves (for $S \le 2$, the depth is already $O(1)$). Route internal subformula replacement through a one-hole formula context $F_0(y)$ (using a fresh input variable $y$ occurring once) together with `subst.md`, `eval-subst.md`, `size-subst-le-tight.md`, and `eval.md` (or a dedicated planned lemma for constant replacement of an internal subformula): for a separator subformula $G$ of $F$, form $F_{G \leftarrow 0}$ and $F_{G \leftarrow 1}$, each having at most $\lfloor 2S/3 \rfloor$ leaves, with $F \equiv (G \land F_{G \leftarrow 1}) \lor (\neg G \land F_{G \leftarrow 0})$. Recursively balance $G$, $F_{G \leftarrow 0}$, and $F_{G \leftarrow 1}$ to obtain depth at most $2 \log_{3/2} S + O(1)$ and polynomial size.

## Sources

- P. M. Spira, "On time-hardware complexity tradeoffs for Boolean functions", *Proceedings of the 4th Hawaii International Symposium on System Sciences* (1971), 525–527.
- I. Wegener, *The Complexity of Boolean Functions*, Wiley–Teubner, 1987, Chapter 8.
