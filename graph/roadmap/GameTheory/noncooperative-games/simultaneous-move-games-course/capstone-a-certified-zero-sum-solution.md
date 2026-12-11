# Week 14: Capstone: a certified zero-sum solution

The capstone solves one small game completely, using every tool of the course, and certifies the answer three independent ways: support equations, boundary elimination, and primal/dual certificates. The game is

$$A = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix},$$

with rows T, B and columns L, R. The row player receives $A_{ij}$ and maximizes; the column player pays it and minimizes, so the column player's utility matrix is $B = -A$.

## Learning objectives

After this unit you can:

1. prove that a game has no pure saddle point;
2. derive a mixed equilibrium from support equations and prove it is the unique equilibrium by eliminating every boundary case;
3. certify the value with feasible primal and dual solutions of equal objective;
4. keep the conventions straight: $A$ versus $-A$, probabilities in the right order, independence of the two mixtures, both off-support inequalities;
5. check robustness under a constant shift.

## Prerequisites

- Weeks 5–7: product payoffs, the support condition, and equilibrium existence. Week 9: minimax and saddle points; week 10: certificates; week 11: support systems.

## Lesson

Write $p = \Pr(T)$ and $q = \Pr(L)$, chosen independently.

### Step 1: no pure saddle point

A pure saddle point is an entry that is the minimum of its row (column cannot lower it) and the maximum of its column (row cannot raise it).
- (T, L) = 2: row T's minimum is 0, so column would switch to R.
- (T, R) = 0: column R's maximum is 1, so row would switch to B.
- (B, L) = 0: column L's maximum is 2, so row would switch to T.
- (B, R) = 1: row B's minimum is 0, so column would switch to L.

Equivalently, the pure maximin is $\max(\min(2, 0), \min(0, 1)) = 0$ and the pure minimax is $\min(\max(2, 0), \max(0, 1)) = 1$, and $0 < 1$.

### Step 2: support equations

Row's pure actions against $q$ earn $U(T) = 2q$ and $U(B) = 1 - q$. Column's pure actions against $p$ cost (row's payoff) $2p$ for L and $1 - p$ for R.
- Row mixes only if $2q = 1 - q$, i.e. $q = \tfrac13$.
- Column mixes only if $2p = 1 - p$, i.e. $p = \tfrac13$.
At $p = q = \tfrac13$: $U(T) = U(B) = \tfrac23$ and both columns cost $\tfrac23$. Both supports are full, so there are no off-support actions to check, and by the support condition $(p, q) = (\tfrac13, \tfrac13)$ is an equilibrium with value $\tfrac23$.

In the general 2 × 2 formula: row's top-minus-bottom differences are $\alpha = 2 - 0 = 2$ against L and $\beta = 0 - 1 = -1$ against R; column's left-minus-right utility differences (from $B = -A$) are $\gamma = -2 - 0 = -2$ against T and $\delta = 0 - (-1) = 1$ against B. Then $\alpha\beta = -2 < 0$, $\gamma\delta = -2 < 0$, and the interior point is $p = \delta/(\delta - \gamma) = 1/3$, $q = \beta/(\beta - \alpha) = -1/(-3) = 1/3$. Since $\alpha\gamma = -4 < 0$, there are no corner equilibria.

### Step 3: uniqueness by boundary elimination

Every equilibrium has one of these forms, and all but the interior one fail.
- **Row pure.** If $p = 1$, column's best reply is R (cost 0 < 2), so $q = 0$; against R, row's best reply is B (1 > 0), contradicting $p = 1$. If $p = 0$, column's best reply is L (cost 0 < 1), so $q = 1$; against L row prefers T (2 > 0), contradicting $p = 0$.
- **Column pure.** If $q = 1$, row plays T, then column plays R: contradiction. If $q = 0$, row plays B, then column plays L: contradiction.
- **Row mixes strictly, column pure.** Row mixes only if indifferent, which forces $q = \tfrac13$, not pure. Symmetrically for column mixing strictly against a pure row ($p = \tfrac13$).
- **Both mix strictly.** Then both indifference equations hold, so $p = q = \tfrac13$.

So $(\tfrac13, \tfrac13)$ is the **unique** equilibrium and $\tfrac23$ the value.

### Step 4: primal and dual certificates

Row's program: maximize $t$ subject to $t \le (p^{\mathsf T} A)_L = 2p_T$ and $t \le (p^{\mathsf T} A)_R = p_B$. With $p = (\tfrac13, \tfrac23)$ both are $\tfrac23$, so $t = \tfrac23$ is feasible.
Column's program: minimize $w$ subject to $(A q)_T = 2q_L \le w$ and $(A q)_B = q_R \le w$. With $q = (\tfrac13, \tfrac23)$ both are $\tfrac23$, so $w = \tfrac23$ is feasible.
Equal bounds $t = w = \tfrac23$: by week 10 both strategies are optimal and $v(A) = \tfrac23$. The signed split is $t^+ = \tfrac23$, $t^- = 0$.

### Step 5: the convention checks

- **$A$ versus $-A$.** The column player's *utility* is $-A$; her *best reply* minimizes $A$. Using $A$ as the column player's utility makes both players maximize the same payoff. Exercise C1 below finds three equilibria for that game: $(T,L)$, $(B,R)$, and the mixed pair $p=q=\tfrac13$.
- **Order of probabilities.** $(\tfrac13, \tfrac23)$ is $(\Pr(T), \Pr(B))$ and $(\Pr(L), \Pr(R))$. Reversing gives $p = (\tfrac23, \tfrac13)$, against which L costs $\tfrac43$ and R costs $\tfrac13$: column would play R, so it is not an equilibrium.
- **Independence.** The equilibrium is the product law: (T, L) $\tfrac19$, (T, R) $\tfrac29$, (B, L) $\tfrac29$, (B, R) $\tfrac49$; expected payoff $2 \cdot \tfrac19 + 1 \cdot \tfrac49 = \tfrac23$.
- **Both off-support inequalities.** With full supports there are none; at any candidate with a pure player (Step 3) it is an off-support inequality that fails.

## Exercises

**A1.** Verify the four product weights in Step 5 sum to 1.

**A2.** Check feasibility of $(p, t) = ((\tfrac13, \tfrac23), \tfrac23)$ in the split form of row's program.

**B1.** Shift every entry by $-3$: $A' = \begin{pmatrix} -1 & -3 \\ -3 & -2 \end{pmatrix}$. Find the equilibrium, the value, and a certificate. Which variable of the split becomes positive?

**B2.** Use support enumeration (week 11) on the capstone game: test all nine support pairs.

**B3.** For $p = (\tfrac12, \tfrac12)$ and $q = (\tfrac12, \tfrac12)$, give the best feasible bounds and say what they certify.

**C1.** Show that if the column player instead *maximizes* $A$ (common payoff $A$), the profile $(\tfrac13, \tfrac13)$ is still an equilibrium but no longer unique, and the payoffs 2 and 1 at pure equilibria show that "value" has no meaning there.

**C2.** Prove that in every 2 × 2 zero-sum game without a pure saddle point, the equilibrium is unique and fully mixed.

## Solutions

**A1.** $\tfrac19 + \tfrac29 + \tfrac29 + \tfrac49 = \tfrac99 = 1$.

**A2.** Variables $(p_T, p_B, t^+, t^-) = (\tfrac13, \tfrac23, \tfrac23, 0) \ge 0$. Constraints: $t^+ - t^- - 2p_T = \tfrac23 - \tfrac23 = 0 \le 0$; $t^+ - t^- - p_B = \tfrac23 - \tfrac23 = 0 \le 0$; $p_T + p_B = 1$. Objective $t^+ - t^- = \tfrac23$.

**B1.** Adding $-3$ to every entry leaves all differences unchanged, so the indifference equations and the boundary eliminations are the same: unique equilibrium $p = q = \tfrac13$. Value $\tfrac23 - 3 = -\tfrac73$. Certificate: $(p^{\mathsf T} A') = (\tfrac13(-1) + \tfrac23(-3),\ \tfrac13(-3) + \tfrac23(-2)) = (-\tfrac73, -\tfrac73)$, so $t = -\tfrac73$; $A' q = (-\tfrac13 - 2,\ -1 - \tfrac43) = (-\tfrac73, -\tfrac73)$, so $w = -\tfrac73$. Now $t^+ = 0$ and $t^- = \tfrac73$: the negative part carries the value.

**B2.** With $B = -A$:
1. ({T}, {L}): row T best against L (2 > 0); column against T: L has utility $-2$, R has 0, so L is not a best reply. Infeasible.
2. ({T}, {R}): against R row earns 0 from T and 1 from B. Infeasible.
3. ({B}, {L}): against L row earns 0 from B and 2 from T. Infeasible.
4. ({B}, {R}): row B best against R (1 > 0); column against B: L has utility 0, R has $-1$. Infeasible.
5. ({T}, {L, R}): column must be indifferent against T, but $-2 \ne 0$. Infeasible.
6. ({B}, {L, R}): against B, $0 \ne -1$. Infeasible.
7. ({T, B}, {L}): row must be indifferent against L, but $2 \ne 0$. Infeasible.
8. ({T, B}, {R}): against R, $0 \ne 1$. Infeasible.
9. ({T, B}, {L, R}): $x = y = (\tfrac13, \tfrac23)$, $u = \tfrac23$, $v = -\tfrac23$. Feasible.
Exactly one pair is feasible, agreeing with uniqueness.

**B3.** $p^{\mathsf T} A = (1, \tfrac12)$, so the best $t$ is $\tfrac12$; $A q = (1, \tfrac12)$, so the best $w$ is 1. They certify only $\tfrac12 \le v \le 1$; neither strategy is certified optimal (indeed $v = \tfrac23$ and neither is optimal).

**C1.** With common payoff $A$, each player is indifferent at $p = q = \tfrac13$ (row: $2q = 1 - q$; column: $2p = 1 - p$), so it is an equilibrium with payoff $\tfrac23$. But (T, L) (payoff 2) and (B, R) (payoff 1) are also equilibria: no deviation from either helps either player. Three equilibria with three different payoffs: there is no single value.

**C2.** An equilibrium exists by the minimax theorem (week 9). Write the entries $a_{ij}$ with rows T, B and columns L, R. Suppose an equilibrium has row playing T for sure. Column's mixture is supported on the columns minimizing row T, and T is a best reply to it.
- If column plays a single column $j$, then $a_{Tj}$ is the minimum of row T and, since T is a best reply to $j$, the maximum of column $j$: a pure saddle.
- If column mixes strictly, both entries of row T equal its minimum $m$, and T being a best reply means $m \ge q\, a_{BL} + (1 - q)\, a_{BR}$, so some $a_{Bj} \le m$. Then $a_{Tj} = m$ is the minimum of row T and the maximum of column $j$: a pure saddle.

Both contradict the hypothesis; the cases "row plays B" and "column plays a pure column" are symmetric. So both players mix strictly and both indifference equations hold. Row's reads $q\alpha + (1 - q)\beta = 0$ with $\alpha = a_{TL} - a_{BL}$ and $\beta = a_{TR} - a_{BR}$. If $\alpha = \beta$ it forces $\alpha = \beta = 0$: the two rows are equal, and the column minimizing that common row gives a pure saddle. So $\alpha \ne \beta$ and $q = \beta/(\beta - \alpha)$ is the only solution; likewise $p$ is unique. The equilibrium is unique and fully mixed.

## Sources

- Savani and von Stengel (2006), §2, Lemma 1 (support condition); von Stengel, arXiv:2205.11196v6, §2, Theorems 1–2 (certificates and value); Roughgarden, CS261 Lecture 10, §1.4.
- Osborne and Rubinstein (1994), §2.5 and §3.1.

## Library pointers

- [Classification of Nash equilibria of 2 × 2 games](../bimatrix-games-and-the-lemke-howson-algorithm/equilibria-of-two-by-two-games.md), [probability of the first action](../bimatrix-games-and-the-lemke-howson-algorithm/first-prob-equiv.md), [the signed split](../von-neumann-s-minimax-theorem/split-lift.md), [optimal strategies form a mixed Nash equilibrium](../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/matrix-game-is-mixed-nash-of-optimal.md).
- Lean names: [`MathlibExt.GameTheory.TwoByTwo.isBimatrixNash_iff_of_crossing`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/TwoByTwo.lean#L234) (the interior point $(\delta/(\delta - \gamma), \beta/(\beta - \alpha))$ and, only when $\alpha\gamma > 0$, two corners), `MathlibExt.GameTheory.TwoByTwo.firstProbEquiv`, `MathlibExt.GameTheory.ZeroSumLP.splitLift`, [`MathlibExt.GameTheory.ZeroSumLP.isRowLPFeasible_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L467), [`MathlibExt.GameTheory.ZeroSumLP.isColLPFeasible_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L528).
- The open computational question behind this unit: [frontier: exact equilibria of rational bimatrix games](frontier-exact-equilibria-of-rational-bimatrix-games.md).

- [`no_pure_saddle`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L91), [`indifference_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L73), [`isBimatrixNash_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L61), [`existsUnique_isBimatrixNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L98), [`bilinPayoff_mix_mix`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L86), [`isRowLPOptimal_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L127), [`isColLPOptimal_splitLift`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L133), [`matrixGameValue_payoff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/DiagonalTwoOneGame.lean#L139).

- [`capstoneShifted_certificate`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L480), [`capstone_optimal_iff_shifted`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L499), [`capstone_shift_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L507).
