# Week 9: Two-player zero-sum games and the minimax theorem

In a zero-sum game one player's gain is the other's loss, so the game is a single matrix $A$: the row player receives $p^{\mathsf T} A q$ and the column player pays it. This unit proves von Neumann's minimax theorem, draws out the saddle-point inequalities and the uniqueness of the value, contrasts general-sum games, and then returns to complete the proofs of weeks 3 and 4.

## Learning objectives

After this unit you can:

1. state the minimax theorem for every real $m \times n$ matrix with $m, n \ge 1$, with both optima attained;
2. state the saddle-point inequalities and prove that the value is unique even when optimal strategies are not;
3. solve small zero-sum games and explain how a constant shift changes the value and not the strategies;
4. explain why minimizing the other player’s payoff is not the general-sum equilibrium criterion and why equilibrium payoffs can differ;
5. prove the dominance–belief lemma of week 4 from the minimax theorem.

## Prerequisites

- Week 6: the support condition; week 7: Nash's theorem.
- Week 4 for the final section.

## Lesson

### The matrix game

Let $A$ be a real $m \times n$ matrix, $m, n \ge 1$. Row picks $p \in \Delta_m$, column picks $q \in \Delta_n$, row receives $p^{\mathsf T} A q$ and column receives $-p^{\mathsf T} A q$. **Row maximizes, column minimizes** the same number; column's utility is row's cost.

The row player can guarantee $\min_q p^{\mathsf T} A q$ by playing $p$; the best guarantee is the **maximin** $\underline v = \max_p \min_q p^{\mathsf T} A q$. Symmetrically column can hold row to the **minimax** $\overline v = \min_q \max_p p^{\mathsf T} A q$. Both are attained: the inner optimum over a simplex of a linear function is attained at a vertex, giving a continuous function on a compact set.

**Easy inequality.** $\underline v \le \overline v$: for any $p, q$, $\min_{q'} p^{\mathsf T} A q' \le p^{\mathsf T} A q \le \max_{p'} p'^{\mathsf T} A q$; maximize the left over $p$ and minimize the right over $q$.

### The minimax theorem

**Theorem (von Neumann).** For every real $m \times n$ matrix with $m, n \ge 1$, $\max_p \min_q p^{\mathsf T} A q = \min_q \max_p p^{\mathsf T} A q$. The common number is the **value** $v(A)$.

*Proof from Nash's theorem.* The zero-sum game has finitely many players and nonempty finite action sets, so it has a mixed equilibrium $(p^\ast, q^\ast)$ (week 7). Equilibrium for row: $p^{\mathsf T} A q^\ast \le p^{\ast\mathsf T} A q^\ast$ for all $p$. Equilibrium for column, whose utility is $-p^{\mathsf T} A q$: $p^{\ast\mathsf T} A q^\ast \le p^{\ast\mathsf T} A q$ for all $q$. Hence
$\overline v \le \max_p p^{\mathsf T} A q^\ast = p^{\ast\mathsf T} A q^\ast = \min_q p^{\ast\mathsf T} A q \le \underline v$,
and with the easy inequality all are equal. ∎ Week 10 gives a second proof by linear programming duality (von Stengel, §2, Theorem 2).

### Saddle points and uniqueness of the value

A pair $(p^\ast, q^\ast)$ is a **saddle point** if for all $p, q$

$$p^{\mathsf T} A q^\ast \le p^{\ast\mathsf T} A q^\ast \le p^{\ast\mathsf T} A q.$$

These are exactly the mixed Nash equilibria of the zero-sum game, and the proof above shows that at any saddle point $p^{\ast\mathsf T} A q^\ast = v(A)$, $p^\ast$ attains the maximin and $q^\ast$ the minimax. Conversely, if $p^\ast$ attains the maximin and $q^\ast$ the minimax, then $v \le p^{\ast\mathsf T} A q^\ast \le v$ and the saddle inequalities follow.

**The value is unique; optimal strategies need not be.** Every saddle point has payoff $v(A)$, a number defined without reference to any particular strategy. Saddle points are interchangeable: if $(p_1, q_1)$ and $(p_2, q_2)$ are saddle points, so is $(p_1, q_2)$. But there can be many of them (exercise B2).

### Contrast: general-sum games

In a general-sum game, minimizing the other player's payoff need not maximize your own. Different equilibria can also give the same player different payoffs. The week 6 coordination game has equilibrium payoffs (2, 1), (1, 2) and $(\tfrac23, \tfrac23)$.

### Completing week 4: the dominance–belief lemma

**Lemma (Osborne and Rubinstein, Lemma 60.1).** In a restricted game $X$, if $a \in X_i$ is not a best reply among $X_i$ to any belief on $X_{-i}$, then some mixture supported on $X_i$ strictly dominates $a$ on $X_{-i}$.

*Proof.* Build a matrix game: rows are the actions $b \in X_i$, columns are the opponent profiles $s_{-i} \in X_{-i}$ (finitely many, at least one), and the entry is $D(b, s_{-i}) = u_i(b, s_{-i}) - u_i(a, s_{-i})$. A column mixture is exactly a belief $\mu$ on $X_{-i}$. For each $\mu$, $a$ is not a best reply, so $\max_b \sum_{s_{-i}} \mu(s_{-i}) D(b, s_{-i}) > 0$. This maximum is continuous in $\mu$ on the compact simplex, so its minimum over $\mu$ is attained and positive: $\overline v > 0$. By the minimax theorem $\underline v = \max_q \min_{s_{-i}} \sum_b q(b) D(b, s_{-i}) > 0$; the inner minimum over column mixtures is attained at a pure column. For a maximizing $q$, $u_i(q, s_{-i}) - u_i(a, s_{-i}) > 0$ for every $s_{-i} \in X_{-i}$. ∎

With this, the theorem of week 4 and Theorem 2 of week 3 are proved.

## Worked example

$A = (3 \ \ -1)$: row has one action, column chooses between two and minimizes. Row's only strategy guarantees $\min(3, -1) = -1$. Column plays the second column: $q^\ast = (0, 1)$, and row can do no better than $-1$. So $v = -1$, $p^\ast = (1)$, $q^\ast = (0, 1)$. Saddle check: row has no alternative; column's alternatives give $3 \ge -1$.

## Exercises

**A1.** Find the value and optimal strategies of $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ (matching pennies).

**A2.** Show that adding the constant $c$ to every entry of $A$ adds $c$ to the value and leaves the sets of optimal strategies unchanged.

**B1.** Solve $\begin{pmatrix} 4 & 1 \\ 2 & 3 \end{pmatrix}$ and certify the answer with the saddle inequalities at pure columns and rows.

**B2.** For $A = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, find all optimal strategies of both players and the value.

**B3.** In the week 6 coordination game, show that there is no number that is every equilibrium's payoff to the row player, and that the column player choosing to minimize row's payoff does not give an equilibrium.

**C1.** Prove that saddle points are interchangeable.

**C2.** In the proof of the lemma, where exactly is $X_{-i} \neq \emptyset$ used, and where is the restriction of the dominator's support to $X_i$ obtained?

## Solutions

**A1.** By symmetry try $p = q = (\tfrac12, \tfrac12)$. Against $q$ each row earns 0; against $p$ each column costs 0. So $p^{\mathsf T} A q' = 0$ and $p'^{\mathsf T} A q = 0$ for all $p', q'$: a saddle point, $v = 0$. It is the unique pair (week 7).

**A2.** $p^{\mathsf T}(A + cJ)q = p^{\mathsf T} A q + c$ because $p^{\mathsf T} J q = (\sum p_i)(\sum q_j) = 1$, where $J$ is the all-ones matrix. Every guarantee shifts by $c$, so maximin, minimax and value shift by $c$ and the maximizers and minimizers are the same.

**B1.** No pure saddle: row maxima per column are 4 (column 1) and 3 (column 2), so pure minimax is 3; row minima are 1 and 2, so pure maximin is 2. Mix: $p = \Pr(\text{row 1})$ makes column indifferent: $4p + 2(1 - p) = p + 3(1 - p)$, so $2p + 2 = 3 - 2p$, $p = \tfrac14$, giving $\tfrac52$. $q = \Pr(\text{column 1})$ makes row indifferent: $4q + (1 - q) = 2q + 3(1 - q)$, so $3q + 1 = 3 - q$, $q = \tfrac12$, giving $\tfrac52$. Certificate: against $q = (\tfrac12, \tfrac12)$ rows earn $\tfrac52, \tfrac52 \le \tfrac52$; against $p = (\tfrac14, \tfrac34)$ columns cost $\tfrac52, \tfrac52 \ge \tfrac52$. Value $\tfrac52$.

**B2.** Column 2 gives 0 in every row and column 1 gives 1, so column's unique optimal strategy is $q = (0, 1)$, and the value is 0. Against $q$ every row strategy earns 0, and every $p$ guarantees $\min(1, 0) = 0$: every $p \in \Delta_2$ is optimal. The value is unique, the row player's optimal strategies are not.

**B3.** The three equilibria have $(p,q)=(1,1),(0,0),(\tfrac23,\tfrac13)$ and row payoffs $2,1,\tfrac23$. None has column minimizing row's payoff. Against $p=1$ the minimizing column is R; against $p=0$ it is L. Against $p=\tfrac23$, row earns $2pq+(1-p)(1-q)=\tfrac13+q$, minimized at $q=0$, not $\tfrac13$. More sharply, treating row's matrix as zero-sum gives the saddle $p=q=\tfrac13$: $2p=1-p$ and $2q=1-q$. But against that $p$, column's *actual* utilities are $\tfrac13$ from L and $\tfrac43$ from R. Mixing is not a best reply.

**C1.** From the saddle inequalities, $p_1^{\mathsf T} A q_2 \le p_2^{\mathsf T} A q_2 = v$ (row's inequality at $(p_2, q_2)$) and $p_1^{\mathsf T} A q_2 \ge p_1^{\mathsf T} A q_1 = v$ (column's at $(p_1, q_1)$), so $p_1^{\mathsf T} A q_2 = v$. Then for all $p$: $p^{\mathsf T} A q_2 \le v = p_1^{\mathsf T} A q_2$, and for all $q$: $p_1^{\mathsf T} A q \ge v = p_1^{\mathsf T} A q_2$.

**C2.** $X_{-i} \ne \emptyset$ is needed for the matrix to have at least one column, so that the minimax theorem applies and the simplex of beliefs is nonempty. The support restriction is automatic: the rows of the auxiliary matrix are exactly the actions of $X_i$, so the optimal row mixture is supported on $X_i$.

## Sources

- Bernhard von Stengel, "Zero-Sum Games and Linear Programming Duality", arXiv:2205.11196v6, §2, Theorem 2 and displays (4)–(9) (minimax theorem, saddle inequalities, value).
- Osborne and Rubinstein (1994), §2.5 (strictly competitive games) and, for the lemma, §4.2, Lemma 60.1.

## Library pointers

- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/README.md): [saddle point of a matrix game](../von-neumann-s-minimax-theorem/matrix-game-exists-is-saddle-point-on.md), [minimax equality](../von-neumann-s-minimax-theorem/matrix-game-minimax.md), [value](../von-neumann-s-minimax-theorem/matrix-game-value.md), [optimal strategies form a mixed Nash equilibrium](../von-neumann-s-minimax-theorem/optimal-strategies-of-a-zero-sum-matrix-game-for/matrix-game-is-mixed-nash-of-optimal.md), [optimal strategy sets are convex](../von-neumann-s-minimax-theorem/optimal-strategy-sets-of-a-matrix-game/optimal-strategy-sets-are-convex-polytopes.md).
- Lean names: `matrixGame_exists_isSaddlePointOn` and `matrixGame_minimax` (both for `Fin m` by `Fin n` matrices with `0 < m` and `0 < n`), `MathlibExt.GameTheory.ZeroSumOptimal.matrixGame_isMixedNash_of_optimal`. Mathlib's general saddle-point theorem `Sion.exists_isSaddlePointOn` needs compactness, convexity and semicontinuity hypotheses that the finite case satisfies.

- [`matrixGame_exists_isSaddlePointOn`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/ZeroSumMinimax.lean#L71), [`matrixGame_minimax`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/ZeroSumMinimax.lean#L120).

- [`matrixGameValue_oneRow`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L107), [`isMinimaxStrategy_oneRow_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L121), [`oneRow_zeroSumPair_not_isBimatrixNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/MatrixCertificateExercises.lean#L174).

- [`matrixGameValue_add_const`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L905), [`isMaximinStrategy_add_const_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L918), [`isMinimaxStrategy_add_const_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ZeroSumLP.lean#L926).

- [`isBimatrixNash_add_const_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/LemkeHowson.lean#L1185).
