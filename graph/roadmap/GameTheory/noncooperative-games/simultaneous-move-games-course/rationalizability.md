# Week 4: Rationalizability

Before asking players to agree on an equilibrium, ask a weaker question: which actions can a player justify as a best reply to *some* belief about the others, where those others' actions are themselves justifiable? This unit answers it and connects it exactly to iterated strict deletion.

## Learning objectives

After this unit you can:

1. define beliefs as probability distributions over opponents' joint profiles, best replies to beliefs, and self-justifying families;
2. state and use the lemma: an action is never a best reply to any belief iff some mixture of one's own actions strictly dominates it;
3. prove that terminal strict deletion from the full game ends exactly at the greatest self-justifying family, so all terminal schedules agree;
4. explain why correlated and independent beliefs give the same answer for two players and can differ for three.

## Prerequisites

- Weeks 2–3: strict dominance by mixtures in restricted games; deletion schedules; Theorem 1 of week 3.
- Exercise B3 only: the support condition of week 6 (a forward reference; nothing in week 6 depends on this unit).
- The minimax theorem of week 9, used in the proof of the lemma. The lemma is stated and used here and proved in week 9; nothing in weeks 5–9 uses this unit.

## Lesson

### Beliefs and best replies to beliefs

A **belief** of player $i$ on a set $Y_{-i}$ of opponent profiles is a probability distribution $\mu$ on $Y_{-i}$. It is a joint distribution: it may correlate the opponents' actions. Action $a \in A_i$ is a **best reply to $\mu$** if $\sum_{s_{-i}} \mu(s_{-i})\, u_i(a, s_{-i}) \ge \sum_{s_{-i}} \mu(s_{-i})\, u_i(b, s_{-i})$ for every $b \in A_i$. Note that $b$ ranges over *all* of player $i$'s original actions.

A family $Z = (Z_i)$ of nonempty sets $Z_i \subseteq A_i$ is **self-justifying** if for every player $i$ every $a \in Z_i$ is a best reply to some belief on $Z_{-i}$. The coordinatewise union of any nonempty collection of self-justifying families is self-justifying, since a belief on $Z_{-i}$ is also a belief on any larger set. So as soon as one self-justifying family exists, there is a **greatest self-justifying family** $Z^\ast$, the union of all of them; its members are the **rationalizable** actions (Osborne and Rubinstein, Definition 55.1, which allows correlated beliefs). The theorem below shows that one exists, namely the end game of strict deletion.

Rationalizability is defined through beliefs; that it coincides with survival of deletion is a theorem, not a definition.

### The dominance–belief lemma

**Lemma (Osborne and Rubinstein, Lemma 60.1).** Let $X$ be a restricted game and $a \in X_i$. Then $a$ is a best reply, among $X_i$, to some belief on $X_{-i}$ if and only if no mixture supported on $X_i$ strictly dominates $a$ on $X_{-i}$.

*Proof of "only if".* If $q$, supported on $X_i$, strictly dominates $a$ on $X_{-i}$, average over any belief $\mu$ on $X_{-i}$: $\sum_b q(b)\, U(b) > U(a)$ where $U(c) = \sum_{s_{-i}} \mu(s_{-i}) u_i(c, s_{-i})$. Some $b \in X_i$ in the support of $q$ has $U(b) > U(a)$, so $a$ is not a best reply among $X_i$ to $\mu$.

*Proof of "if".* This is a minimax argument, given in week 9. ∎

### Strict deletion computes rationalizability

**Theorem.** Let $E$ be the end game of any terminal strict deletion schedule from the full game. Then every self-justifying family is contained in $E$, and $E$ is itself self-justifying. Hence the greatest self-justifying family $Z^\ast$ exists, is nonempty, and equals $E$; in particular all terminal schedules end at the same game.

*Proof.* (a) Every self-justifying family $Z$ satisfies $Z \subseteq E$. We show by induction that no step of the schedule removes an action of $Z$. Suppose all of $Z$ survives in the current game $X$, and let $a \in Z_i$. It is a best reply among all of $A_i$, so in particular among $X_i$, to a belief $\mu$ on $Z_{-i} \subseteq X_{-i}$. By "only if" in the lemma, no mixture on $X_i$ strictly dominates $a$ on $X_{-i}$, so $a$ is not removed.

(b) $E$ is self-justifying. Every $E_i$ is nonempty by Theorem 1 of week 3. Let $a \in E_i$. Since $E$ is terminal, $a$ is not strictly dominated in $E$, so by the lemma it is a best reply *among $E_i$* to some belief $\mu$ on $E_{-i}$. We must upgrade this to a best reply among all of $A_i$. Write $U(c) = \sum_{s_{-i}} \mu(s_{-i}) u_i(c, s_{-i})$ and let $b^\ast$ be any maximizer of $U$ over $A_i$. Suppose $b^\ast$ was removed at some step. It was then strictly dominated by a mixture $r$ against a set of opponent profiles containing $E_{-i}$, which contains the support of $\mu$; averaging over $\mu$ gives $\sum_c r(c)\, U(c) > U(b^\ast)$, so some $c$ has $U(c) > U(b^\ast)$, contradicting maximality. So every maximizer of $U$ over $A_i$ survives to $E_i$, and since $a$ is best among $E_i$, $U(a) \ge U(b^\ast) = \max_{A_i} U$: $a$ is a best reply among all of $A_i$.

By (b) a self-justifying family exists, so $Z^\ast$ exists; by (b) again $E \subseteq Z^\ast$, and by (a) $Z^\ast \subseteq E$. ∎

**Corollary (dominators may be taken among survivors).** Let $X$ be reached from the full game by strict deletion steps in arbitrary batches, $a \in X_i$, and $q$ any mixture on $A_i$ that strictly dominates $a$ on $X_{-i}$. Then some mixture supported on $X_i$ strictly dominates $a$ on $X_{-i}$.

*Proof.* For every belief $\mu$ on $X_{-i}$, some action of $A_i$ earns more than $a$ against $\mu$, and the argument in (b) shows that the maximum over $A_i$ is attained in $X_i$. So $a$ is not a best reply among $X_i$ to any belief on $X_{-i}$, and the lemma, applied in $X$, gives a dominator supported on $X_i$. ∎

### Correlated versus independent beliefs

For two players, the opponents' joint profile is just the other player's action, so a belief is a mixed strategy of the opponent: correlated and independent beliefs coincide. With three or more players they differ (exercise C1): an action can be a best reply to a correlated belief but not to any product belief. This course follows Osborne and Rubinstein in allowing correlated beliefs, which is exactly what makes the lemma, and hence the theorem, true.

## Worked example

In week 2's game, row's utilities are T: (3, 0), M: (0, 3), B: (c, c). Against the belief "L with probability $p$" the three actions earn $3p$, $3 - 3p$ and $c$. B is a best reply to some belief iff $c \ge \min_p \max(3p, 3 - 3p) = \tfrac32$, attained at $p = \tfrac12$. So B is never a best reply iff $c < \tfrac32$, which is exactly when week 2 found a dominating mixture, as the lemma predicts.

## Exercises

**A1.** In the worked example with $c = 2$, find all beliefs $p$ to which B is a best reply.

**A2.** In the prisoner's dilemma of week 1, compute the rationalizable actions.

**B1.** In week 3, exercise B1, compute the rationalizable actions by the theorem, and check directly that the surviving profile is a self-justifying family.

**B2.** Show that in a game where every player has a strictly dominant action, the greatest self-justifying family is the single profile of dominant actions.

**B3.** Let $\sigma$ be a mixed Nash equilibrium. Show that the supports $Z_i = \{a : \sigma_i(a) > 0\}$ form a self-justifying family. Conclude that every action played with positive probability in some mixed equilibrium is rationalizable and survives every strict deletion schedule.

**C1.** Three players. Player 1 chooses U or D, player 2 chooses L or R, and both get 0 always. Player 3 chooses among $M_1, M_2, M_3, M_4$ with utilities, at (U, L), (U, R), (D, L), (D, R):
$M_1$: (8, 0, 0, 0); $M_2$: (4, 0, 0, 4); $M_3$: (0, 0, 0, 8); $M_4$: (3, 3, 3, 3).
Show that $M_2$ is a best reply to a correlated belief, but not to any belief under which players 1 and 2 choose independently. Is $M_2$ rationalizable?

**C2.** Show that the union of two self-justifying families is self-justifying.

## Solutions

**A1.** Need $2 \ge 3p$ and $2 \ge 3 - 3p$, i.e. $\tfrac13 \le p \le \tfrac23$.

**A2.** C is strictly dominated by D for both players, so deletion removes C for both in one simultaneous round and stops at $\{D\} \times \{D\}$. By the theorem, D is the only rationalizable action for each player.

**B1.** Deletion ended at $\{r_2\} \times \{R\}$. Self-justifying check: $r_2$ is a best reply among all three rows to the belief "R for sure": rows earn 0, 4, 1 and 4 is the maximum. R is a best reply among both columns to "row 2 for sure": L earns 1, R earns 2. So $\{r_2\} \times \{R\}$ is self-justifying, and by the theorem it is the greatest.

**B2.** Each non-dominant action is strictly dominated by the dominant one (week 2, A2), so the first simultaneous round leaves the profile of dominant actions, which is terminal since each player has one action. The theorem gives $Z^\ast$ = that profile.

**B3.** Take as player $i$'s belief the product $\mu(s_{-i}) = \prod_{j \ne i} \sigma_j(s_j)$. It is supported on $Z_{-i}$, since a profile with $\mu(s_{-i}) > 0$ has $\sigma_j(s_j) > 0$ for every $j \ne i$. The expected payoff of $a$ against $\mu$ is $U_i(a, \sigma_{-i})$, so by the support condition (week 6) every $a \in Z_i$ is a best reply among all of $A_i$ to $\mu$. So $Z$ is self-justifying, hence contained in $Z^\ast$, and by part (a) of the theorem no strict deletion step removes any of its actions.

**C1.** Correlated belief: probability $\tfrac12$ on (U, L) and $\tfrac12$ on (D, R). Then $M_1$ earns $4$, $M_2$ earns $\tfrac12 \cdot 4 + \tfrac12 \cdot 4 = 4$, $M_3$ earns 4 and $M_4$ earns 3. So $M_2$ is a best reply (tied).
Independent beliefs: let $\Pr(U) = x$, $\Pr(L) = y$. Then $M_1 = 8xy$, $M_3 = 8(1 - x)(1 - y)$ and $M_2 = 4xy + 4(1 - x)(1 - y) = \tfrac12(M_1 + M_3)$. For $M_2$ to be best we need $M_2 \ge \max(M_1, M_3)$, which forces $M_1 = M_3 = M_2$, i.e. $xy = (1 - x)(1 - y)$, i.e. $x + y = 1$. Then $M_2 = 8x(1 - x) \le 8 \cdot \tfrac14 = 2 < 3 = M_4$. So $M_2$ is never a best reply to an independent belief.
Rationalizable: players 1 and 2 are indifferent, so all their actions are best replies to everything; take $Z_1 = \{U, D\}$, $Z_2 = \{L, R\}$, $Z_3 = \{M_2\}$. Each action of $Z_3$ is a best reply to a (correlated) belief on $Z_1 \times Z_2$, and the others' actions are best replies to any belief. So $M_2$ is rationalizable in the correlated sense, and by the lemma it is not strictly dominated by any mixture.

**C2.** If $a \in Z_i \cup Z'_i$, say $a \in Z_i$, it is a best reply to a belief on $Z_{-i} \subseteq (Z \cup Z')_{-i}$, which is also a belief on the larger set.

## Sources

- David G. Pearce, “Rationalizable Strategic Behavior and the Problem of Perfection,” *Econometrica* 52 (1984), 1029–1050. Osborne and Rubinstein credit the belief–dominance lemma to Pearce in their chapter 4 notes (p. 64).
- Osborne and Rubinstein (1994), §4.1, Definition 55.1 (rationalizability, with correlated beliefs); §4.2, Lemma 60.1 and Proposition 61.2.
- Yildiz, MIT 14.12 (2012), for rationalizability before equilibrium in the course sequence.

## Library pointers

- [Iterated deletion of strictly dominated strategies](../nash-s-theorem/dominance-and-iterated-deletion/iterated-deletion-of-strictly-dominated-strategies.md).
- [Strict, weak and ε-strict dominance by mixed strategies](../nash-s-theorem/dominance-and-iterated-deletion/strict-weak-and-strict-dominance-by-mixed-strategies.md).
- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/README.md), used for the lemma.

- [`threshold_neverBestReply_iff_dominated`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/BeliefsAndBestReplies.lean#L98), [`three_isBestReply_corrBelief`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/BeliefsAndBestReplies.lean#L140), [`three_not_isBestReply_productDist`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExtTest/GameTheory/StrategicFormExercises/BeliefsAndBestReplies.lean#L148).

- [`exists_isBestResponseToBelief_univ_iff_not_exists_isStrictlyDominatedByMixed`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/BestReplyAlternative.lean#L371), [`isBestResponseToBelief_single_iff`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/BestReplyAlternative.lean#L283).

- [`rationalizableSet_eq_gfp`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L298), [`neverBestReplyIter_eq_rationalizableSet`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L372), [`eq_rationalizableSet_of_isStrictDeletionTerminal`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L702), [`isBestResponseToBelief_of_reflTransGen`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/FiniteRationalizability.lean#L637).

- Nash support survives deletion: [`pureExpectedPayoff_eq_beliefPayoff`](https://github.com/facebookresearch/atlas-lean/blob/88b62482ddcabee8f7d1ec25dc281a132b30bb32/MathlibExt/GameTheory/MixedNashRationalizability.lean#L70), [`isSelfJustifying_mixedSupport_of_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/88b62482ddcabee8f7d1ec25dc281a132b30bb32/MathlibExt/GameTheory/MixedNashRationalizability.lean#L118), [`mixedSupport_le_rationalizableSet_of_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/88b62482ddcabee8f7d1ec25dc281a132b30bb32/MathlibExt/GameTheory/MixedNashRationalizability.lean#L130), [`mem_of_reflTransGen_of_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/88b62482ddcabee8f7d1ec25dc281a132b30bb32/MathlibExt/GameTheory/MixedNashRationalizability.lean#L138).
