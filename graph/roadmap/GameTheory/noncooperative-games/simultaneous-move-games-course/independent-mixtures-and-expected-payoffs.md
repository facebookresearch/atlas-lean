# Week 5: Independent mixtures and expected payoffs

A mixed strategy lets a player randomize. When several players randomize independently, the profile becomes random, with a probability for every cell of the table. This unit builds that distribution, computes expected payoffs, and proves the linearity in one player's mixture that everything after this unit uses.

## Learning objectives

After this unit you can:

1. define the simplex of mixed strategies of each player and the product weight of a mixed profile on pure profiles;
2. prove that the product weights sum to 1, and that expected payoffs at point masses are table entries;
3. prove that a player's expected payoff is linear in that player's own mixture, with the pure actions' payoffs as coefficients;
4. distinguish a product distribution from a general joint distribution with the same marginals.

## Prerequisites

- Week 1: finite games and pure profiles.
- Finite sums, the distributive law for finite products of finite sums.

## Lesson

### Mixed strategies and product weights

A **mixed strategy** of player $i$ is a vector $\sigma_i = (\sigma_i(a))_{a \in A_i}$ with $\sigma_i(a) \ge 0$ and $\sum_a \sigma_i(a) = 1$; the set of them is the simplex $\Delta(A_i)$. It is nonempty exactly because $A_i$ is nonempty: on an empty set every vector sums to 0. The **point mass** $\delta_a$ puts weight 1 on $a$.

A **mixed profile** $\sigma = (\sigma_i)_{i \in N}$ makes the players choose independently. The probability of the pure profile $s$ is the **product weight**

$$P_\sigma(s) = \prod_{i \in N} \sigma_i(s_i).$$

**Normalization.** $\sum_s P_\sigma(s) = \prod_i \sum_{a \in A_i} \sigma_i(a) = 1$, by expanding the product of sums (distributivity over finite index sets). Each weight is a product of nonnegative numbers, so $P_\sigma$ is a probability distribution on pure profiles.

The **expected payoff** of player $i$ is $U_i(\sigma) = \sum_s P_\sigma(s)\, u_i(s)$.

**Point masses.** If $\sigma_j = \delta_{s_j}$ for all $j$, then $P_\sigma(t) = 1$ if $t = s$ and 0 otherwise, so $U_i(\sigma) = u_i(s)$: pure profiles are the special case of point masses.

**Negation.** $U_i$ is linear in the payoff function, so the expected payoff computed from $-u$ is $-U_i(\sigma)$. In particular expected costs are minus expected utilities.

**As a product measure.** Each $\sigma_i$ is a probability measure on the finite set $A_i$ (every subset measurable), and $P_\sigma$ is the product measure on the finite set of profiles: the measure of a single profile is the product of the players' point probabilities. On a finite set the integral of $u_i$ is exactly the weighted sum above. Nothing beyond finite sums is needed here; in particular no continuous type spaces or measure-theoretic integration on infinite sets.

### Linearity in one's own mixture

For an action $a \in A_i$ write $U_i(a, \sigma_{-i})$ for the expected payoff when $i$ plays $a$ for sure and the others play $\sigma_{-i}$.

**Theorem.** For every mixed profile $\sigma$, player $i$ and mixture $\tau \in \Delta(A_i)$,

$$U_i(\tau, \sigma_{-i}) = \sum_{a \in A_i} \tau(a)\, U_i(a, \sigma_{-i}).$$

*Proof.* Split each pure profile as $s = (a, s_{-i})$. Then $P_{(\tau, \sigma_{-i})}(s) = \tau(a) \prod_{j \ne i} \sigma_j(s_j)$, so
$U_i(\tau, \sigma_{-i}) = \sum_a \tau(a) \sum_{s_{-i}} \prod_{j \ne i} \sigma_j(s_j)\, u_i(a, s_{-i})$, and the inner sum is $U_i(a, \sigma_{-i})$. ∎

Consequences: $U_i(\tau, \sigma_{-i})$ is a weighted average of the numbers $U_i(a, \sigma_{-i})$, so it is at most their maximum, and it equals that maximum iff $\tau$ puts weight only on actions attaining it. This is the engine of week 6.

### Product versus joint distributions

A general **joint distribution** on profiles is any probability vector $\psi$ on $\prod_i A_i$. Its **marginal** for player $i$ is $\psi_i(a) = \sum_{s : s_i = a} \psi(s)$. Every product weight is a joint distribution whose marginals are the $\sigma_i$, but most joint distributions are not products of their marginals. Joint distributions return in week 8 as recommendation laws; here they show what independence adds.

## Worked example

Row's utility is $\begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ (rows T, B; columns L, R). Let $\Pr(T) = p = \tfrac14$ and $\Pr(L) = q = \tfrac23$, independently.

| cell | weight | row utility |
| --- | --- | --- |
| (T, L) | $\tfrac14 \cdot \tfrac23 = \tfrac16$ | 2 |
| (T, R) | $\tfrac14 \cdot \tfrac13 = \tfrac1{12}$ | 0 |
| (B, L) | $\tfrac34 \cdot \tfrac23 = \tfrac12$ | 0 |
| (B, R) | $\tfrac34 \cdot \tfrac13 = \tfrac14$ | 1 |

The weights sum to $\tfrac2{12} + \tfrac1{12} + \tfrac6{12} + \tfrac3{12} = 1$. The expected payoff is $2 \cdot \tfrac16 + 1 \cdot \tfrac14 = \tfrac7{12}$.
By linearity: $U(T, q) = 2q = \tfrac43$ and $U(B, q) = 1 - q = \tfrac13$, so $U = \tfrac14 \cdot \tfrac43 + \tfrac34 \cdot \tfrac13 = \tfrac13 + \tfrac14 = \tfrac7{12}$, the same.

## Exercises

**A1.** In the worked example, compute the expected payoff for $p = q = \tfrac13$.

**A2.** Show that a player with a single action has exactly one mixed strategy.

**B1.** In the prisoner's dilemma (week 1), let $\Pr(\text{row plays C}) = \tfrac14$ and $\Pr(\text{column plays C}) = \tfrac23$, independently. Compute both expected payoffs cell by cell, then check the row player's by linearity.

**B2.** Let $\psi$ put probability $\tfrac12$ on (T, L) and $\tfrac12$ on (B, R). Compute its marginals and the product of its marginals, and compare the weight of (T, L).

**C1.** Prove that a joint distribution $\psi$ on a two-player game is a product distribution iff $\psi(s) = \psi_1(s_1)\psi_2(s_2)$ for every $s$, and that for 2 × 2 games this is equivalent to $\psi(T,L)\psi(B,R) = \psi(T,R)\psi(B,L)$.

**C2.** Show that there is no mixed strategy on an empty action set, and explain which step of the normalization proof fails.

## Solutions

**A1.** Cells: (T, L) $\tfrac19$, (T, R) $\tfrac29$, (B, L) $\tfrac29$, (B, R) $\tfrac49$. Expected payoff $2 \cdot \tfrac19 + 1 \cdot \tfrac49 = \tfrac69 = \tfrac23$. By linearity $U(T) = \tfrac23$, $U(B) = \tfrac23$, and the average is $\tfrac23$.

**A2.** With $A_i = \{x\}$ the conditions are $\sigma_i(x) \ge 0$ and $\sigma_i(x) = 1$, so $\sigma_i = \delta_x$.

**B1.** Weights: (C, C) $\tfrac14 \cdot \tfrac23 = \tfrac16$, (C, D) $\tfrac14 \cdot \tfrac13 = \tfrac1{12}$, (D, C) $\tfrac34 \cdot \tfrac23 = \tfrac12$, (D, D) $\tfrac34 \cdot \tfrac13 = \tfrac14$. Row: $3 \cdot \tfrac16 + 0 \cdot \tfrac1{12} + 4 \cdot \tfrac12 + 1 \cdot \tfrac14 = \tfrac12 + 2 + \tfrac14 = \tfrac{11}4$. Column: $3 \cdot \tfrac16 + 4 \cdot \tfrac1{12} + 0 \cdot \tfrac12 + 1 \cdot \tfrac14 = \tfrac12 + \tfrac13 + \tfrac14 = \tfrac{13}{12}$. Linearity for row: $U(C) = 3 \cdot \tfrac23 + 0 \cdot \tfrac13 = 2$, $U(D) = 4 \cdot \tfrac23 + 1 \cdot \tfrac13 = 3$, and $\tfrac14 \cdot 2 + \tfrac34 \cdot 3 = \tfrac12 + \tfrac94 = \tfrac{11}4$.

**B2.** Marginals: $\psi_1(T) = \tfrac12$, $\psi_2(L) = \tfrac12$. The product of the marginals gives (T, L) weight $\tfrac14$, but $\psi(T, L) = \tfrac12$. So $\psi$ has the same marginals as the independent fair mix yet is not that product.

**C1.** The first statement is the definition (a product distribution is determined by its marginals, since the marginals of $\sigma_1 \otimes \sigma_2$ are $\sigma_1, \sigma_2$). For 2 × 2, if $\psi$ is a product then $\psi(T,L)\psi(B,R) = \sigma_1(T)\sigma_2(L)\sigma_1(B)\sigma_2(R) = \psi(T,R)\psi(B,L)$. Conversely write $a = \psi(T,L)$, $b = \psi(T,R)$, $c = \psi(B,L)$, $d = \psi(B,R)$ with $ad = bc$ and $a + b + c + d = 1$. Then $\psi_1(T)\psi_2(L) = (a + b)(a + c) = a^2 + ab + ac + bc = a(a + b + c + d) = a$, and the other three cells follow the same way.

**C2.** A mixed strategy needs $\sum_{a \in \emptyset} \sigma(a) = 1$, but an empty sum is 0. In the normalization proof the factor $\sum_{a \in A_i} \sigma_i(a)$ would be 0, not 1. This is why every theorem about mixed profiles assumes nonempty action sets.

## Sources

- Osborne and Rubinstein (1994), §3.1 (mixed strategies and expected payoffs).
- Nash (1951), p. 286, for mixed strategies as points of simplices and the multilinear payoff.

## Library pointers

- [Expected payoff](../nash-s-theorem/expected-payoff.md), [expected payoff at a pure profile](../expected-payoff-single.md), [negating expected payoffs](../nash-s-theorem/expected-payoff-neg.md), and [expected payoff of a mixed deviation](../mixed-equilibrium-support-condition/expected-payoff-update-eq-sum.md).
- [Product distribution of mixed strategies](../correlated-equilibria/product-dist.md) and [the product distribution is a distribution](../correlated-equilibria/is-distribution-product-dist.md).
- Lean names: `MathlibExt.GameTheory.MixedNashExistence.expectedPayoff`, `MathlibExt.GameTheory.MixedNashExistence.expectedPayoff_single`, `MathlibExt.GameTheory.MixedNashExistence.expectedPayoff_update_eq_sum`, `MathlibExt.GameTheory.MixedNashExistence.expectedPayoff_neg`, `MathlibExt.GameTheory.CorrelatedEquilibrium.productDist`, `MathlibExt.GameTheory.CorrelatedEquilibrium.isDistribution_productDist`.

- [`indep_mass_TL`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/IndependentMixtures.lean#L69), [`pd_expectedPayoff_indep`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/IndependentMixtures.lean#L74), [`corrBelief_diag_ne_fair_product`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/IndependentMixtures.lean#L133).

- [`profileMeasure_real_singleton`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedPayoffProductMeasure.lean#L136), [`profileMeasure_map_eval`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedPayoffProductMeasure.lean#L143), [`expectedPayoff_eq_integral_pi`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedPayoffProductMeasure.lean#L151).
