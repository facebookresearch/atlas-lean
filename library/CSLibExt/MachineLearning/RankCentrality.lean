/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
import MathlibExt.Probability.MarkovChain.AbelResolvent
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Tactic

/-!
# Ranking by a walk toward the winners recovers Bradley–Terry scores

Items of a finite set $S$ are compared in pairs: $a(i, j) = a(j, i) \ge 0$ is the weight of the
comparisons of $i$ and $j$, for instance their number, and $w(i, j)$ is the fraction of them won by
$i$. The walk `walk` moves from $i$ to $j \ne i$ with the weight $a(i, j)\, w(j, i)/d$, toward the
winners, and the rest stays at $i$; it is a stochastic matrix when $a \ge 0$, the fractions lie in
$[0, 1]$ and $d$ is at least every row sum $\sum_{j \ne i} a(i, j)$. Rank centrality ranks the items
by the stationary law of this walk. When the fractions of the compared pairs are those of the
Bradley–Terry model for rewards $r$, $w(i, j) = e^{r_i}/(e^{r_i} + e^{r_j})$, the walk is in
detailed balance with $(e^{r_i})_i$. When the comparison graph is connected and every fraction of a
compared pair is positive, the stationary law is unique and positive. With both, the stationary law
is the softmax of the rewards, and the ranking is that of the rewards. Without the Bradley–Terry
model the ranking can contradict the fractions: in the example `threeItems`, the item with the
larger mean fraction of wins and $4/5$ of the wins against the other is ranked below it.

* `walk`, `walk_mem_rowStochastic`: the walk toward the winners, a stochastic matrix for
  nonnegative weights, fractions in $[0, 1]$ and $d$ at least every row sum.
* `vecMul_walk_bradleyTerry`: with Bradley–Terry fractions on the compared pairs, $(e^{r_i})_i$ is
  left unchanged by the walk.
* `existsUnique_stationary_walk`: when the comparison graph is connected and every fraction of a
  compared pair is positive, the walk has exactly one stationary law, and it is positive.
* `stationary_walk_bradleyTerry`: with Bradley–Terry fractions and a connected comparison graph,
  the stationary law is $e^{r_i}/\sum_j e^{r_j}$.
* `threeItems`, `stationary_threeItems_iff`: three items whose stationary law ranks the item that
  wins $4/5$ of their comparisons below the other.

**Reading.** With one comparison of each pair of three items and $d = 2$, let item $0$ win $1/10$
against item $1$ and $4/5$ against item $2$, and item $1$ win $2/5$ against item $2$. The only
stationary law is $(15/61, 29/61, 17/61)$, so item $2$ comes before item $0$, although item $0$ wins
$4/5$ of their comparisons and has the mean fraction of wins $9/20$, against $2/5$ for item $2$.
-/

@[expose] public section

namespace Cslib.MachineLearning.RankCentrality

open Finset Matrix Real

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The walk toward the winners.** For a finite set $S$ of items, weights $a(i, j)$ of the
comparisons of $i$ and $j$, fractions $w(i, j)$ of them won by $i$, and a real $d$, the matrix that
moves from $i$ to $j \ne i$ with the weight $a(i, j)\, w(j, i)/d$ and stays at $i$ with the weight
$1 - \sum_{k \ne i} a(i, k)\, w(k, i)/d$. It is a stochastic matrix, whose rows are probability
laws, when $a \ge 0$, the fractions lie in $[0, 1]$ and $d > 0$ is at least every row sum
$\sum_{j \ne i} a(i, j)$; otherwise it is only this formula. For $d = 0$
it is the identity, by the convention $x/0 = 0$. The diagonal values $a(i, i)$ and $w(i, i)$ do not
enter.

Source: in substance, the walk of rank centrality of S. Negahban, S. Oh and D. Shah, *Rank
Centrality: Ranking from Pairwise Comparisons*, Operations Research 65 (2017); written here with
weights of the comparisons. -/
noncomputable def walk (a win : S → S → ℝ) (d : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j =>
    if i = j then 1 - (∑ k ∈ univ.erase i, a i k * win k i) / d else a i j * win j i / d

-- Every row of the walk sums to `1`.
private theorem sum_walk (a win : S → S → ℝ) (d : ℝ) (i : S) : ∑ j, walk a win d i j = 1 := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, walk a win d i j = ∑ j ∈ univ.erase i, a i j * win j i / d :=
    sum_congr rfl fun j hj => by simp [walk, (ne_of_mem_erase hj).symm]
  rw [h, ← sum_div]
  simp [walk]


/-- **The walk toward the winners is a stochastic matrix for nonnegative weights, fractions in
$[0, 1]$ and $d$ at least every row sum.** Let $a(i, j) \ge 0$ and $w(i, j) \in [0, 1]$ for all
$i \ne j$, and let $d > 0$ with $\sum_{j \ne i} a(i, j) \le d$ for every $i$. Then every entry of
the walk toward the winners is nonnegative and every row sums to $1$.

Source: derived here. -/
theorem walk_mem_rowStochastic {a win : S → S → ℝ} {d : ℝ} (ha : ∀ i j, i ≠ j → 0 ≤ a i j)
    (hw0 : ∀ i j, i ≠ j → 0 ≤ win i j) (hw1 : ∀ i j, i ≠ j → win i j ≤ 1) (hd : 0 < d)
    (hdeg : ∀ i, ∑ j ∈ univ.erase i, a i j ≤ d) : walk a win d ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, sum_walk a win d⟩
  by_cases hij : i = j
  · subst hij
    simp only [walk, of_apply, ↓reduceIte, sub_nonneg]
    rw [div_le_one hd]
    calc ∑ k ∈ univ.erase i, a i k * win k i ≤ ∑ k ∈ univ.erase i, a i k :=
          sum_le_sum fun k hk => by
            have hk' := ne_of_mem_erase hk
            nlinarith [ha i k hk'.symm, hw1 k i hk', hw0 k i hk']
      _ ≤ d := hdeg i
  · simp only [walk, of_apply, hij, ↓reduceIte]
    exact div_nonneg (mul_nonneg (ha i j hij) (hw0 j i (Ne.symm hij))) hd.le

/-- **With Bradley–Terry fractions on the compared pairs, the walk toward the winners leaves
$(e^{r_i})_i$ unchanged.** Let $a$ be symmetric weights, $d$ a real number, $r$ rewards of the items
for each prompt and $x$ a prompt, and let every pair $i \ne j$ with $a(i, j) \ne 0$ have the
Bradley–Terry fraction $w(i, j) = e^{r(x, i)}/(e^{r(x, i)} + e^{r(x, j)})$. Then the row vector
$(e^{r(x, i)})_i$ times the walk is itself, because
$e^{r(x, i)} a(i, j)\, w(j, i) = e^{r(x, j)} a(j, i)\, w(i, j)$ for all $i \ne j$. So, when the walk
is a stochastic matrix, the law proportional to $e^{r(x, i)}$ is stationary.

Source: in substance, the detailed balance of the walk of S. Negahban, S. Oh and D. Shah, *Rank
Centrality: Ranking from Pairwise Comparisons*, Operations Research 65 (2017) under the
Bradley–Terry model. Derived here: this form. -/
theorem vecMul_walk_bradleyTerry {X : Type*} {a win : S → S → ℝ} (d : ℝ)
    (hsymm : ∀ i j, a i j = a j i) (r : X × S → ℝ) (x : X)
    (hbt : ∀ i j, i ≠ j → a i j ≠ 0 → win i j = bradleyTerry r x i j) :
    (fun i => exp (r (x, i))) ᵥ* walk a win d = fun i => exp (r (x, i)) := by
  funext j
  simp only [vecMul, dotProduct]
  have hdb : ∀ i, exp (r (x, i)) * walk a win d i j = exp (r (x, j)) * walk a win d j i := by
    intro i
    by_cases hij : i = j
    · rw [hij]
    simp only [walk, of_apply, hij, Ne.symm hij, ↓reduceIte]
    by_cases ha0 : a i j = 0
    · rw [ha0, ← hsymm, ha0]
      simp
    · rw [hbt j i (Ne.symm hij) (by rwa [hsymm] at ha0), hbt i j hij ha0, hsymm j i]
      simp only [bradleyTerry]
      rw [add_comm (exp (r (x, j)))]
      ring
  rw [sum_congr rfl fun i _ => hdb i, ← mul_sum, sum_walk, mul_one]

/-- **The walk toward the winners has exactly one stationary law, and it is positive, when the
comparison graph is connected and every fraction of a compared pair is positive.** Let $S$ be a
nonempty finite set, let $a(i, j) = a(j, i)$ with $a(i, j) \ge 0$ and $w(i, j) \in [0, 1]$ for
$i \ne j$, and let $d > 0$ with $\sum_{j \ne i} a(i, j) \le d$ for every $i$. Suppose that any two
items are joined by a chain of pairs with positive weight, and that $w(i, j) > 0$ whenever $i \ne j$
and $a(i, j) > 0$, so that both fractions of a compared pair are positive. Then exactly one
probability law $p$ on $S$ has $p \cdot P = p$ for the walk $P$, and every such law has $p_i > 0$
for every item $i$.

Source: derived here; the uniqueness is that of the stationary law of a stochastic
matrix with a state reached from every state. -/
theorem existsUnique_stationary_walk [Nonempty S] {a win : S → S → ℝ} {d : ℝ}
    (ha : ∀ i j, i ≠ j → 0 ≤ a i j) (hsymm : ∀ i j, a i j = a j i)
    (hw0 : ∀ i j, i ≠ j → 0 ≤ win i j) (hw1 : ∀ i j, i ≠ j → win i j ≤ 1) (hd : 0 < d)
    (hdeg : ∀ i, ∑ j ∈ univ.erase i, a i j ≤ d)
    (hconn : ∀ i j, Relation.ReflTransGen (fun k l => 0 < a k l) i j)
    (hpos : ∀ i j, i ≠ j → 0 < a i j → 0 < win i j) :
    (∃! p : S → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* walk a win d = p) ∧
      ∀ p : S → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → p ᵥ* walk a win d = p → ∀ i, 0 < p i := by
  have hP := walk_mem_rowStochastic ha hw0 hw1 hd hdeg
  have hpow : ∀ n : ℕ, walk a win d ^ n ∈ rowStochastic ℝ S := fun n => pow_mem hP n
  have hreach : ∀ i j, ∃ n, 0 < (walk a win d ^ n) i j := by
    intro i j
    induction hconn i j with
    | refl => exact ⟨0, by simp⟩
    | @tail k l _ hkl ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases hk : k = l
      · exact ⟨n, hk ▸ hn⟩
      refine ⟨n + 1, ?_⟩
      have hkl' : 0 < walk a win d k l := by
        simp only [walk, of_apply, hk, ↓reduceIte]
        have := hpos l k (Ne.symm hk) (by rwa [hsymm])
        positivity
      rw [pow_succ, Matrix.mul_apply]
      calc 0 < (walk a win d ^ n) i k * walk a win d k l := mul_pos hn hkl'
        _ ≤ ∑ m, (walk a win d ^ n) i m * walk a win d m l :=
          single_le_sum (f := fun m => (walk a win d ^ n) i m * walk a win d m l)
            (fun m _ => mul_nonneg (nonneg_of_mem_rowStochastic (hpow n))
              (nonneg_of_mem_rowStochastic hP)) (mem_univ k)
  obtain ⟨r⟩ := ‹Nonempty S›
  refine ⟨MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable hP
    (fun i => hreach i r), fun p hp0 hp1 hp j => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra h
    push Not at h
    have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => h i
    linarith
  obtain ⟨n, hn⟩ := hreach i j
  rw [← MathlibExt.Probability.FiniteMarkovChainConvergence.sum_mul_pow_apply_eq_self hp n j]
  calc 0 < p i * (walk a win d ^ n) i j := mul_pos hi hn
    _ ≤ ∑ x, p x * (walk a win d ^ n) x j :=
      single_le_sum (f := fun x => p x * (walk a win d ^ n) x j)
        (fun x _ => mul_nonneg (hp0 x) (nonneg_of_mem_rowStochastic (hpow n))) (mem_univ i)

/-- **When the comparison graph is connected and the fractions of the compared pairs are those of
the Bradley–Terry model, which are positive, the stationary law of the walk toward the winners is
the softmax of the rewards.** Let $a(i, j) = a(j, i)$ with $a(i, j) \ge 0$ for $i \ne j$, let
$d > 0$ with $\sum_{j \ne i} a(i, j) \le d$ for every $i$, and suppose that any two items are joined
by a chain of pairs with positive weight. Let $r$ be rewards of the items for each prompt and $x$ a
prompt, and let every pair $i \ne j$ with $a(i, j) \ne 0$ have the Bradley–Terry fraction
$w(i, j) = e^{r(x, i)}/(e^{r(x, i)} + e^{r(x, j)})$. Then every stationary law $p$ of the walk is
$p_i = e^{r(x, i)}/\sum_j e^{r(x, j)}$, so rank centrality ranks the items as their rewards.

Source: in substance, S. Negahban, S. Oh and D. Shah, *Rank Centrality: Ranking from Pairwise
Comparisons*, Operations Research 65 (2017). Derived here: this form. -/
theorem stationary_walk_bradleyTerry {X : Type*} {a win : S → S → ℝ} {d : ℝ}
    (ha : ∀ i j, i ≠ j → 0 ≤ a i j) (hsymm : ∀ i j, a i j = a j i) (hd : 0 < d)
    (hdeg : ∀ i, ∑ j ∈ univ.erase i, a i j ≤ d)
    (hconn : ∀ i j, Relation.ReflTransGen (fun k l => 0 < a k l) i j)
    (r : X × S → ℝ) (x : X) (hbt : ∀ i j, i ≠ j → a i j ≠ 0 → win i j = bradleyTerry r x i j)
    {p : S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hp : p ᵥ* walk a win d = p) :
    p = fun i => exp (r (x, i)) / ∑ j, exp (r (x, j)) := by
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hwalk : walk a win d = walk a (bradleyTerry r x) d := by
    ext i j
    have key : ∀ k, k ≠ i → a i k * win k i = a i k * bradleyTerry r x k i := by
      intro k hki
      by_cases h0 : a i k = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [hbt k i hki (by rwa [hsymm] at h0)]
    simp only [walk, of_apply]
    split_ifs with hij
    · rw [sum_congr rfl fun k hk => key k (ne_of_mem_erase hk)]
    · rw [key j (Ne.symm hij)]
  rw [hwalk] at hp
  have hbtf : ∀ i j, i ≠ j → a i j ≠ 0 → bradleyTerry r x i j = bradleyTerry r x i j :=
    fun _ _ _ _ => rfl
  have hw0 : ∀ i j, i ≠ j → 0 ≤ bradleyTerry r x i j := fun i j _ =>
    (bradleyTerry_pos r x i j).le
  have hw1 : ∀ i j, i ≠ j → bradleyTerry r x i j ≤ 1 := fun i j _ =>
    (bradleyTerry_lt_one r x i j).le
  have hpos : ∀ i j, i ≠ j → 0 < a i j → 0 < bradleyTerry r x i j := fun i j _ _ =>
    bradleyTerry_pos r x i j
  obtain ⟨huniq, -⟩ := existsUnique_stationary_walk ha hsymm hw0 hw1 hd hdeg hconn hpos
  have hW : 0 < ∑ j, exp (r (x, j)) := sum_pos (fun j _ => exp_pos _) univ_nonempty
  have hq : (fun i => exp (r (x, i)) / ∑ j, exp (r (x, j))) ᵥ* walk a (bradleyTerry r x) d =
      fun i => exp (r (x, i)) / ∑ j, exp (r (x, j)) := by
    have h := vecMul_walk_bradleyTerry (win := bradleyTerry r x) d hsymm r x hbtf
    funext i
    have hi := congrFun h i
    simp only [vecMul, dotProduct] at hi ⊢
    simp only [div_mul_eq_mul_div, ← sum_div, hi]
  refine huniq.unique ⟨hp0, hp1, hp⟩ ⟨fun i => (div_pos (exp_pos _) hW).le, ?_, hq⟩
  rw [← sum_div, div_self hW.ne']

/-- **Fractions of wins among three items.** For the items $0$, $1$ and $2$, the fraction $w(i, j)$
of the comparisons of $i$ and $j$ won by $i$: item $0$ wins $1/10$ against item $1$ and $4/5$
against item $2$, item $1$ wins $2/5$ against item $2$, and $w(j, i) = 1 - w(i, j)$. The diagonal
values are $1/2$ and do not enter the walk.

Source: introduced here, as an example. -/
noncomputable def threeItems : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 1 / 10, 4 / 5], ![9 / 10, 1 / 2, 2 / 5], ![1 / 5, 3 / 5, 1 / 2]]

/-- **Rank centrality can rank the item with the larger mean fraction of wins and $4/5$ of the wins
against the other below it.** With one comparison of each pair of the three items ($a = 1$), $d = 2$
and the fractions in which item $0$ wins $1/10$ against item $1$ and $4/5$ against item $2$ and
item $1$ wins $2/5$ against item $2$, the only stationary law of the walk is
$(15/61, 29/61, 17/61)$. So
item $2$ is ranked above item $0$, although item $0$ wins $4/5$ of their comparisons and its mean
fraction of wins, $9/20$, is larger than the $2/5$ of item $2$.

Source: derived here. -/
theorem stationary_threeItems_iff (p : Fin 3 → ℝ) :
    ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* walk (fun _ _ => 1) threeItems 2 = p) ↔
      p = ![15 / 61, 29 / 61, 17 / 61] := by
  have hw0 : ∀ i j, i ≠ j → 0 ≤ threeItems i j := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num [threeItems]
  have hw1 : ∀ i j, i ≠ j → threeItems i j ≤ 1 := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num [threeItems]
  have hpos : ∀ i j, i ≠ j → (0 : ℝ) < 1 → 0 < threeItems i j := by
    intro i j hij _
    fin_cases i <;> fin_cases j <;> simp_all [threeItems]
  have hdeg : ∀ i : Fin 3, ∑ j ∈ univ.erase i, (1 : ℝ) ≤ 2 := by
    intro i
    simp [card_erase_of_mem]
  have hconn : ∀ i j : Fin 3, Relation.ReflTransGen (fun _ _ => (0 : ℝ) < 1) i j :=
    fun i j => Relation.ReflTransGen.single one_pos
  obtain ⟨huniq, -⟩ := existsUnique_stationary_walk (a := fun _ _ => (1 : ℝ)) (win := threeItems)
    (d := 2) (fun _ _ _ => zero_le_one) (fun _ _ => rfl) hw0 hw1 two_pos hdeg hconn hpos
  have hq : (![15 / 61, 29 / 61, 17 / 61] : Fin 3 → ℝ) ᵥ* walk (fun _ _ => 1) threeItems 2 =
      ![15 / 61, 29 / 61, 17 / 61] := by
    funext j
    fin_cases j <;>
      simp [vecMul, dotProduct, walk, Fin.sum_univ_three, threeItems, sum_erase_eq_sub] <;>
      norm_num
  have hq0 : ∀ i, (0 : ℝ) ≤ (![15 / 61, 29 / 61, 17 / 61] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hq1 : ∑ i, (![15 / 61, 29 / 61, 17 / 61] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_three]
    norm_num
  constructor
  · intro h
    exact huniq.unique h ⟨hq0, hq1, hq⟩
  · rintro rfl
    exact ⟨hq0, hq1, hq⟩

end Cslib.MachineLearning.RankCentrality
