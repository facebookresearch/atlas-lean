/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# One more vote in a plurality vote with random ties

A model is asked the same question $n$ times and the most frequent answer is kept, ties broken
uniformly at random. Is one more answer always worth its price, and for which answers does the
vote help at all? Here the $n$ answers are independent draws from a law $p$ on a finite set $Y$,
$T_n$ is the set of the answers with the most votes (all of $Y$ for $n = 0$) and $A_n(y)$ is the
probability that $y$ wins.

* `leaders`: the set $T(v)$ of the answers with the most votes in a sequence $v$.
* `winProb`: the number $A_n(y)$, a weighted sum over all sequences of $n$ votes.
* `gain_of_one_more_vote`: for every real $p$ with $\sum_z p(z) = 1$,
  $A_{n+1}(y) - A_n(y)$ is the weighted sum of $\mathbf 1\{y \in T_n\}$ times $p(y)$ minus the
  mean of $p$ over $T_n$.
* `most_and_least_likely`: for a law $p$, $n \mapsto A_n(y)$ is nondecreasing when $y$ is a most
  likely answer and nonincreasing when $y$ is a least likely answer.
* `first_two_votes`: $A_0(y) = 1/|Y|$, $A_1(y) = p(y)$ and, when $\sum_z p(z) = 1$,
  $A_2(y) = p(y)$.
* `even_votes_two_answers`: for two answers and $\sum_z p(z) = 1$,
  $A_{2k+2}(y) = A_{2k+1}(y)$ for every $k$.
* `third_and_fourth_votes`: for $\sum_z p(z) = 1$,
  $A_3(y) = p(y)(1 + p(y) - \sum_z p(z)^2)$ and $A_4(y) - A_3(y)$ is
  $p(y) \sum p(b)p(c)(2p(y) - p(b) - p(c))$ over ordered pairs of distinct answers $b, c \ne y$;
  for a law, $A_3(y) < A_2(y)$ exactly when $0 < p(y) < \sum_z p(z)^2$.

**Reading.** Ask a model the same question $n$ times, with independent answers drawn from a law
$p$ on a finite set of answers, keep an answer with the most votes and break ties uniformly at
random. Then the second answer is never worth its price: a given answer $y$ wins with probability
$p(y)$ after one vote and after two. With two possible answers, for instance right and wrong,
every even vote is worthless in the same way. With three possible answers an even vote can
matter: when the three probabilities are positive, the fourth vote raises the probability that $y$
wins when $p(y) > 1/3$ and lowers it when $p(y) < 1/3$. The third vote raises the probability that
$y$ wins exactly when $p(y)$ is above $\sum_z p(z)^2$, the probability that two independent answers
agree, and lowers it when $0 < p(y) < \sum_z p(z)^2$. More votes never lower the probability that a
most likely answer wins, right or wrong. For $p = (5/12, 1/3, 1/4)$ the second answer, likely but
not the most likely, wins with probability $1/3$ after two votes and $71/216$ after three; for
$p = (3/10, 7/25, 7/50, 7/50, 7/50)$ the second answer goes from $7/25$ to $4606/15625$.

**Not claimed:** dependent answers, weighted or checked answers, a rate in $n$, or the best number
of votes.

## References

* https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.Combinatorics.PluralityOneMoreVote

open Finset MathlibExt.Probability.FiniteProbability

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The leaders of a sequence of votes are the answers with the most votes.** For a finite set $Y$
of answers, a natural number $n$ and a sequence $v = (v_1, \dots, v_n)$ of votes in $Y$, an answer
$a$ is a leader when no answer has more votes than $a$: $\#\{i : v_i = b\} \le \#\{i : v_i = a\}$
for every $b \in Y$. For $n = 0$ every answer is a leader.

Source: introduced here. -/
def leaders {n : ℕ} (v : Fin n → Y) : Finset Y :=
  {a | ∀ b, #{i | v i = b} ≤ #{i | v i = a}}

/-- **The probability that an answer wins a plurality vote of $n$ votes with ties broken uniformly
at random.** Let $Y$ be a finite set of answers, $y \in Y$ and $p$ a real function on $Y$. For a
natural number $n$, a sequence of $n$ votes is a map $v : \{1, \dots, n\} \to Y$, with weight
$\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are the answers $a$ with
$\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when $n = 0$. Let $A_n(y)$
be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times $1/|T(v)|$ if
$y \in T(v)$ and $0$ otherwise. When $p \ge 0$ and $\sum_{z \in Y} p(z) = 1$, the weight of $v$ is
its probability when the $n$ votes are independent draws from the law $p$, and $A_n(y)$ is the
probability that $y$ wins the plurality vote when the winner is drawn uniformly among the leaders.

Source: introduced here. -/
noncomputable def winProb (p : Y → ℝ) (n : ℕ) (y : Y) : ℝ :=
  expectation (fun v : Fin n → Y ↦ ∏ i, p (v i))
    (fun v ↦ if y ∈ leaders v then ((#(leaders v) : ℕ) : ℝ)⁻¹ else 0)

-- The number of votes for an answer.
private def cnt {n : ℕ} (v : Fin n → Y) (a : Y) : ℕ := #{i | v i = a}

-- Membership in the leaders by counts.
private lemma mem_leaders {n : ℕ} (v : Fin n → Y) (a : Y) :
    a ∈ leaders v ↔ ∀ b, cnt v b ≤ cnt v a := by
  simp [leaders, cnt]

omit [Fintype Y] in
-- Counting with one more vote in front.
private lemma cnt_cons {n : ℕ} (v : Fin n → Y) (z a : Y) :
    cnt (Fin.cons z v : Fin (n + 1) → Y) a = cnt v a + if z = a then 1 else 0 := by
  simp only [cnt, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact add_comm _ _

-- There is always a leader.
private lemma leaders_nonempty {n : ℕ} (v : Fin n → Y) [Nonempty Y] : (leaders v).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ (cnt v) univ_nonempty
  exact ⟨a, (mem_leaders v a).2 fun b ↦ ha b (mem_univ b)⟩

-- The share of the win of `y`.
private noncomputable def share {n : ℕ} (v : Fin n → Y) (y : Y) : ℝ :=
  if y ∈ leaders v then ((#(leaders v) : ℕ) : ℝ)⁻¹ else 0

-- The probability of a win as a sum over the sequences of votes.
private lemma winProb_eq (p : Y → ℝ) (n : ℕ) (y : Y) :
    winProb p n y = ∑ v : Fin n → Y, (∏ i, p (v i)) * share v y := rfl

omit [DecidableEq Y] in
-- Splitting off the first vote.
private lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → Y) → ℝ) :
    ∑ u, F u = ∑ v : Fin n → Y, ∑ z, F (Fin.cons z v) := by
  rw [← (Fin.consEquiv fun _ ↦ Y).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

-- A vote for a leader makes it the only leader.
private lemma leaders_cons_of_mem {n : ℕ} (v : Fin n → Y) {z : Y} (hz : z ∈ leaders v) :
    leaders (Fin.cons z v : Fin (n + 1) → Y) = {z} := by
  rw [mem_leaders] at hz
  ext a
  simp only [mem_leaders, cnt_cons, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have h1 := h z
    have h2 := hz a
    simp only [ite_true, Ne.symm hne, ite_false] at h1
    omega
  · rintro rfl b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false, ite_true]
      have := hz b
      omega

-- A vote for an answer one vote behind the leaders adds it to the leaders.
private lemma leaders_cons_insert {n : ℕ} (v : Fin n → Y) {z : Y} (hz : z ∉ leaders v)
    (hb : ∀ b, cnt v b ≤ cnt v z + 1) :
    leaders (Fin.cons z v : Fin (n + 1) → Y) = insert z (leaders v) := by
  rw [mem_leaders] at hz
  push Not at hz
  obtain ⟨d, hd⟩ := hz
  ext a
  simp only [mem_leaders, cnt_cons, Finset.mem_insert]
  by_cases haz : a = z
  · subst haz
    simp only [ite_true, true_or, iff_true]
    intro b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ite_false]
      have := hb b
      omega
  · simp only [haz, false_or, Ne.symm haz, ite_false, add_zero]
    constructor
    · intro h b
      have := h b
      split_ifs at this <;> omega
    · intro h b
      have h1 := h b
      have h2 := h d
      split_ifs with hzb
      · subst hzb; omega
      · omega

-- A vote for an answer further behind does not change the leaders.
private lemma leaders_cons_same {n : ℕ} (v : Fin n → Y) {z : Y} (hz : z ∉ leaders v)
    (hb : ¬ ∀ b, cnt v b ≤ cnt v z + 1) :
    leaders (Fin.cons z v : Fin (n + 1) → Y) = leaders v := by
  push Not at hb
  obtain ⟨d, hd⟩ := hb
  ext a
  simp only [mem_leaders, cnt_cons]
  by_cases haz : a = z
  · subst haz
    simp only [ite_true]
    constructor
    · intro h
      have := h d
      have hdz : a ≠ d := by rintro rfl; omega
      simp only [hdz, ite_false] at this
      omega
    · intro h
      exact absurd ((mem_leaders v a).2 h) hz
  · simp only [Ne.symm haz, ite_false, add_zero]
    constructor
    · intro h b
      have := h b
      split_ifs at this <;> omega
    · intro h b
      have h1 := h b
      have h2 := h d
      split_ifs with hzb
      · subst hzb; omega
      · omega

-- The share of `y` after one more vote in front, by cases.
private lemma share_cons {n : ℕ} (v : Fin n → Y) (y z : Y) :
    share (Fin.cons z v : Fin (n + 1) → Y) y =
      (if z ∈ leaders v then (if y = z then 1 else 0) else share v y) +
      (if z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
        (if y = z then ((#(leaders v) : ℝ) + 1)⁻¹ else 0) -
        (if y ∈ leaders v then ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0) else 0) := by
  have : Nonempty Y := ⟨y⟩
  have hk : (0 : ℝ) < #(leaders v) := by exact_mod_cast (leaders_nonempty v).card_pos
  by_cases hz : z ∈ leaders v
  · rw [share, leaders_cons_of_mem v hz]
    simp [hz]
  · by_cases hb : ∀ b, cnt v b ≤ cnt v z + 1
    · have hc : z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 := ⟨hz, hb⟩
      rw [share, leaders_cons_insert v hz hb, Finset.card_insert_of_notMem hz,
        ite_eq_right hz, ite_eq_left hc]
      by_cases hyz : y = z
      · subst hyz
        simp [hz, share]
      · by_cases hy : y ∈ leaders v
        · simp only [Finset.mem_insert, hyz, hy, or_true, ite_true, ite_false, share]
          push_cast
          field_simp
          ring
        · simp [hyz, hy, share]
    · have hc : ¬ (z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1) := fun h ↦ hb h.2
      rw [share, leaders_cons_same v hz hb, ite_eq_right hz, ite_eq_right hc]
      simp [share]

-- The weighted sum over the vote in front.
private lemma sum_share_cons (p : Y → ℝ) (hp : ∑ z, p z = 1) {n : ℕ} (v : Fin n → Y) (y : Y) :
    ∑ z, p z * share (Fin.cons z v : Fin (n + 1) → Y) y =
      share v y + (if y ∈ leaders v then p y - (∑ z ∈ leaders v, p z) / #(leaders v) else 0) +
      ((if y ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v y + 1 then
          p y * ((#(leaders v) : ℝ) + 1)⁻¹ else 0) -
        ∑ z, if y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
          p z * ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0) := by
  have hpt : ∀ z, p z * share (Fin.cons z v : Fin (n + 1) → Y) y =
      ((if y = z then (if z ∈ leaders v then p z else 0) else 0) +
        (if z ∈ leaders v then 0 else p z) * share v y) +
      ((if y = z then (if z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
          p z * ((#(leaders v) : ℝ) + 1)⁻¹ else 0) else 0) -
        (if y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
          p z * ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0)) := by
    intro z
    rw [share_cons]
    by_cases hz : z ∈ leaders v
    · by_cases hyz : y = z
      · subst hyz; simp [hz]
      · simp [hz, hyz]
    · by_cases hb : ∀ b, cnt v b ≤ cnt v z + 1
      · by_cases hyz : y = z
        · subst hyz
          simp only [hz, hb, ↓reduceIte, not_false_eq_true, true_and, false_and, implies_true]
          ring
        · by_cases hy : y ∈ leaders v
          · simp only [hz, hb, hyz, hy, ↓reduceIte, not_false_eq_true, true_and, implies_true]
            ring
          · simp only [hz, hb, hyz, hy, ↓reduceIte, not_false_eq_true, true_and, false_and,
              implies_true]
            ring
      · simp only [hz, hb, ↓reduceIte, not_false_eq_true, and_false, ite_self]
        ring
  rw [Finset.sum_congr rfl fun z _ ↦ hpt z, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, ← Finset.sum_mul]
  have hout : ∑ z, (if z ∈ leaders v then 0 else p z) = 1 - ∑ z ∈ leaders v, p z := by
    rw [← hp, ← Finset.sum_filter_add_sum_filter_not univ (fun z ↦ z ∈ leaders v) p,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_ite,
      Finset.sum_const_zero, zero_add]
    ring
  rw [hout]
  simp only [Finset.mem_univ, ite_true]
  by_cases hy : y ∈ leaders v
  · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right (fun h ↦ h.1 hy), share, ite_eq_left hy]
    ring
  · rw [ite_eq_right hy, ite_eq_right hy, share, ite_eq_right hy]
    ring

omit [Fintype Y] in
-- Counting after exchanging two answers.
private lemma cnt_swap {n : ℕ} (v : Fin n → Y) (y z a : Y) :
    cnt (fun i ↦ Equiv.swap y z (v i)) a = cnt v (Equiv.swap y z a) := by
  simp only [cnt]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Equiv.eq_symm_apply, Equiv.symm_swap]

omit [Fintype Y] in
-- A statement for every answer is unchanged by exchanging two answers.
private lemma forall_swap (y z : Y) (q : Y → Prop) :
    (∀ b, q (Equiv.swap y z b)) ↔ ∀ b, q b :=
  ⟨fun h b ↦ by simpa using h (Equiv.swap y z b), fun h b ↦ h _⟩

-- The leaders after exchanging two answers.
private lemma mem_leaders_swap {n : ℕ} (v : Fin n → Y) (y z a : Y) :
    a ∈ leaders (fun i ↦ Equiv.swap y z (v i)) ↔ Equiv.swap y z a ∈ leaders v := by
  simp only [mem_leaders, cnt_swap]
  exact forall_swap y z (fun b ↦ cnt v b ≤ cnt v (Equiv.swap y z a))

-- Exchanging two answers keeps the number of leaders.
private lemma card_leaders_swap {n : ℕ} (v : Fin n → Y) (y z : Y) :
    #(leaders (fun i ↦ Equiv.swap y z (v i))) = #(leaders v) := by
  have h : leaders (fun i ↦ Equiv.swap y z (v i)) =
      (leaders v).map (Equiv.swap y z).toEmbedding := by
    ext a
    rw [mem_leaders_swap, Finset.mem_map_equiv, Equiv.symm_swap]
  rw [h, Finset.card_map]

-- The weight of a sequence of votes through its counts.
private lemma prod_eq_prod_pow {n : ℕ} (p : Y → ℝ) (v : Fin n → Y) :
    ∏ i, p (v i) = ∏ a, p a ^ cnt v a := by
  rw [← Finset.prod_fiberwise' univ v p]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_const]
  rfl

omit [Fintype Y] in
-- Exchanging an answer with one vote less changes the weight by the ratio of probabilities.
private lemma weight_swap [Finite Y] {n : ℕ} (p : Y → ℝ) (v : Fin n → Y) {y z : Y}
    (h : cnt v y = cnt v z + 1) :
    (∏ i, p (Equiv.swap y z (v i))) * p y = (∏ i, p (v i)) * p z := by
  have := Fintype.ofFinite Y
  have hyz : y ≠ z := by rintro rfl; omega
  rw [prod_eq_prod_pow p (fun i ↦ Equiv.swap y z (v i)), prod_eq_prod_pow p v]
  simp only [cnt_swap]
  have hzm : z ∈ univ.erase y := Finset.mem_erase.2 ⟨Ne.symm hyz, Finset.mem_univ z⟩
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ y),
    ← Finset.mul_prod_erase (univ.erase y) _ hzm,
    ← Finset.mul_prod_erase univ (fun a ↦ p a ^ cnt v a) (Finset.mem_univ y),
    ← Finset.mul_prod_erase (univ.erase y) (fun a ↦ p a ^ cnt v a) hzm]
  have hrest : ∏ a ∈ (univ.erase y).erase z, p a ^ cnt v (Equiv.swap y z a) =
      ∏ a ∈ (univ.erase y).erase z, p a ^ cnt v a := by
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    obtain ⟨haz, hay⟩ := Finset.mem_erase.1 ha
    rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.1 hay).1 haz]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right, h]
  ring

-- The condition of the correction is exchanged by the swap.
private lemma cond_swap {n : ℕ} (v : Fin n → Y) (y z : Y) :
    (z ∈ leaders (fun i ↦ Equiv.swap y z (v i)) ∧ y ∉ leaders (fun i ↦ Equiv.swap y z (v i)) ∧
      ∀ b, cnt (fun i ↦ Equiv.swap y z (v i)) b ≤ cnt (fun i ↦ Equiv.swap y z (v i)) y + 1) ↔
    (y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1) := by
  simp only [mem_leaders_swap, cnt_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [forall_swap y z (fun b ↦ cnt v b ≤ cnt v z + 1)]

-- Under the condition of the correction, the leader has one vote more.
private lemma cnt_of_cond {n : ℕ} (v : Fin n → Y) {y z : Y}
    (h : y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1) :
    cnt v y = cnt v z + 1 := by
  obtain ⟨hy, hz, hb⟩ := h
  rw [mem_leaders] at hy hz
  push Not at hz
  obtain ⟨d, hd⟩ := hz
  have h1 := hy d
  have h2 := hb y
  omega

-- The exchange of `y` and `z` turns one correction into the other.
private lemma sum_swap_term (p : Y → ℝ) {n : ℕ} (y z : Y) :
    ∑ v : Fin n → Y, (∏ i, p (v i)) *
      (if y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
        p z * ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0) =
    ∑ v : Fin n → Y, (∏ i, p (v i)) *
      (if z ∈ leaders v ∧ y ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v y + 1 then
        p y * ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0) := by
  let e : (Fin n → Y) ≃ (Fin n → Y) := Equiv.arrowCongr (Equiv.refl _) (Equiv.swap y z)
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ = (∏ i, p (Equiv.swap y z (v i))) *
    (if z ∈ leaders (fun i ↦ Equiv.swap y z (v i)) ∧ y ∉ leaders (fun i ↦ Equiv.swap y z (v i)) ∧
      ∀ b, cnt (fun i ↦ Equiv.swap y z (v i)) b ≤ cnt (fun i ↦ Equiv.swap y z (v i)) y + 1 then
      p y * ((#(leaders (fun i ↦ Equiv.swap y z (v i))) : ℝ) *
        (#(leaders (fun i ↦ Equiv.swap y z (v i))) + 1))⁻¹ else 0)
  rw [card_leaders_swap]
  by_cases hc : y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1
  · rw [ite_eq_left hc, ite_eq_left ((cond_swap v y z).2 hc), ← mul_assoc, ← mul_assoc,
      weight_swap p v (cnt_of_cond v hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ((cond_swap v y z).1 h)), mul_zero, mul_zero]

-- With no vote every answer leads.
private lemma leaders_zero (v : Fin 0 → Y) : leaders v = univ := by
  ext a
  simp [mem_leaders, cnt]

-- One vote: its answer leads alone.
private lemma leaders_one (v : Fin 0 → Y) (z : Y) :
    leaders (Fin.cons z v : Fin 1 → Y) = {z} :=
  leaders_cons_of_mem v (by rw [leaders_zero]; exact Finset.mem_univ z)

omit [Fintype Y] in
-- The counts of one vote.
private lemma cnt_one (v : Fin 0 → Y) (b c : Y) :
    cnt (Fin.cons b v : Fin 1 → Y) c = if b = c then 1 else 0 := by
  rw [cnt_cons]
  simp [cnt]

-- Two votes.
private lemma leaders_two (v : Fin 0 → Y) (a b : Y) :
    leaders (Fin.cons a (Fin.cons b v : Fin 1 → Y) : Fin 2 → Y) =
      if a = b then {a} else {a, b} := by
  by_cases hab : a = b
  · subst hab
    rw [leaders_cons_of_mem _ (by rw [leaders_one]; exact Finset.mem_singleton_self a)]
    simp
  · have ha : a ∉ leaders (Fin.cons b v : Fin 1 → Y) := by
      rw [leaders_one]; exact Finset.notMem_singleton.2 hab
    rw [leaders_cons_insert _ ha, leaders_one, ite_eq_right hab]
    intro c
    rw [cnt_one, cnt_one]
    split_ifs <;> omega

omit [Fintype Y] in
-- The counts of two votes.
private lemma cnt_two (v : Fin 0 → Y) (a b c : Y) :
    cnt (Fin.cons a (Fin.cons b v : Fin 1 → Y) : Fin 2 → Y) c =
      (if b = c then 1 else 0) + if a = c then 1 else 0 := by
  rw [cnt_cons, cnt_one]

-- Three votes.
private lemma leaders_three (v : Fin 0 → Y) (a b c : Y) :
    leaders (Fin.cons a (Fin.cons b (Fin.cons c v : Fin 1 → Y) : Fin 2 → Y) : Fin 3 → Y) =
      if a = b ∨ a = c then {a} else if b = c then {b} else {a, b, c} := by
  by_cases ha : a ∈ leaders (Fin.cons b (Fin.cons c v : Fin 1 → Y) : Fin 2 → Y)
  · rw [leaders_cons_of_mem _ ha]
    rw [leaders_two] at ha
    have : a = b ∨ a = c := by
      split_ifs at ha with hbc
      · exact Or.inl (Finset.mem_singleton.1 ha)
      · simpa using ha
    rw [ite_eq_left this]
  · have ha' := ha
    rw [leaders_two] at ha'
    have hab : ¬ (a = b ∨ a = c) := by
      rintro (rfl | rfl)
      · split_ifs at ha' <;> simp at ha'
      · split_ifs at ha' with hbc
        · exact ha' (by rw [hbc]; exact Finset.mem_singleton_self _)
        · simp at ha'
    push Not at hab
    rw [ite_eq_right (by push Not; exact hab)]
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left rfl, leaders_cons_same _ ha, leaders_two, ite_eq_left rfl]
      intro h
      have := h b
      rw [cnt_two, cnt_two] at this
      simp [Ne.symm hab.1] at this
    · rw [ite_eq_right hbc, leaders_cons_insert _ ha, leaders_two, ite_eq_right hbc]
      intro d
      rw [cnt_two, cnt_two]
      have h1 : ¬ b = a := Ne.symm hab.1
      have h2 : ¬ c = a := Ne.symm hab.2
      simp only [h1, h2, ite_false, add_zero]
      split_ifs with h3 h4 <;> first | omega | exact absurd (h4.trans h3.symm) hbc

omit [Fintype Y] in
-- The gain term vanishes for a single leader.
private lemma gain_singleton (p : Y → ℝ) (y s : Y) :
    (if y ∈ ({s} : Finset Y) then p y - (∑ z ∈ ({s} : Finset Y), p z) / #({s} : Finset Y)
      else 0) = 0 := by
  by_cases h : y = s
  · subst h; simp
  · simp [h]

-- The counts add up to the number of votes.
private lemma sum_cnt {n : ℕ} (v : Fin n → Y) : ∑ a, cnt v a = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
    (f := v) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

omit [Fintype Y] in
-- The gain term for two votes.
private lemma gain_two (p : Y → ℝ) (y a b : Y) :
    (if y ∈ (if a = b then {a} else {a, b} : Finset Y) then
        p y - (∑ z ∈ (if a = b then {a} else {a, b} : Finset Y), p z) /
          #(if a = b then {a} else {a, b} : Finset Y) else 0) =
      ((if a = y then 1 else 0) + (if b = y then 1 else 0)) * (p y - (p a + p b) / 2) := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, gain_singleton]
    split_ifs with h
    · subst h; ring
    · ring
  · rw [ite_eq_right hab, Finset.sum_pair hab, Finset.card_pair hab]
    by_cases hya : y = a
    · subst hya
      simp [Ne.symm hab]
    · by_cases hyb : y = b
      · subst hyb
        simp [hab, hya]
      · simp [hya, hyb, Ne.symm hya, Ne.symm hyb]

-- The contribution of a pair of other answers to the gain of the fourth vote.
private noncomputable def pairTerm (p : Y → ℝ) (y u w : Y) : ℝ :=
  if u ≠ y ∧ w ≠ y ∧ w ≠ u then p u * p w * (p y - (p y + p u + p w) / 3) else 0

omit [Fintype Y] in
-- The gain term for three votes.
private lemma gain_three (p : Y → ℝ) (y a b c : Y) :
    p a * (p b * (p c * 1)) *
      (if y ∈ (if a = b ∨ a = c then {a} else if b = c then {b} else {a, b, c} : Finset Y) then
        p y - (∑ z ∈ (if a = b ∨ a = c then {a} else if b = c then {b} else {a, b, c} :
          Finset Y), p z) /
          #(if a = b ∨ a = c then {a} else if b = c then {b} else {a, b, c} : Finset Y)
      else 0) =
    p y * ((if a = y then pairTerm p y b c else 0) + (if b = y then pairTerm p y a c else 0) +
      (if c = y then pairTerm p y a b else 0)) := by
  by_cases h1 : a = b ∨ a = c
  · rw [ite_eq_left h1, gain_singleton, mul_zero]
    rcases h1 with rfl | rfl
    · by_cases ha : a = y
      · subst ha; simp [pairTerm]
      · by_cases hc : c = y
        · subst hc; simp [pairTerm, ha]
        · simp [ha, hc]
    · by_cases ha : a = y
      · subst ha; simp [pairTerm]
      · by_cases hb : b = y
        · subst hb; simp [pairTerm, ha]
        · simp [ha, hb]
  · by_cases h2 : b = c
    · rw [ite_eq_right h1, ite_eq_left h2, gain_singleton, mul_zero]
      subst h2
      by_cases ha : a = y
      · subst ha; simp [pairTerm]
      · by_cases hb : b = y
        · subst hb; simp [pairTerm]
        · simp [ha, hb]
    · push Not at h1
      rw [ite_eq_right (show ¬ (a = b ∨ a = c) by push Not; exact h1), ite_eq_right h2]
      have hnot : a ∉ ({b, c} : Finset Y) := by simp [h1.1, h1.2]
      rw [Finset.sum_insert hnot, Finset.sum_pair h2, Finset.card_insert_of_notMem hnot,
        Finset.card_pair h2]
      by_cases ha : a = y
      · subst ha
        simp [pairTerm, h1.1, h1.2, Ne.symm h1.1, Ne.symm h1.2, Ne.symm h2]
        ring
      · by_cases hb : b = y
        · subst hb
          simp [pairTerm, h1.1, Ne.symm h1.1, Ne.symm h1.2, h2, Ne.symm h2]
          ring
        · by_cases hc : c = y
          · subst hc
            simp [pairTerm, h1.2, Ne.symm h1.1, Ne.symm h1.2, h2, Ne.symm h2]
            ring
          · simp [ha, hb, hc, Ne.symm ha, Ne.symm hb, Ne.symm hc]

/-- **For a real function $p$ of total $1$ on a finite set of answers, one more vote changes
$A_n(y)$ by the weighted sum, over the sequences $v$ of $n$ votes in which $y$ leads, of $p(y)$
minus the mean of $p$ over the leaders of $v$.** Let $Y$ be a finite set of answers, $y \in Y$ and
$p$ a real function on $Y$. For a natural number $n$, a sequence of $n$ votes is a map
$v : \{1, \dots, n\} \to Y$, with weight $\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are the
answers $a$ with $\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when
$n = 0$. Let $A_n(y)$ be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times
$1/|T(v)|$ if $y \in T(v)$ and $0$ otherwise. Suppose that $\sum_{z \in Y} p(z) = 1$. Then, for
every natural number $n$,

$$A_{n+1}(y) - A_n(y) = \sum_{v} \Bigl(\prod_{i=1}^{n} p(v_i)\Bigr) \mathbf 1\{y \in T(v)\}
\Bigl(p(y) - \frac{1}{|T(v)|} \sum_{z \in T(v)} p(z)\Bigr),$$

the sum running over all sequences $v$ of $n$ votes. The weights may be negative; when $p$ is a law
the right side is the expectation of $\mathbf 1\{y \in T_n\}$ times $p(y)$ minus the mean of $p$
over the leaders $T_n$ of $n$ independent votes.

Source: derived here. -/
theorem gain_of_one_more_vote (p : Y → ℝ) (hp : ∑ z, p z = 1) (n : ℕ) (y : Y) :
    winProb p (n + 1) y - winProb p n y =
      expectation (fun v : Fin n → Y ↦ ∏ i, p (v i))
        (fun v ↦ if y ∈ leaders v then p y - (∑ z ∈ leaders v, p z) / #(leaders v) else 0) := by
  have : Nonempty Y := ⟨y⟩
  rw [winProb_eq, winProb_eq, sum_cons]
  have h1 : ∀ v : Fin n → Y,
      ∑ z, (∏ i, p ((Fin.cons z v : Fin (n + 1) → Y) i)) * share (Fin.cons z v : Fin (n + 1) → Y) y
        = (∏ i, p (v i)) * ∑ z, p z * share (Fin.cons z v : Fin (n + 1) → Y) y := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  simp_rw [h1, sum_share_cons p hp]
  -- the two corrections cancel after summing over the votes
  have key : ∑ v : Fin n → Y, (∏ i, p (v i)) *
      (if y ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v y + 1 then
        p y * ((#(leaders v) : ℝ) + 1)⁻¹ else 0) =
      ∑ v : Fin n → Y, (∏ i, p (v i)) *
        ∑ z, if y ∈ leaders v ∧ z ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v z + 1 then
          p z * ((#(leaders v) : ℝ) * (#(leaders v) + 1))⁻¹ else 0 := by
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun z _ ↦ sum_swap_term p y z, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hk : (0 : ℝ) < #(leaders v) := by exact_mod_cast (leaders_nonempty v).card_pos
    by_cases hQ : y ∉ leaders v ∧ ∀ b, cnt v b ≤ cnt v y + 1
    · rw [ite_eq_left hQ]
      simp only [hQ, not_false_eq_true, implies_true, and_true]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · rw [ite_eq_right hQ]
      refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hQ h.2
  rw [expectation]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linear_combination key

/-- **For a law $p$ on a finite set of answers, more votes never lower the probability that a most
likely answer wins and never raise the probability that a least likely answer wins, ties broken
uniformly at random.** Let $Y$ be a finite set of answers, $y \in Y$ and $p$ a real function on $Y$.
For a natural number $n$, a sequence of $n$ votes is a map $v : \{1, \dots, n\} \to Y$, with weight
$\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are the answers $a$ with
$\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when $n = 0$. Let $A_n(y)$
be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times $1/|T(v)|$ if
$y \in T(v)$ and $0$ otherwise. Suppose that $p \ge 0$ and $\sum_{z \in Y} p(z) = 1$. Then the
weight of $v$ is its probability when the $n$ votes are independent draws from the law $p$, and
$A_n(y)$ is the probability that $y$ wins the plurality vote when the winner is drawn uniformly
among the leaders. Then:

1. if $p(z) \le p(y)$ for every $z \in Y$, then $A_n(y) \le A_{n+1}(y)$ for every $n$;
2. if $p(y) \le p(z)$ for every $z \in Y$, then $A_{n+1}(y) \le A_n(y)$ for every $n$.

Source: for two answers and odd numbers of votes, item 1 is the monotonicity in Condorcet's jury
theorem: https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified). Derived
here: the statement for every number of votes and every finite set of answers, with its proof. -/
theorem most_and_least_likely (p : Y → ℝ) (hp0 : ∀ z, 0 ≤ p z) (hp : ∑ z, p z = 1) (y : Y) :
    ((∀ z, p z ≤ p y) → Monotone (fun n ↦ winProb p n y)) ∧
    ((∀ z, p y ≤ p z) → Antitone (fun n ↦ winProb p n y)) := by
  have : Nonempty Y := ⟨y⟩
  have hW : ∀ {n : ℕ} (v : Fin n → Y), 0 ≤ ∏ i, p (v i) :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ hp0 (v i)
  refine ⟨fun hy ↦ monotone_nat_of_le_succ fun n ↦ ?_,
    fun hy ↦ antitone_nat_of_succ_le fun n ↦ ?_⟩
  · rw [← sub_nonneg, gain_of_one_more_vote p hp n y, expectation]
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hW v) ?_
    split_ifs with hyL
    · have hk : (0 : ℝ) < #(leaders v) := by exact_mod_cast (leaders_nonempty v).card_pos
      rw [sub_nonneg, div_le_iff₀ hk]
      calc ∑ z ∈ leaders v, p z ≤ ∑ _z ∈ leaders v, p y := Finset.sum_le_sum fun z _ ↦ hy z
        _ = p y * #(leaders v) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · exact le_rfl
  · rw [← sub_nonpos, gain_of_one_more_vote p hp n y, expectation]
    refine Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos (hW v) ?_
    split_ifs with hyL
    · have hk : (0 : ℝ) < #(leaders v) := by exact_mod_cast (leaders_nonempty v).card_pos
      rw [sub_nonpos, le_div_iff₀ hk]
      calc p y * #(leaders v) = ∑ _z ∈ leaders v, p y := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ leaders v, p z := Finset.sum_le_sum fun z _ ↦ hy z
    · exact le_rfl

/-- **For every real function $p$ on a finite set $Y$ of answers, $A_0(y) = 1/|Y|$ and
$A_1(y) = p(y)$, and $A_2(y) = p(y)$ when $\sum_z p(z) = 1$: for a law, a second vote never changes
the probability that an answer wins, ties broken uniformly at random.** Let $Y$ be a finite set of
answers, $y \in Y$ and $p$ a real function on $Y$. For a natural number $n$, a sequence of $n$ votes
is a map $v : \{1, \dots, n\} \to Y$, with weight $\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are
the answers $a$ with $\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when
$n = 0$. Let $A_n(y)$ be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times
$1/|T(v)|$ if $y \in T(v)$ and $0$ otherwise. When $p \ge 0$ and $\sum_{z \in Y} p(z) = 1$, the
weight of $v$ is its probability when the $n$ votes are independent draws from the law $p$, and
$A_n(y)$ is the probability that $y$ wins the plurality vote when the winner is drawn uniformly
among the leaders. Then:

1. $A_0(y) = 1/|Y|$;
2. $A_1(y) = p(y)$;
3. if $\sum_{z \in Y} p(z) = 1$, then $A_2(y) = p(y)$.

Source: derived here. -/
theorem first_two_votes (p : Y → ℝ) (y : Y) :
    winProb p 0 y = 1 / Fintype.card Y ∧ winProb p 1 y = p y ∧
    (∑ z, p z = 1 → winProb p 2 y = p y) := by
  have h1 : winProb p 1 y = p y := by
    rw [winProb_eq, sum_cons, Fintype.sum_unique]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, share, leaders_one]
    simp
  refine ⟨?_, h1, fun hp ↦ ?_⟩
  · rw [winProb_eq, Fintype.sum_unique]
    simp [share, leaders_zero]
  · rw [sub_eq_zero.1 (show winProb p 2 y - winProb p 1 y = 0 from ?_), h1]
    rw [gain_of_one_more_vote p hp 1 y, expectation, sum_cons, Fintype.sum_unique]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [leaders_one, gain_singleton, mul_zero]

/-- **With two answers and $p$ of total $1$, $A_{2k+2}(y) = A_{2k+1}(y)$ for every $k$: for a law,
an even vote never changes the probability that an answer wins, ties broken uniformly at random.**
Let $Y$ be a finite set of answers, $y \in Y$ and $p$ a real function on $Y$. For a natural number
$n$, a sequence of $n$ votes is a map $v : \{1, \dots, n\} \to Y$, with weight
$\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are the answers $a$ with
$\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when $n = 0$. Let $A_n(y)$
be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times $1/|T(v)|$ if
$y \in T(v)$ and $0$ otherwise. When $p \ge 0$ and $\sum_{z \in Y} p(z) = 1$, the weight of $v$ is
its probability when the $n$ votes are independent draws from the law $p$, and $A_n(y)$ is the
probability that $y$ wins the plurality vote when the winner is drawn uniformly among the leaders.
Suppose that $Y$ has exactly two elements and $\sum_{z \in Y} p(z) = 1$. Then
$A_{2k+2}(y) = A_{2k+1}(y)$ for every natural number $k$.

Source: derived here. -/
theorem even_votes_two_answers (hY : Fintype.card Y = 2) (p : Y → ℝ) (hp : ∑ z, p z = 1)
    (k : ℕ) (y : Y) : winProb p (2 * k + 2) y = winProb p (2 * k + 1) y := by
  have : Nonempty Y := ⟨y⟩
  rw [← sub_eq_zero, show 2 * k + 2 = (2 * k + 1) + 1 by ring, gain_of_one_more_vote p hp,
    expectation]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  obtain ⟨s, hs⟩ : ∃ s, leaders v = {s} := by
    rw [← Finset.card_eq_one]
    refine le_antisymm ?_ (leaders_nonempty v).card_pos
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [mem_leaders] at ha hb
    have heq : cnt v a = cnt v b := le_antisymm (hb a) (ha b)
    have hu : ({a, b} : Finset Y) = univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hab, Finset.card_univ, hY])
    have hsum := sum_cnt v
    rw [← hu, Finset.sum_pair hab] at hsum
    omega
  rw [hs, gain_singleton, mul_zero]

/-- **For $p$ of total $1$ on a finite set of answers, $A_3(y) = p(y)(1 + p(y) - \sum_z p(z)^2)$ and
the fourth vote adds $p(y) \sum p(b)p(c)(2p(y) - p(b) - p(c))$ over the ordered pairs of distinct
answers $b, c$ other than $y$; for a law, the third vote lowers the probability that $y$ wins
exactly when $0 < p(y) < \sum_z p(z)^2$.** Let $Y$ be a finite set of answers, $y \in Y$ and $p$ a
real function on $Y$. For a natural number $n$, a sequence of $n$ votes is a map
$v : \{1, \dots, n\} \to Y$, with weight $\prod_{i=1}^{n} p(v_i)$; its leaders $T(v)$ are the
answers $a$ with $\#\{i : v_i = b\} \le \#\{i : v_i = a\}$ for every $b \in Y$, all of $Y$ when
$n = 0$. Let $A_n(y)$ be the sum, over all sequences $v$ of $n$ votes, of the weight of $v$ times
$1/|T(v)|$ if $y \in T(v)$ and $0$ otherwise. When $p \ge 0$ and $\sum_{z \in Y} p(z) = 1$, the
weight of $v$ is its probability when the $n$ votes are independent draws from the law $p$, and
$A_n(y)$ is the probability that $y$ wins the plurality vote when the winner is drawn uniformly
among the leaders. Suppose that $\sum_{z \in Y} p(z) = 1$. Then:

1. $A_3(y) = p(y)\bigl(1 + p(y) - \sum_{z \in Y} p(z)^2\bigr)$;
2. $A_4(y) - A_3(y) = p(y) \sum_{(b, c)} p(b)\, p(c)\, (2p(y) - p(b) - p(c))$, the sum running over
   the ordered pairs $(b, c)$ of distinct answers other than $y$;
3. if $p \ge 0$, then $A_3(y) < A_2(y)$ if and only if $0 < p(y) < \sum_{z \in Y} p(z)^2$.

Source: derived here, except that, for two answers, the inequalities that item 1 gives,
$A_3(y) > p(y)$ for $1/2 < p(y) < 1$ and, applied to the other answer, $A_3(y) < p(y)$ for
$0 < p(y) < 1/2$, are the case $n = 3$ of Condorcet's jury theorem:
https://en.wikipedia.org/wiki/Condorcet%27s_jury_theorem (not read; unverified). -/
theorem third_and_fourth_votes (p : Y → ℝ) (hp : ∑ z, p z = 1) (y : Y) :
    winProb p 3 y = p y * (1 + p y - ∑ z, p z ^ 2) ∧
    winProb p 4 y - winProb p 3 y =
      p y * ∑ b ∈ univ.erase y, ∑ c ∈ (univ.erase y).erase b,
        p b * p c * (2 * p y - p b - p c) ∧
    ((∀ z, 0 ≤ p z) → (winProb p 3 y < winProb p 2 y ↔ 0 < p y ∧ p y < ∑ z, p z ^ 2)) := by
  have h2 : winProb p 2 y = p y := (first_two_votes p y).2.2 hp
  have h3 : winProb p 3 y = p y * (1 + p y - ∑ z, p z ^ 2) := by
    have hg := gain_of_one_more_vote p hp 2 y
    rw [expectation, sum_cons] at hg
    have hc : ∀ (x : Y) (d : Fin 0 → Y), (Fin.cons x d : Fin 1 → Y) 0 = x := fun _ _ ↦ rfl
    simp_rw [sum_cons (n := 0), Fintype.sum_unique, leaders_two, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.prod_empty, gain_two, hc] at hg
    have hpt : ∀ a b : Y, p a * (p b * 1) *
        (((if a = y then 1 else 0) + (if b = y then 1 else 0)) * (p y - (p a + p b) / 2)) =
        (if a = y then p y * p b * (p y - p b) / 2 else 0) +
          (if b = y then p y * p a * (p y - p a) / 2 else 0) := by
      intro a b
      by_cases ha : a = y <;> by_cases hb : b = y <;> simp only [ha, hb, ↓reduceIte] <;>
        (try subst ha) <;> (try subst hb) <;> ring
    simp_rw [hpt, Finset.sum_add_distrib] at hg
    have hA : ∑ a : Y, ∑ b : Y, (if a = y then p y * p b * (p y - p b) / 2 else 0) =
        ∑ b, p y * p b * (p y - p b) / 2 := by
      rw [Finset.sum_eq_single y (fun a _ ha ↦ by simp [ha]) (by simp)]
      simp
    have hB : ∑ a : Y, ∑ b : Y, (if b = y then p y * p a * (p y - p a) / 2 else 0) =
        ∑ b, p y * p b * (p y - p b) / 2 := by
      simp
    have hS : ∑ b, p y * p b * (p y - p b) / 2 =
        p y ^ 2 / 2 * ∑ b, p b - p y / 2 * ∑ b, p b ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hA, hB, hS, hp, h2] at hg
    linarith
  refine ⟨h3, ?_, fun hp0 ↦ ?_⟩
  · rw [gain_of_one_more_vote p hp 3 y, expectation, sum_cons]
    have hc : ∀ (x : Y) (d : Fin 0 → Y), (Fin.cons x d : Fin 1 → Y) 0 = x := fun _ _ ↦ rfl
    simp only [sum_cons (n := 1), sum_cons (n := 0), Fintype.sum_unique, leaders_three,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.prod_empty,
      hc, gain_three]
    simp only [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ,
      ite_true, Finset.sum_const_zero]
    have hR : ∀ F : Y → Y → ℝ, ∑ b ∈ univ.erase y, ∑ c ∈ (univ.erase y).erase b, F b c =
        ∑ b, ∑ c, if b ≠ y ∧ c ≠ y ∧ c ≠ b then F b c else 0 := by
      intro F
      rw [← Finset.filter_ne' univ y, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.filter_ne', Finset.filter_filter, Finset.sum_filter]
      by_cases hb : b ≠ y
      · rw [ite_eq_left hb]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [hb]
      · rw [ite_eq_right hb]
        exact (Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hb h.1).symm
    rw [hR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [pairTerm]
    by_cases h : b ≠ y ∧ a ≠ y ∧ a ≠ b
    · rw [ite_eq_left h, ite_eq_left (show a ≠ y ∧ b ≠ y ∧ b ≠ a from
        ⟨h.2.1, h.1, Ne.symm h.2.2⟩)]
      ring
    · rw [ite_eq_right h, ite_eq_right (show ¬ (a ≠ y ∧ b ≠ y ∧ b ≠ a) from
        fun h' ↦ h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩)]
      ring
  · rw [h2, h3]
    have hy0 := hp0 y
    constructor
    · intro h
      have hpos : 0 < p y := by
        rcases hy0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at h; simp at h
      refine ⟨hpos, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
    · rintro ⟨hpos, hlt⟩
      nlinarith

end MathlibExt.Probability.Combinatorics.PluralityOneMoreVote
