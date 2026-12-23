/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionDefs

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Scheduling.SingleMachine.CompletionTime
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.PairwiseIdxOf

/-!
# SAT reduces to unit-weight precedence scheduling

The reduction in `satDec_polyManyOneRed_precedenceUnitWeightCompletion` goes through CLIQUE.
For a requested clique of size at least two, the cost bound forces exactly that many vertex
jobs to precede a pivot. A distinct pair among those vertices incurs an extra delay if its
edge is missing. Conversely, placing the vertices of a clique before the pivot gives a schedule
that meets the bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

open Finset

private def triangular (n : ℕ) : ℕ := ∑ i ∈ range n, (i + 1)

private def pairSum (n : ℕ) : ℕ := ∑ i ∈ range n, ∑ j ∈ range n, (max i j + 1)

private theorem twice_triangular (n : ℕ) :
    2 * triangular n = n * (n + 1) := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    rw [triangular, sum_range_succ, mul_add]
    change 2 * triangular n + 2 * (n + 1) = _
    rw [ih]
    ring

private theorem pairSum_succ (n : ℕ) :
    pairSum (n + 1) = pairSum n + (2 * n + 1) * (n + 1) := by
  unfold pairSum
  rw [sum_range_succ]
  simp_rw [sum_range_succ (n := n) (f := fun j => max _ j + 1)]
  rw [sum_add_distrib]
  have h₁ : (∑ i ∈ range n, (max i n + 1)) = n * (n + 1) := by
    calc
      _ = ∑ _ ∈ range n, (n + 1) := sum_congr rfl fun i hi => by
        rw [max_eq_right (Nat.le_of_lt (mem_range.mp hi))]
      _ = _ := by simp
  have h₂ : (∑ i ∈ range n, (max n i + 1)) = n * (n + 1) := by
    simpa only [max_comm] using h₁
  rw [h₁, h₂, max_self]
  ring

private theorem six_pairSum (n : ℕ) :
    6 * pairSum n + n * (n + 1) = 4 * n * n * (n + 1) := by
  induction n with
  | zero => simp [pairSum]
  | succ n ih =>
    rw [pairSum_succ, mul_add]
    nlinarith [ih]

private def vertexTime (s i : ℕ) : ℕ := i + 1 + if i < s then 0 else 2

private def pivotTime (s : ℕ) : ℕ := s + 2

private def baseCost (n r s : ℕ) : ℕ :=
  (r + 1) * (∑ i ∈ range n, vertexTime s i) + pivotTime s +
    8 * (∑ i ∈ range n, max (pivotTime s) (vertexTime s i)) +
    ∑ i ∈ range n, ∑ j ∈ range n, max (vertexTime s i) (vertexTime s j)

private theorem vertexTime_strictMono (s : ℕ) : StrictMono (vertexTime s) := by
  intro i j hij
  simp only [vertexTime]
  split_ifs <;> omega

private theorem pivot_vertex_before (s i : ℕ) :
    vertexTime s i < pivotTime s ↔ i < s := by
  simp only [vertexTime, pivotTime]
  split_ifs <;> omega

private theorem vertex_pivot_before (s i : ℕ) :
    pivotTime s < vertexTime s i ↔ s ≤ i := by
  simp only [vertexTime, pivotTime]
  split_ifs <;> omega

private theorem sum_on_prefix {s n : ℕ} (hs : s ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ range n, if i < s then f i else 0) = ∑ i ∈ range s, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem sum_vertexTime {s n : ℕ} (hs : s ≤ n) :
    (∑ i ∈ range n, vertexTime s i) + 2 * s = triangular n + 2 * n := by
  have h (i : ℕ) :
      vertexTime s i + (if i < s then 2 else 0) = (i + 1) + 2 := by
    simp only [vertexTime]
    split_ifs <;> omega
  have hh := sum_congr (rfl : range n = range n) (fun i _ => h i)
  rw [sum_add_distrib, sum_on_prefix hs, sum_add_distrib] at hh
  simpa [triangular, mul_comm] using hh

private theorem sum_pivot_max {s n : ℕ} (hs : s ≤ n) :
    (∑ i ∈ range n, max (pivotTime s) (vertexTime s i)) + s =
      triangular n + 2 * n + triangular s := by
  have h (i : ℕ) :
      max (pivotTime s) (vertexTime s i) + (if i < s then i + 1 else 0) =
        (i + 1) + 2 + (if i < s then s else 0) := by
    by_cases hi : i < s
    · rw [max_eq_left ((pivot_vertex_before s i).2 hi).le]
      simp [pivotTime, hi]
      omega
    · rw [max_eq_right ((vertex_pivot_before s i).2 (by omega)).le]
      simp [vertexTime, hi]
  have hh := sum_congr (rfl : range n = range n) (fun i _ => h i)
  rw [sum_add_distrib, sum_on_prefix hs (fun i => i + 1)] at hh
  conv_rhs at hh => rw [sum_add_distrib, sum_on_prefix hs (fun _ => s), sum_add_distrib]
  change _ + triangular s = _ at hh
  have ht := twice_triangular s
  simp only [sum_const, card_range, smul_eq_mul] at hh
  unfold triangular at *
  nlinarith

private theorem sum_pair_max {s n : ℕ} (hs : s ≤ n) :
    (∑ i ∈ range n, ∑ j ∈ range n, max (vertexTime s i) (vertexTime s j)) +
      2 * (s * s) = pairSum n + 2 * (n * n) := by
  have single (i j : ℕ) :
      max (vertexTime s i) (vertexTime s j) + (if i < s then if j < s then 2 else 0 else 0) =
        max i j + 1 + 2 := by
    rw [← (vertexTime_strictMono s).monotone.map_max]
    simp only [vertexTime, max_lt_iff]
    split_ifs <;> omega
  have hh := sum_congr (rfl : range n = range n) fun i _ =>
    sum_congr (rfl : range n = range n) fun j _ => single i j
  have hp (i : ℕ) :
      (∑ j ∈ range n, if i < s then if j < s then 2 else 0 else 0) =
        if i < s then s * 2 else 0 := by
    split_ifs <;> simp [sum_on_prefix hs]
  simp_rw [sum_add_distrib] at hh
  rw [sum_congr rfl (fun i _ => hp i), sum_on_prefix hs] at hh
  simp only [sum_const, card_range, smul_eq_mul] at hh
  simpa [pairSum, sum_add_distrib, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

private theorem baseCost_min {n a s : ℕ} (hs : s ≤ n) (hk : a + 2 ≤ n) :
    baseCost n (2 * a + 1) (a + 2) ≤ baseCost n (2 * a + 1) s ∧
      (baseCost n (2 * a + 1) s ≤ baseCost n (2 * a + 1) (a + 2) → s = a + 2) := by
  let k := a + 2
  let r := 2 * a + 1
  have h (x : ℕ) (hx : x ≤ n) :
      (baseCost n r x : ℤ) =
        (r + 1 : ℕ) * ((triangular n : ℤ) + 2 * n - 2 * x) + x + 2 +
          8 * ((triangular n : ℤ) + 2 * n + triangular x - x) +
          (pairSum n : ℤ) + 2 * n * n - 2 * x * x := by
    have v := congrArg (fun z : ℕ => (z : ℤ)) (sum_vertexTime hx)
    have p := congrArg (fun z : ℕ => (z : ℤ)) (sum_pivot_max hx)
    have e := congrArg (fun z : ℕ => (z : ℤ)) (sum_pair_max hx)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at v p e
    simp only [baseCost, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have hv : (↑(∑ j ∈ range n, vertexTime x j) : ℤ) =
        (triangular n : ℤ) + 2 * n - 2 * x := by omega
    rw [hv]
    have hpiv : (pivotTime x : ℤ) = x + 2 := by simp [pivotTime]
    rw [hpiv]
    nlinarith
  have diff : (baseCost n r s : ℤ) - baseCost n r k =
      2 * ((s : ℤ) - k)^2 + ((s : ℤ) - k) := by
    rw [h s hs, h k hk]
    have hs' := congrArg (fun z : ℕ => (z : ℤ)) (twice_triangular s)
    have hk' := congrArg (fun z : ℕ => (z : ℤ)) (twice_triangular k)
    push_cast at hs' hk'
    dsimp [r, k]
    dsimp [k] at hk'
    nlinarith
  have ht : s ≠ k → 0 < (baseCost n r s : ℤ) - baseCost n r k := by
    intro hne
    rw [diff]
    have hn : (s : ℤ) ≤ (k : ℤ) - 1 ∨ (k : ℤ) + 1 ≤ (s : ℤ) := by omega
    rcases hn with hlt | hgt
    · nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - s by omega)
        (show 0 ≤ (k : ℤ) - s - 1 by omega)]
    · nlinarith [sq_nonneg ((s : ℤ) - k)]
  change baseCost n r k ≤ baseCost n r s ∧ (baseCost n r s ≤ baseCost n r k → s = k)
  by_cases he : s = k
  · simp [he]
  · have := ht he
    omega

/-! ### Completion times in the pivot construction -/

private abbrev Job (n r : ℕ) :=
  Fin 1 ⊕ Fin n ⊕ (Fin n × Fin r) ⊕ (Fin n × Fin 8) ⊕ (Fin n × Fin n)

private def pivot {n r : ℕ} : Job n r := .inl 0

private def vertex {n r : ℕ} (v : Fin n) : Job n r := .inr (.inl v)

private def singleJob {n r : ℕ} (v : Fin n) (i : Fin r) : Job n r :=
  .inr (.inr (.inl (v, i)))

private def jointJob {n r : ℕ} (v : Fin n) (i : Fin 8) : Job n r :=
  .inr (.inr (.inr (.inl (v, i))))

private def pairJob {n r : ℕ} (u v : Fin n) : Job n r :=
  .inr (.inr (.inr (.inr (u, v))))

private def predecessors {n r : ℕ} (bad : Fin n → Fin n → Bool) : Job n r → List (Job n r)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr (.inl (v, _))) => [vertex v]
  | .inr (.inr (.inr (.inl (v, _)))) => [pivot, vertex v]
  | .inr (.inr (.inr (.inr (u, v)))) =>
    if bad u v then [pivot, vertex u, vertex v] else [vertex u, vertex v]

private def idealLength {n r : ℕ} : Job n r → ℕ
  | .inl _ => 2
  | .inr (.inl _) => 1
  | _ => 0

private def idealAt {n r : ℕ} (pos : Job n r → ℕ) (j : Job n r) : ℕ :=
  (∑ v : Fin n, if pos (vertex v) ≤ pos j then 1 else 0) +
    if pos pivot ≤ pos j then 2 else 0

private theorem idealAt_mono {n r : ℕ} {pos : Job n r → ℕ} {i j : Job n r}
    (h : pos i ≤ pos j) : idealAt pos i ≤ idealAt pos j := by
  unfold idealAt
  apply Nat.add_le_add
  · exact sum_le_sum fun v _ => by
      split_ifs with hv hv'
      · rfl
      · exact (hv' (hv.trans h)).elim
      · omega
      · rfl
  · split_ifs with hv hv'
    · rfl
    · exact (hv' (hv.trans h)).elim
    · omega
    · rfl

private theorem sum_prefix_rank {n : ℕ} (rank : Fin n ≃ Fin n) {s : ℕ} (hs : s ≤ n) :
    (∑ v : Fin n, if (rank v : ℕ) < s then 1 else 0) = s := by
  rw [rank.sum_comp (fun v : Fin n => if (v : ℕ) < s then 1 else 0),
    Fin.sum_univ_eq_sum_range (fun i => if i < s then 1 else 0), sum_on_prefix hs]
  simp

private theorem exists_rank {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ e : Fin n ≃ Fin n, ∀ u v, e u < e v ↔ f u < f v := by
  classical
  let S := univ.image f
  have hc : S.card = n := by simp [S, card_image_of_injective _ hf]
  let g : Fin n ≃ S :=
    Equiv.ofBijective (fun v => ⟨f v, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩) (by
      refine ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
      intro y
      obtain ⟨v, _, hv⟩ := mem_image.mp y.property
      exact ⟨v, Subtype.ext hv⟩)
  let o := S.orderIsoOfFin hc
  refine ⟨g.trans o.symm.toEquiv, fun u v => ?_⟩
  change o.symm (g u) < o.symm (g v) ↔ _
  exact o.symm.lt_iff_lt

private theorem rank_cut {n : ℕ} {P : Fin n → Prop}
    (hP : ∀ i j, i < j → P j → P i) :
    ∃ s ≤ n, ∀ i : Fin n, P i ↔ (i : ℕ) < s := by
  classical
  by_cases h : ∃ i : Fin n, ¬ P i
  · let H : ∃ a : ℕ, ∃ i : Fin n, (i : ℕ) = a ∧ ¬ P i := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, i, rfl, hi⟩
    obtain ⟨j, hj, hj'⟩ := Nat.find_spec H
    refine ⟨j, j.isLt.le, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra! hij
      rcases lt_or_eq_of_le hij with hlt | he
      · exact hj' (hP j i hlt hi)
      · exact hj' (Fin.ext he ▸ hi)
    · by_contra hni
      have hmin := Nat.find_min' H (show ∃ a : Fin n, (a : ℕ) = i ∧ ¬ P a from
        ⟨i, rfl, hni⟩)
      omega
  · exact ⟨n, le_rfl, fun i => ⟨fun _ => i.isLt, fun _ => by
      by_contra hi
      exact h ⟨i, hi⟩⟩⟩

private theorem long_times {n r s : ℕ} (rank : Fin n ≃ Fin n) (hs : s ≤ n)
    (pos : Job n r → ℕ)
    (hv : ∀ u v, pos (vertex u) ≤ pos (vertex v) ↔ rank u ≤ rank v)
    (hp : ∀ v, pos (vertex v) ≤ pos pivot ↔ (rank v : ℕ) < s)
    (hp' : ∀ v, pos pivot ≤ pos (vertex v) ↔ s ≤ (rank v : ℕ)) :
    idealAt pos pivot = pivotTime s ∧
      ∀ v, idealAt pos (vertex v) = vertexTime s (rank v) := by
  constructor
  · simp only [idealAt, hp, le_refl, ite_true, pivotTime]
    rw [sum_prefix_rank rank hs]
  · intro v
    simp only [idealAt, hv, hp', Fin.le_def, ← Nat.lt_succ_iff]
    rw [sum_prefix_rank rank (rank v).isLt]
    simp only [vertexTime]
    split_ifs <;> omega

private def due {n r : ℕ} (bad : Fin n → Fin n → Bool) (rank : Fin n ≃ Fin n) (s : ℕ) :
    Job n r → ℕ
  | .inl _ => pivotTime s
  | .inr (.inl v) | .inr (.inr (.inl (v, _))) => vertexTime s (rank v)
  | .inr (.inr (.inr (.inl (v, _)))) => max (pivotTime s) (vertexTime s (rank v))
  | .inr (.inr (.inr (.inr (u, v)))) =>
    let t := max (vertexTime s (rank u)) (vertexTime s (rank v))
    if bad u v then max (pivotTime s) t else t

private def baseDue {n r : ℕ} (rank : Fin n ≃ Fin n) (s : ℕ) : Job n r → ℕ :=
  due (fun _ _ => false) rank s

private theorem baseDue_sum {n r : ℕ} (rank : Fin n ≃ Fin n) (s : ℕ) :
    (∑ j : Job n r, baseDue rank s j) = baseCost n r s := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, baseDue, due, Bool.false_eq_true,
    ite_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have reindex (g : ℕ → ℕ) : (∑ v, g (rank v : ℕ)) = ∑ i ∈ range n, g i :=
    (rank.sum_comp (fun v : Fin n => g v)).trans (Fin.sum_univ_eq_sum_range g n)
  have hpair : (∑ u : Fin n, ∑ v : Fin n, max (vertexTime s (rank u)) (vertexTime s (rank v))) =
      ∑ i ∈ range n, ∑ j ∈ range n, max (vertexTime s i) (vertexTime s j) := by
    trans ∑ u : Fin n, ∑ j ∈ range n, max (vertexTime s (rank u)) (vertexTime s j)
    · exact sum_congr rfl fun u _ =>
        reindex (fun j => max (vertexTime s (rank u)) (vertexTime s j))
    exact reindex (fun i => ∑ j ∈ range n, max (vertexTime s i) (vertexTime s j))
  rw [hpair]
  simp only [← mul_sum, reindex (vertexTime s),
    reindex (fun i => max (pivotTime s) (vertexTime s i)), baseCost]
  ring

private theorem baseDue_le {n r s : ℕ} (rank : Fin n ≃ Fin n)
    (bad : Fin n → Fin n → Bool) (j : Job n r) :
    baseDue rank s j ≤ due bad rank s j := by
  rcases j with j | j | ⟨v, i⟩ | ⟨v, i⟩ | ⟨u, v⟩ <;>
    simp [baseDue, due]
  split <;> simp

private theorem due_eq_base_of_clique {n r s : ℕ} (rank : Fin n ≃ Fin n)
    (bad : Fin n → Fin n → Bool)
    (hc : ∀ u v, (rank u : ℕ) < s → (rank v : ℕ) < s → bad u v = false)
    (j : Job n r) :
    due bad rank s j = baseDue rank s j := by
  rcases j with j | j | ⟨v, i⟩ | ⟨v, i⟩ | ⟨u, v⟩ <;> simp [baseDue, due]
  by_cases hu : (rank u : ℕ) < s
  · by_cases hv : (rank v : ℕ) < s
    · simp [hc u v hu hv]
    · simp [((vertex_pivot_before s (rank v)).2 (by omega)).le]
  · simp [((vertex_pivot_before s (rank u)).2 (by omega)).le]

private theorem due_le_idealAt {n r s : ℕ} {bad : Fin n → Fin n → Bool}
    {pos : Job n r → ℕ} {rank : Fin n ≃ Fin n}
    (hl : idealAt pos pivot = pivotTime s ∧
      ∀ v, idealAt pos (vertex v) = vertexTime s (rank v))
    (hp : ∀ j i, i ∈ predecessors bad j → pos i < pos j) (j : Job n r) :
    due bad rank s j ≤ idealAt pos j := by
  have key {j i : Job n r} (h : i ∈ predecessors bad j) :
      idealAt pos i ≤ idealAt pos j := idealAt_mono (hp j i h).le
  rcases j with j | v | ⟨v, i⟩ | ⟨v, i⟩ | ⟨u, v⟩
  · obtain rfl := Subsingleton.elim j (0 : Fin 1)
    exact hl.1.ge
  · exact (hl.2 v).ge
  · rw [due, ← hl.2 v]
    exact key (i := vertex v) (by simp [predecessors, vertex])
  · rw [due, max_le_iff, ← hl.1, ← hl.2 v]
    exact ⟨key (by simp [predecessors]), key (by simp [predecessors])⟩
  · simp only [due]
    split <;> rename_i he
    · rw [max_le_iff, max_le_iff, ← hl.1, ← hl.2 u, ← hl.2 v]
      exact ⟨key (by simp [predecessors, he]), key (by simp [predecessors, he]),
        key (by simp [predecessors, he])⟩
    · rw [max_le_iff, ← hl.2 u, ← hl.2 v]
      exact ⟨key (by simp [predecessors, he]), key (by simp [predecessors, he])⟩

private theorem clique_of_cost {n a : ℕ} (hk : a + 2 ≤ n)
    (bad : Fin n → Fin n → Bool) (pos : Job n (2 * a + 1) → ℕ)
    (hi : Function.Injective pos)
    (hp : ∀ j i, i ∈ predecessors bad j → pos i < pos j)
    (hb : (∑ j, idealAt pos j) ≤ baseCost n (2 * a + 1) (a + 2)) :
    ∃ S : Finset (Fin n), S.card = a + 2 ∧ ∀ u ∈ S, ∀ v ∈ S, bad u v = false := by
  classical
  obtain ⟨rank, hRank⟩ := exists_rank (pos ∘ vertex) (hi.comp (by
    intro _ _ h
    exact Sum.inl.inj (Sum.inr.inj h)))
  obtain ⟨s, hs, hCut⟩ := rank_cut (P := fun i => pos (vertex (rank.symm i)) < pos pivot) (by
    intro i j hij hj
    apply lt_trans _ hj
    exact (hRank _ _).1 (by simpa using hij))
  have cuts (v : Fin n) : pos (vertex v) < pos pivot ↔ (rank v : ℕ) < s := by
    simpa using hCut (rank v)
  have hne (v : Fin n) : pos (vertex v) ≠ pos pivot := fun h =>
    by cases hi h
  have hlong := long_times rank hs pos
    (fun u v => by simpa only [Function.comp_apply, not_lt] using not_congr (hRank v u).symm)
    (fun v => (lt_iff_le_and_ne.trans (and_iff_left (hne v))).symm.trans (cuts v))
    (fun v => by simpa only [not_lt] using not_congr (cuts v))
  have hlower := due_le_idealAt hlong hp
  have hbase := sum_le_sum (s := univ) fun (j : Job n (2 * a + 1)) _ =>
    baseDue_le (s := s) rank bad j
  have hle := sum_le_sum (s := univ) fun j _ => hlower j
  rw [baseDue_sum] at hbase
  have hmin := baseCost_min hs hk
  have he : s = a + 2 := hmin.2 (hbase.trans (hle.trans hb))
  let S := univ.filter fun v : Fin n => (rank v : ℕ) < s
  have hcard : S.card = s := by
    rw [← sum_prefix_rank rank hs, ← sum_filter]
    simp [S]
  refine ⟨S, hcard.trans he, fun u hu v hv => ?_⟩
  have eqCost : (∑ j : Job n (2 * a + 1), baseDue rank s j) =
      ∑ j : Job n (2 * a + 1), due bad rank s j := by
    rw [baseDue_sum]
    exact hbase.antisymm (hle.trans (he.symm ▸ hb))
  have eqEach := (sum_eq_sum_iff_of_le (fun j _ => baseDue_le rank bad j)).mp eqCost
    (pairJob (r := 2 * a + 1) u v) (mem_univ _)
  have hu' := (pivot_vertex_before s (rank u)).2 (mem_filter.mp hu).2
  have hv' := (pivot_vertex_before s (rank v)).2 (mem_filter.mp hv).2
  have hlt := max_lt_iff.mpr ⟨hu', hv'⟩
  cases h : bad u v with
  | false => rfl
  | true =>
    simp only [baseDue, pairJob, due, h, Bool.false_eq_true, ite_false, ite_true,
      max_eq_left hlt.le] at eqEach
    omega

private def priority {n r : ℕ} (bad : Fin n → Fin n → Bool)
    (rank : Fin n ≃ Fin n) (s : ℕ) (j : Job n r) : ℕ :=
  2 * due bad rank s j + if idealLength j = 0 then 1 else 0

private theorem priority_of_pred {n r s : ℕ} {bad : Fin n → Fin n → Bool}
    {rank : Fin n ≃ Fin n} {i j : Job n r} (h : i ∈ predecessors bad j) :
    priority bad rank s i < priority bad rank s j := by
  rcases j with j | v | ⟨v, k⟩ | ⟨v, k⟩ | ⟨u, v⟩
  · simp [predecessors] at h
  · simp [predecessors] at h
  · simp only [predecessors, List.mem_singleton] at h
    subst i
    simp [priority, due, idealLength, vertex]
  · simp only [predecessors, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp [priority, due, idealLength, pivot]
    · simp [priority, due, idealLength, vertex]
  · cases hb : bad u v <;>
      simp only [predecessors, hb, Bool.false_eq_true, ite_false, ite_true,
        List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl <;> simp [priority, due, idealLength, vertex, hb]
    · rcases h with rfl | rfl | rfl <;> simp [priority, due, idealLength, pivot, vertex, hb]

private theorem idealAt_due_self {n r s : ℕ} (hs : s ≤ n)
    (bad : Fin n → Fin n → Bool) (rank : Fin n ≃ Fin n) (j : Job n r) :
    idealAt (due bad rank s) j = due bad rank s j := by
  let f : Job n r → ℕ := due bad rank s
  have hv (u v : Fin n) : f (vertex u) ≤ f (vertex v) ↔ rank u ≤ rank v :=
    (vertexTime_strictMono s).le_iff_le
  have hp (v : Fin n) : f (vertex v) ≤ f pivot ↔ (rank v : ℕ) < s := by
    change vertexTime s (rank v) ≤ pivotTime s ↔ _
    simpa only [not_lt, not_le] using not_congr (vertex_pivot_before s (rank v))
  have hp' (v : Fin n) : f pivot ≤ f (vertex v) ↔ s ≤ (rank v : ℕ) := by
    change pivotTime s ≤ vertexTime s (rank v) ↔ _
    simpa only [not_lt] using not_congr (pivot_vertex_before s (rank v))
  obtain ⟨h₀, h₁⟩ := long_times rank hs f hv hp hp'
  have he (u v : Job n r) (h : f u = f v) : idealAt f u = idealAt f v := by
    unfold idealAt
    rw [h]
  change idealAt f j = f j
  have hlong (v : Fin n) : idealAt f (vertex v) = f (vertex v) := h₁ v
  have hpivot : idealAt f pivot = f pivot := h₀
  have ha (u v : Job n r) (hu : idealAt f u = f u) (hv : idealAt f v = f v)
      (h : f j = max (f u) (f v)) : idealAt f j = f j := by
    rcases le_total (f u) (f v) with huv | hvu
    · have hh := h.trans (max_eq_right huv)
      exact (he _ _ hh).trans (hv.trans hh.symm)
    · have hh := h.trans (max_eq_left hvu)
      exact (he _ _ hh).trans (hu.trans hh.symm)
  rcases j with j | v | ⟨v, i⟩ | ⟨v, i⟩ | ⟨u, v⟩
  · obtain rfl := Subsingleton.elim j (0 : Fin 1)
    exact hpivot
  · exact hlong v
  · change idealAt f (singleJob v i) = f (vertex v)
    exact (he _ _ rfl).trans (hlong v)
  · exact ha pivot (vertex v) hpivot (hlong v) rfl
  · have ht := ha (vertex u) (vertex v) (hlong u) (hlong v)
    cases h : bad u v
    · apply ht
      simp [f, due, vertex, h]
    · rcases le_total (pivotTime s) (max (vertexTime s (rank u)) (vertexTime s (rank v)))
        with hle | hle
      · apply ht
        simp [f, due, vertex, h, max_eq_right hle]
      · have hh : f (.inr (.inr (.inr (.inr (u, v))))) = f pivot := by
          simp [f, due, pivot, h, max_eq_left hle]
        exact (he _ _ hh).trans (hpivot.trans hh.symm)

private theorem rank_of_clique {n : ℕ} (S : Finset (Fin n)) :
    ∃ rank : Fin n ≃ Fin n, ∀ v, v ∈ S ↔ (rank v : ℕ) < S.card := by
  classical
  let f (v : Fin n) := if v ∈ S then v.val else n + v.val
  obtain ⟨rank, h⟩ := exists_rank f (by
    intro u v he
    apply Fin.ext
    have hu := u.isLt
    have hv := v.isLt
    simp only [f] at he
    split_ifs at he <;> omega)
  obtain ⟨s, hs, hcut⟩ := rank_cut (P := fun i => rank.symm i ∈ S) (by
    intro i j hij hj
    by_contra hi
    have hlt := (h (rank.symm i) (rank.symm j)).1 (by simpa using hij)
    simp only [f, hi, hj, ite_true, ite_false] at hlt
    have := (rank.symm j).isLt
    omega)
  have he (v : Fin n) : v ∈ S ↔ (rank v : ℕ) < s := by
    simpa using hcut (rank v)
  have hc : S.card = s := by
    rw [← sum_prefix_rank rank hs, ← sum_filter]
    simp only [← he, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
  exact ⟨rank, hc.symm ▸ he⟩

/-! ### Encoding jobs and orders by natural numbers -/

open PrecedenceWeightedCompletion (WeightedCompletion WeightedCompletionStep)
open Cslib.Scheduling.SingleMachine (completionTime completionTime_cons_of_ne)

private def jobCount (n r : ℕ) : ℕ := 1 + (n + (n * r + (n * 8 + n * n)))

private def jobIndex (n r : ℕ) : Job n r ≃ Fin (jobCount n r) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
      finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

private def lengths (n r : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun j => (12 * idealLength ((jobIndex n r).symm j) + 2, 1)

private def precedence {n r : ℕ} (bad : Fin n → Fin n → Bool) : List (ℕ × ℕ) :=
  (List.ofFn fun j : Fin (jobCount n r) =>
    (predecessors bad ((jobIndex n r).symm j)).map fun i =>
      ((jobIndex n r i).val, j.val)).flatten

private theorem mem_precedence {n r u v : ℕ} (bad : Fin n → Fin n → Bool) :
    (u, v) ∈ precedence (r := r) bad ↔
      ∃ i j : Job n r, i ∈ predecessors bad j ∧ (jobIndex n r i).val = u ∧
        (jobIndex n r j).val = v := by
  simp only [precedence, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hij⟩
    obtain ⟨i, hi, hij⟩ := List.mem_map.mp hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    exact ⟨i, (jobIndex n r).symm j, hi, rfl, by simp⟩
  · rintro ⟨i, j, hi, rfl, rfl⟩
    exact ⟨_, ⟨jobIndex n r j, rfl⟩, List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩⟩

private def schedulingInstance {n r : ℕ} (bad : Fin n → Fin n → Bool) (s : ℕ) :
    PrecedenceUnitWeightCompletionInstance :=
  (lengths n r, precedence (r := r) bad,
    12 * baseCost n r s + jobCount n r * (jobCount n r + 1))

private theorem pred_ne {n r : ℕ} {bad : Fin n → Fin n → Bool}
    {i j : Job n r} (h : i ∈ predecessors bad j) : i ≠ j := by
  intro he
  subst i
  rcases j with j | v | ⟨v, k⟩ | ⟨v, k⟩ | ⟨u, v⟩
  · simp [predecessors] at h
  · simp [predecessors] at h
  · simp [predecessors, vertex] at h
  · simp [predecessors, pivot, vertex] at h
  · cases he : bad u v <;> simp [predecessors, he, pivot, vertex] at h

private theorem scheduling_wellFormed {n r : ℕ} (bad : Fin n → Fin n → Bool) (s : ℕ) :
    WellFormed (schedulingInstance (r := r) bad s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ hm
    obtain ⟨i, j, hp, rfl, rfl⟩ := (mem_precedence bad).mp hm
    simp only [schedulingInstance, lengths, List.length_ofFn]
    exact ⟨(jobIndex n r i).isLt, (jobIndex n r j).isLt,
      fun he => pred_ne hp ((jobIndex n r).injective (Fin.ext he))⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    simp
  · have h : 0 < jobCount n r := by simp [jobCount]
    exact Nat.add_pos_right _ (Nat.mul_pos h (Nat.succ_pos _))

private theorem fold_completion (p : ℕ → ℕ) (order : List ℕ) (h : order.Nodup) (t c : ℕ) :
    (order.foldl (fun (s : ℕ × ℕ) j => (s.1 + p j, s.2 + (s.1 + p j))) (t, c)).2 =
      c + order.length * t + (order.map (completionTime p order)).sum := by
  induction order generalizing t c with
  | nil => simp
  | cons i order ih =>
    obtain ⟨hm, hd⟩ := List.nodup_cons.mp h
    rw [List.foldl_cons, ih hd]
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Cslib.Scheduling.SingleMachine.completionTime_cons_self]
    have he : order.map (completionTime p (i :: order)) =
        order.map (fun j => p i + completionTime p order j) :=
      List.map_congr_left fun j hj => completionTime_cons_of_ne p _ (fun he => hm (he ▸ hj))
    rw [he, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    ring

private theorem completion_sum {N : ℕ} (p : ℕ → ℕ) {order : List ℕ}
    (hp : order.Perm (List.range N)) (j : ℕ) :
    completionTime p order j = ∑ i ∈ range N, if order.idxOf i ≤ order.idxOf j then p i else 0 := by
  have hset : (order.take (order.idxOf j + 1)).toFinset =
      (range N).filter (fun i => order.idxOf i ≤ order.idxOf j) := by
    ext i
    rw [mem_filter, mem_range, List.mem_toFinset]
    have hmem : i ∈ order ↔ i < N := hp.mem_iff.trans List.mem_range
    by_cases hi : i ∈ order
    · rw [List.mem_take_iff_idxOf_lt hi, and_iff_right (hmem.mp hi)]
      omega
    · exact iff_of_false (fun h => hi (List.mem_of_mem_take h)) (fun h => hi (hmem.mpr h.1))
  rw [completionTime, ← List.sum_toFinset _ ((hp.nodup_iff.mpr List.nodup_range).sublist
      (List.take_sublist _ _)), hset, sum_filter]

private theorem cost_eq_ideal {n r : ℕ} {order : List ℕ}
    (hp : order.Perm (List.range (jobCount n r))) :
    WeightedCompletion (lengths n r) order =
      12 * (∑ j : Job n r, idealAt (fun i => order.idxOf (jobIndex n r i).val) j) +
        jobCount n r * (jobCount n r + 1) := by
  classical
  let N := jobCount n r
  let id := jobIndex n r
  let p (j : ℕ) := 12 * idealLength (id.symm ⟨j % N, Nat.mod_lt _ (by simp [N, jobCount])⟩) + 2
  have hlen : order.length = N := by simpa using hp.length_eq
  have hd := hp.nodup_iff.mpr List.nodup_range
  have hi (j : ℕ) : j ∈ order → j < N := fun hj => List.mem_range.mp (hp.mem_iff.mp hj)
  have ht (j : ℕ) (hj : j ∈ order) (s : ℕ × ℕ) :
      WeightedCompletionStep (lengths n r) s j = (s.1 + p j, s.2 + (s.1 + p j)) := by
    have h : j < (lengths n r).length := by simpa [lengths] using hi j hj
    have hj' : j < jobCount n r := hi j hj
    simp [WeightedCompletionStep, lengths, p, id, N, hj', Nat.mod_eq_of_lt hj']
  unfold WeightedCompletion
  have fold (l : List ℕ) (hl : ∀ j ∈ l, j ∈ order) (s : ℕ × ℕ) :
      l.foldl (WeightedCompletionStep (lengths n r)) s =
        l.foldl (fun t j => (t.1 + p j, t.2 + (t.1 + p j))) s := by
    induction l generalizing s with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldl_cons, ht j (hl j (by simp))]
      exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _
  rw [fold order (fun _ h => h), fold_completion _ _ hd]
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [← List.sum_toFinset _ hd]
  have hset : order.toFinset = range N := by ext j; simp [N, hp.mem_iff]
  rw [hset, ← Fin.sum_univ_eq_sum_range, ← id.sum_comp]
  let pos (j : Job n r) := order.idxOf (id j).val
  have hm (j : Job n r) : (id j).val ∈ order := hp.mem_iff.mpr (List.mem_range.mpr (id j).isLt)
  let ix (j : Job n r) : Fin N := ⟨pos j, by rw [← hlen]; exact List.idxOf_lt_length_of_mem (hm j)⟩
  have hbij : Function.Bijective ix :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h =>
      id.injective (Fin.ext ((List.idxOf_inj (hm i)).mp (congrArg Fin.val h))), by
      simpa using Fintype.card_congr id⟩
  have hs (j : Job n r) :
      completionTime p order (id j).val = 12 * idealAt pos j + 2 * (pos j + 1) := by
    have hlt := List.idxOf_lt_length_of_mem (hm j)
    have hlen' : (order.take (pos j + 1)).length = pos j + 1 := by
      exact List.length_take.trans (Nat.min_eq_left (Nat.succ_le_of_lt hlt))
    have h := completion_sum (fun u => idealLength
      (id.symm ⟨u % N, Nat.mod_lt _ (by simp [N, jobCount])⟩)) hp (id j).val
    let q (u : ℕ) := idealLength (id.symm ⟨u % N, Nat.mod_lt _ (by simp [N, jobCount])⟩)
    have hq (u : Job n r) : q (id u).val = idealLength u := by
      unfold q
      rw [show (⟨(id u).val % N, _⟩ : Fin N) = id u from
        Fin.ext (Nat.mod_eq_of_lt (id u).isLt), Equiv.symm_apply_apply]
    let w (u : ℕ) := if order.idxOf u ≤ pos j then q u else 0
    have hsum : (∑ u ∈ range N, w u) = ∑ u : Job n r, w (id u) :=
      (Fin.sum_univ_eq_sum_range w N).symm.trans (id.sum_comp (fun i : Fin N => w i)).symm
    change completionTime q order (id j).val = ∑ u ∈ range N, w u at h
    rw [hsum] at h
    simp only [w, hq] at h
    have zeroShort (u : (Fin n × Fin r) ⊕ (Fin n × Fin 8) ⊕ (Fin n × Fin n)) :
        idealLength (Sum.inr (Sum.inr u) : Job n r) = 0 := by
      rcases u with u | u | u <;> rfl
    have he : (∑ u : Job n r, if pos u ≤ pos j then idealLength u else 0) = idealAt pos j := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [zeroShort, ite_self, sum_const_zero, add_zero, Fintype.sum_unique]
      change (if pos pivot ≤ pos j then 2 else 0) +
        (∑ v, if pos (vertex v) ≤ pos j then 1 else 0) = _
      exact Nat.add_comm ..
    change completionTime q order (id j).val =
      ∑ u : Job n r, if pos u ≤ pos j then idealLength u else 0 at h
    rw [he] at h
    rw [← h]
    let prefixJobs := order.take (pos j + 1)
    change (prefixJobs.map (fun u => 12 * q u + 2)).sum =
      12 * (prefixJobs.map q).sum + 2 * (pos j + 1)
    simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
      smul_eq_mul]
    rw [show prefixJobs.length = pos j + 1 from hlen']
    ring
  simp_rw [hs, sum_add_distrib, ← mul_sum]
  have hpos : (∑ j, (pos j + 1)) = triangular N :=
    ((Equiv.ofBijective ix hbij).sum_comp (fun i : Fin N => i.val + 1)).trans
      (Fin.sum_univ_eq_sum_range (fun i => i + 1) N)
  rw [hpos]
  exact congrArg (12 * (∑ j, idealAt pos j) + ·) (twice_triangular N)

private theorem scheduling_feasible {n a : ℕ} (hk : a + 2 ≤ n)
    (bad : Fin n → Fin n → Bool) :
    PrecedenceUnitWeightCompletionFeasible (schedulingInstance (r := 2 * a + 1) bad (a + 2)) ↔
      ∃ S : Finset (Fin n), S.card = a + 2 ∧ ∀ u ∈ S, ∀ v ∈ S, bad u v = false := by
  classical
  let r := 2 * a + 1
  let N := jobCount n r
  let id := jobIndex n r
  have hlen : (lengths n r).length = N := List.length_ofFn
  have hm {order : List ℕ} (hp : order.Perm (List.range N)) (i : Job n r) :
      (id i).val ∈ order := hp.mem_iff.mpr (List.mem_range.mpr (id i).isLt)
  constructor
  · rintro ⟨order, hperm, hp, hcost⟩
    change order.Perm (List.range (lengths n r).length) at hperm
    rw [hlen] at hperm
    let pos (i : Job n r) := order.idxOf (id i).val
    apply clique_of_cost hk bad pos (fun i j he =>
      id.injective (Fin.ext ((List.idxOf_inj (hm hperm i)).mp he)))
    · intro j i hij
      exact hp _ ((mem_precedence bad).mpr ⟨i, j, hij, rfl, rfl⟩)
    · change WeightedCompletion (lengths n r) order ≤
        12 * baseCost n r (a + 2) + N * (N + 1) at hcost
      rw [cost_eq_ideal hperm] at hcost
      change 12 * (∑ j, idealAt pos j) + N * (N + 1) ≤ _ at hcost
      change (∑ j : Job n r, idealAt pos j) ≤ baseCost n r (a + 2)
      omega
  · rintro ⟨S, hS, hc⟩
    obtain ⟨rank, hrank⟩ := rank_of_clique S
    rw [hS] at hrank
    have hcb (u v : Fin n) (hu : (rank u : ℕ) < a + 2) (hv : (rank v : ℕ) < a + 2) :
        bad u v = false := hc u ((hrank u).mpr hu) v ((hrank v).mpr hv)
    let key (i : ℕ) := priority bad rank (a + 2)
      (id.symm ⟨i % N, Nat.mod_lt _ (by simp [N, jobCount])⟩)
    have hkey (j : Job n r) : key (id j).val = priority bad rank (a + 2) j := by
      unfold key
      rw [show (⟨(id j).val % N, _⟩ : Fin N) = id j from
        Fin.ext (Nat.mod_eq_of_lt (id j).isLt), Equiv.symm_apply_apply]
    let cmp := fun i j => decide (key i ≤ key j)
    let order := (List.range N).mergeSort cmp
    have hperm : order.Perm (List.range N) := List.mergeSort_perm _ _
    have hsorted : order.Pairwise (fun i j => key i ≤ key j) := by
      simpa only [cmp, decide_eq_true_eq] using
        List.pairwise_mergeSort (le := cmp)
          (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
          (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
          (List.range N)
    let pos (j : Job n r) := order.idxOf (id j).val
    have hmono {i j : Job n r} (h : pos i ≤ pos j) :
        priority bad rank (a + 2) i ≤ priority bad rank (a + 2) j := by
      rcases lt_or_eq_of_le h with hlt | he
      · have h₁ := List.idxOf_lt_length_of_mem (hm hperm i)
        have h₂ := List.idxOf_lt_length_of_mem (hm hperm j)
        have hle := List.pairwise_iff_getElem.mp hsorted _ _ h₁ h₂ hlt
        rwa [List.getElem_idxOf, List.getElem_idxOf, hkey, hkey] at hle
      · have he' := id.injective (Fin.ext ((List.idxOf_inj (hm hperm i)).mp he))
        simp [he']
    refine ⟨order, ?_, ?_, ?_⟩
    · change order.Perm (List.range (lengths n r).length)
      rwa [hlen]
    · rintro ⟨i, j⟩ hp
      obtain ⟨u, v, huv, rfl, rfl⟩ := (mem_precedence bad).mp hp
      exact lt_of_not_ge fun h => (priority_of_pred (rank := rank) (s := a + 2) huv).not_ge
        (hmono h)
    · have hle (j : Job n r) : idealAt pos j ≤ due bad rank (a + 2) j := by
        rw [← idealAt_due_self hk]
        unfold idealAt
        apply Nat.add_le_add
        · apply sum_le_sum
          intro v _
          by_cases hv : pos (vertex v) ≤ pos j
          · have hh := hmono hv
            unfold priority at hh
            have h' : due (r := r) bad rank (a + 2) (vertex v) ≤ due bad rank (a + 2) j := by
              split_ifs at hh <;> omega
            simp [hv, h']
          · simp [hv]
        · by_cases hv : pos pivot ≤ pos j
          · have hh := hmono hv
            unfold priority at hh
            have h' : due (r := r) bad rank (a + 2) pivot ≤ due bad rank (a + 2) j := by
              split_ifs at hh <;> omega
            simp [hv, h']
          · simp [hv]
      have htotal : (∑ j : Job n r, idealAt pos j) ≤ baseCost n r (a + 2) := by
        rw [← baseDue_sum rank]
        exact sum_le_sum fun j _ => (hle j).trans_eq (due_eq_base_of_clique rank bad hcb j)
      change WeightedCompletion (lengths n r) order ≤ _
      rw [cost_eq_ideal hperm]
      change 12 * (∑ j, idealAt pos j) + N * (N + 1) ≤
        12 * baseCost n r (a + 2) + N * (N + 1)
      omega

/-! ### Polynomial-time enumeration of the jobs and precedence pairs -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Computability (encodeNat decodeNat)
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Polynomial (C X)

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

noncomputable section

private def padding (p : Polynomial ℕ) (ctx fuel : Bits) : Bits :=
  List.replicate ((Polynomial.X * p).eval ((delimit ctx).length + fuel.length)) false

private def tableState (p : Polynomial ℕ) (ctx fuel out : Bits) : Bits :=
  delimit ctx ++ (delimit fuel ++ (delimit (padding p ctx fuel) ++ out))

private def tableOut (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s))

private def tableStep (p : Polynomial ℕ) (emit : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let fuel := firstFrame (afterFrame s)
  let t := tableState p ctx fuel.tail (emit ctx fuel.tail.length ++ tableOut s)
  if fuel.isEmpty || decide (s.length < t.length) then s else t

private theorem polyTableState (p : Polynomial ℕ) {ctx fuel out : Bits → Bits}
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) (ho : IsPolyTime out) :
    IsPolyTime (fun s => tableState p (ctx s) (fuel s) (out s)) := by
  have hs := (polyAppend (hc.comp polyDelimit) hf).comp (polySize (X * p))
  simpa only [Function.comp_def, List.length_append, tableState, padding] using
    polyPack hc (polyPack hf (polyPack hs ho))

private theorem polyTableOut : IsPolyTime tableOut :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyTableStep (p : Polynomial ℕ) {emit : Bits → ℕ → Bits}
    (he : IsPolyTime (fun s => emit (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (tableStep p emit) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have hd := hf.comp polyTail
  have hout : IsPolyTime (fun s =>
      emit (firstFrame s) (firstFrame (afterFrame s)).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame hd).comp he
  have hn := polyTableState p polyFirstFrame hd (polyAppend hout polyTableOut)
  have hguard := (polyPair polyIdentity hn).comp polyLengthLe
  have hcond := IsPolyTime.combine Bool.or (hf.comp polyIsEmpty) (polyNotB hguard)
  convert polyIte hcond polyIdentity hn using 2 with x
  simp [tableStep, Function.comp_def]

private theorem tableStep_cons (p : Polynomial ℕ) (emit : Bits → ℕ → Bits)
    (h : ∀ ctx fuel : Bits,
      (emit ctx fuel.length).length ≤ p.eval ((delimit ctx).length + fuel.length))
    (ctx fuel out : Bits) (b : Bool) :
    tableStep p emit (tableState p ctx (b :: fuel) out) =
      tableState p ctx fuel (emit ctx fuel.length ++ out) := by
  let l := (delimit ctx).length + fuel.length
  have hpad : l * p.eval l + (emit ctx fuel.length).length ≤ (l + 1) * p.eval (l + 1) := by
    calc
      _ ≤ (l + 1) * p.eval l := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (h _ _) _
      _ ≤ _ := Nat.mul_le_mul_left _ (TM2Composition.eval_mono p (Nat.le_succ _))
  have ht : (tableState p ctx fuel (emit ctx fuel.length ++ out)).length ≤
      (tableState p ctx (b :: fuel) out).length := by
    simp only [tableState, padding, length_delimit, List.length_cons, List.length_replicate,
      List.length_append, Polynomial.eval_mul, Polynomial.eval_X]
    simp only [length_delimit, l, Nat.add_assoc] at hpad
    simp only [Nat.add_assoc]
    omega
  unfold tableStep
  simp only [tableState, tableOut, firstFrame_delimit, afterFrame_delimit,
    List.isEmpty_cons, Bool.false_or, List.tail_cons, decide_eq_true_eq]
  exact ite_eq_right (Nat.not_lt_of_ge ht)

private theorem table_iterate (p : Polynomial ℕ) (emit : Bits → ℕ → Bits)
    (h : ∀ ctx fuel : Bits,
      (emit ctx fuel.length).length ≤ p.eval ((delimit ctx).length + fuel.length))
    (ctx fuel out : Bits) (steps : ℕ) (hs : fuel.length ≤ steps) :
    tableOut ((tableStep p emit)^[steps] (tableState p ctx fuel out)) =
      (List.range fuel.length).flatMap (emit ctx) ++ out := by
  induction fuel generalizing out steps with
  | nil =>
    rw [Function.iterate_fixed (f := tableStep p emit) (by simp [tableStep, tableState])]
    simp [tableOut, tableState]
  | cons b fuel ih =>
    cases steps with
    | zero => simp at hs
    | succ k =>
      rw [Function.iterate_succ_apply, tableStep_cons p emit h,
        ih _ k (by simpa using hs), List.length_cons, List.range_succ]
      simp [List.append_assoc]

private theorem polyTable {emit : Bits → ℕ → Bits} {ctx fuel : Bits → Bits}
    (he : IsPolyTime (fun s => emit (firstFrame s) (afterFrame s).length))
    (hc : IsPolyTime ctx) (hf : IsPolyTime fuel) :
    IsPolyTime (fun s => (List.range (fuel s).length).flatMap (emit (ctx s))) := by
  obtain ⟨p, hp⟩ := he.length_bound
  have hi := (polyTableStep p he).iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, tableStep]
    split <;> rename_i h
    · omega
    · have hh := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true h)
      have hn := of_decide_eq_false hh.2
      omega)
  have H := ((polyTableState p hc hf (polyConst [])).comp hi).comp polyTableOut
  convert H using 2 with x
  have hh (c u : Bits) : (emit c u.length).length ≤ p.eval ((delimit c).length + u.length) := by
    simpa only [firstFrame_delimit, afterFrame_delimit, List.length_append] using
      hp (delimit c ++ u)
  simpa only [Function.comp_def, List.append_nil] using
    (table_iterate p emit hh (ctx x) (fuel x) [] _ (by
      simp only [tableState, length_bitEncode_bits, length_delimit, List.length_append]
      omega)).symm

private theorem polyNumeral : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  open Cslib.Complexity.Host in
  open Cslib.Complexity.PolynomialEncoding.UnaryNat in
  refine isPolyTime_reduction (c := component false) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (C 710 * X + C 306) rfl ?_
  intro x
  have hs : (x.map (fun _ => EmitSS.U)) = TM2Program.cnt EmitSS.U x.length := by
    simp [TM2Program.cnt, List.map_const']
  obtain ⟨v, S, hrun, hout, _⟩ := UnaryNat.run_raw x.length [] false
    (Function.update (fun _ => []) .A (x.map (fun _ => EmitSS.U)))
    (by rw [Function.update_self, hs]) rfl rfl rfl rfl
  exact ⟨v, S, by simpa using hrun, by simpa using hout⟩

private theorem polyAdd {a b : Bits → ℕ}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => encodeNat (a s + b s)) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeAdd ha hb

private theorem polyMul {a b : Bits → ℕ}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => encodeNat (a s * b s)) := by
  simpa only [Computability.decode_encodeNat] using polyEncodeMul ha hb

private theorem polyNumber {d : Bits → Bits} (hd : IsPolyTime d) :
    IsPolyTime (fun s => encodeNat (d s).length) := hd.comp polyNumeral

private theorem polyEmitConst (w : Bits) {fuel : Bits → Bits} (hf : IsPolyTime fuel) :
    IsPolyTime (fun x => (List.replicate (fuel x).length w).flatten) := by
  convert polyTable (emit := fun _ _ => w) (polyConst w) polyIdentity hf using 2 with x
  simp [List.flatMap_def, List.map_const']

private theorem polyLengthProduct {x y : Bits → Bits}
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => List.replicate ((x s).length * (y s).length) false) := by
  have hmono : IsPolyTime (fun s => List.replicate (y s).length false) := by
    simpa [Function.comp_def] using hy.comp (polySize X)
  have h := polyTable (emit := fun c _ => List.replicate (y c).length false)
    (polyFirstFrame.comp hmono) polyIdentity hx
  convert h using 2 with s
  simp [List.flatMap_def, List.map_const', List.flatten_replicate_replicate]

private def cutRun (initial : Bool) (b : Bool) : Bool × Bits :=
  (initial && b, if initial && b then [true] else [])

private def skipRun (initial : Bool) (b : Bool) : Bool × Bits :=
  (initial && b, if initial then [] else [b])

private def unary (s : Bits) := scan cutRun (fun _ => []) true s
private def tailRun (s : Bits) := scan skipRun (fun _ => []) true s

private theorem unary_read (k : ℕ) (t : Bits) :
    unary (List.replicate k true ++ false :: t) = List.replicate k true := by
  induction k with
  | zero => induction t <;> simp_all [unary, scan, cutRun]
  | succ k ih =>
    rw [List.replicate_succ]
    exact congrArg (true :: ·) ih

private theorem tailRun_read (k : ℕ) (t : Bits) :
    tailRun (List.replicate k true ++ false :: t) = t := by
  induction k with
  | zero =>
    have hh (u : Bits) : scan skipRun (fun _ => []) false u = u := by
      induction u <;> simp_all [scan, skipRun]
    simp [tailRun, scan, skipRun, hh]
  | succ k ih =>
    rw [List.replicate_succ]
    exact ih

private theorem polyUnary : IsPolyTime unary := polyScan _ _ _
private theorem polyTailRun : IsPolyTime tailRun := polyScan _ _ _

private def boundValue (n k r c d e : ℕ) : ℕ :=
  let N := jobCount n r
  let t := 3 * n * (n + 1)
  2 * ((r + 1) * (t + 12 * c) + 6 * (k + 2) +
    8 * (t + 12 * n + 3 * k * d) + n * (n + 1) * (4 * e + 3) + 12 * c * (n + k)) +
    N * (N + 1)

private theorem boundValue_correct {n s r : ℕ} (hs : s ≤ n) (hp : 0 < n) :
    boundValue n s r (n - s) (s - 1) (n - 1) =
      12 * baseCost n r s + jobCount n r * (jobCount n r + 1) := by
  have h₁ := sum_vertexTime hs
  have h₂ := sum_pivot_max hs
  have h₃ := sum_pair_max hs
  have h₄ := twice_triangular n
  have h₅ := twice_triangular s
  have h₆ := six_pairSum n
  have h₇ : n - s + s = n := Nat.sub_add_cancel hs
  have h₈ : n - 1 + 1 = n := Nat.sub_add_cancel hp
  have h₉ : s * (s - 1) + s = s * s := by
    cases s with
    | zero => simp
    | succ s => simp [Nat.mul_succ]
  simp only [boundValue, baseCost]
  unfold pivotTime at h₂ ⊢
  have he :
      6 * (∑ i ∈ range n, vertexTime s i) = 3 * n * (n + 1) + 12 * (n - s) := by
    nlinarith
  rw [← he]
  nlinarith

private def copies (a : Bits) : Bits := List.replicate (2 * a.length + 1) false

private theorem polyCopies : IsPolyTime copies := by
  convert polySize (C 2 * X + 1) using 2 with x
  simp [copies, Polynomial.eval_add, Polynomial.eval_mul]

private def shortCount (n r : Bits) : Bits :=
  List.replicate (n.length * r.length + (n.length * 8 + n.length * n.length)) false

private theorem polyShortCount {n r : Bits → Bits} (hn : IsPolyTime n) (hr : IsPolyTime r) :
    IsPolyTime (fun x => shortCount (n x) (r x)) := by
  simpa only [shortCount, List.replicate_add, List.length_replicate] using
    polyAppend (polyLengthProduct hn hr)
      (polyAppend (polyLengthProduct hn (polyConst (List.replicate 8 false)))
        (polyLengthProduct hn hn))

private def isMatch (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))

private theorem polyMatch :
    IsPolyTime (fun s => isMatch (firstFrame s) (afterFrame s)) :=
  IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private def isListed (es : Bits) (u v : ℕ) : Bool :=
  anyF isMatch (delimit (encodeNat u) ++ encodeNat v) es

private theorem polyIsListed {e : Bits → Bits} {u v : Bits → ℕ} (he : IsPolyTime e)
    (hu : IsPolyTime (fun x => encodeNat (u x))) (hv : IsPolyTime (fun x => encodeNat (v x))) :
    IsPolyTime (fun s => isListed (e s) (u s) (v s)) :=
  polyAnyF (P := isMatch) polyMatch (polyPack hu hv) he

private theorem isListed_encode (es : List (ℕ × ℕ)) (u v : ℕ) :
    isListed (bitEncode es) u v = true ↔ (u, v) ∈ es := by
  unfold isListed
  rw [anyF_decode (Q := fun p => decide ((u, v) = p)) (bitDecode_bitEncode es)]
  · simp
  · intro b p hd
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
    have e₁ : decodeNat (firstFrame b) = p.1 := Option.some.inj h₁
    have e₂ : decodeNat (afterFrame b) = p.2 := Option.some.inj h₂
    simp [isMatch, e₁, e₂, Computability.decode_encodeNat, Prod.ext_iff]

private def forbidden (es : Bits) (u v : ℕ) : Bool :=
  !(decide (u = v) || isListed es u v || isListed es v u)

private theorem polyForbidden {e : Bits → Bits} {u v : Bits → ℕ} (he : IsPolyTime e)
    (hu : IsPolyTime (fun x => encodeNat (u x))) (hv : IsPolyTime (fun x => encodeNat (v x))) :
    IsPolyTime (fun s => forbidden (e s) (u s) (v s)) := by
  have h := polyNatEq hu hv
  simp only [Computability.decode_encodeNat] at h
  exact polyNotB (IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or h (polyIsListed he hu hv)) (polyIsListed he hv hu))

private inductive ArcKind | single | joint | pair

private def singleIndex (n r u v : ℕ) := 1 + (n + (u * r + v))
private def jointIndex (n r u v : ℕ) := 1 + (n + (n * r + (u * 8 + v)))
private def pairIndex (n r u v : ℕ) := 1 + (n + (n * r + (n * 8 + (u * n + v))))

private def arcBlock (kind : ArcKind) (n r : ℕ) (es : Bits) (u v : ℕ) : List (ℕ × ℕ) :=
  match kind with
  | .single => [(u + 1, singleIndex n r u v)]
  | .joint => [(0, jointIndex n r u v), (u + 1, jointIndex n r u v)]
  | .pair =>
    let i := pairIndex n r u v
    (if forbidden es u v then [(0, i)] else []) ++ [(u + 1, i), (v + 1, i)]

private def arcList (n r : ℕ) (es : Bits) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun u => (List.range r).flatMap (arcBlock .single n r es u)) ++
  (List.range n).flatMap (fun u => (List.range 8).flatMap (arcBlock .joint n r es u)) ++
  (List.range n).flatMap (fun u => (List.range n).flatMap (arcBlock .pair n r es u))

private theorem polyGrid {emit : Bits → ℕ → ℕ → Bits} {ctx rows cols : Bits → Bits}
    (he : IsPolyTime (fun s => emit (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)).length (afterFrame s).length))
    (hc : IsPolyTime ctx) (hr : IsPolyTime rows) (hs : IsPolyTime cols) :
    IsPolyTime (fun x => (List.range (rows x).length).flatMap fun u =>
      (List.range (cols x).length).flatMap (emit (ctx x) u)) := by
  have hi := polyTable (emit := fun c v => emit (firstFrame c) (afterFrame c).length v) he
    (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)
  have hi' : IsPolyTime (fun s => (List.range (afterFrame (firstFrame s)).length).flatMap
      (emit (firstFrame (firstFrame s)) (afterFrame s).length)) := by
    simpa only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit] using hi
  simpa only [firstFrame_delimit, afterFrame_delimit] using
    polyTable (emit := fun c u =>
      (List.range (afterFrame c).length).flatMap (emit (firstFrame c) u))
      hi' (polyPack hc hs) hr

private def arcFrame (u v : ℕ) : Bits := delimit (bitEncode ((u, v) : ℕ × ℕ))

private theorem polyArcFrame {u v : Bits → ℕ} (hu : IsPolyTime (fun s => encodeNat (u s)))
    (hv : IsPolyTime (fun s => encodeNat (v s))) :
    IsPolyTime (fun s => arcFrame (u s) (v s)) :=
  (polyPack hu hv).comp polyDelimit

private theorem polyArcBlock (kind : ArcKind) :
    IsPolyTime fun s =>
      let c := firstFrame (firstFrame s)
      bitEncode (arcBlock kind (firstFrame c).length (firstFrame (afterFrame c)).length
        (afterFrame (afterFrame c)) (afterFrame (firstFrame s)).length (afterFrame s).length) := by
  have hc := polyFirstFrame.comp polyFirstFrame
  have hn := polyNumber (hc.comp polyFirstFrame)
  have hr := polyNumber ((hc.comp polyAfterFrame).comp polyFirstFrame)
  have he := (hc.comp polyAfterFrame).comp polyAfterFrame
  have hu := polyNumber (polyFirstFrame.comp polyAfterFrame)
  have hv := polyNumber polyAfterFrame
  have h0 := polyConst (encodeNat 0)
  have h1 := polyConst (encodeNat 1)
  have h8 := polyConst (encodeNat 8)
  have hu1 := polyAdd hu h1
  have hv1 := polyAdd hv h1
  cases kind with
  | single =>
    have hi := polyAdd h1 (polyAdd hn (polyAdd (polyMul hu hr) hv))
    simpa [arcBlock, singleIndex, arcFrame, bitEncode_eq_flatMap] using polyArcFrame hu1 hi
  | joint =>
    have hi := polyAdd h1 (polyAdd hn (polyAdd (polyMul hn hr) (polyAdd (polyMul hu h8) hv)))
    simpa [arcBlock, jointIndex, arcFrame, bitEncode_eq_flatMap] using
      polyAppend (polyArcFrame h0 hi) (polyArcFrame hu1 hi)
  | pair =>
    have hi := polyAdd h1 (polyAdd hn (polyAdd (polyMul hn hr)
      (polyAdd (polyMul hn h8) (polyAdd (polyMul hu hn) hv))))
    have hb := polyForbidden he hu hv
    have hpre := polyIte hb (polyArcFrame h0 hi) (polyConst [])
    have hlast := polyAppend (polyArcFrame hu1 hi) (polyArcFrame hv1 hi)
    convert polyAppend hpre hlast using 2 with s
    simp only [arcBlock, pairIndex, arcFrame, Function.comp_apply]
    split <;> simp [bitEncode_eq_flatMap]

private theorem polyArcList {n r es : Bits → Bits} (hn : IsPolyTime n)
    (hr : IsPolyTime r) (he : IsPolyTime es) :
    IsPolyTime (fun s => bitEncode (arcList (n s).length (r s).length (es s))) := by
  let ctx (s : Bits) := delimit (n s) ++ (delimit (r s) ++ es s)
  have hc : IsPolyTime ctx := polyPack hn (polyPack hr he)
  have h (kind : ArcKind) (cols : Bits → Bits) (hcol : IsPolyTime cols) :
      IsPolyTime (fun s => (List.range (n s).length).flatMap fun u =>
        (List.range (cols s).length).flatMap
          fun v => bitEncode (arcBlock kind (n s).length (r s).length (es s) u v)) := by
    simpa only [ctx, firstFrame_delimit, afterFrame_delimit] using
      polyGrid (emit := fun c u v => bitEncode (arcBlock kind (firstFrame c).length
        (firstFrame (afterFrame c)).length (afterFrame (afterFrame c)) u v))
        (polyArcBlock kind) hc hn hcol
  simpa only [arcList, bitEncode_eq_flatMap,
    List.flatMap_append, List.flatMap_assoc, List.length_replicate, List.append_assoc] using
    polyAppend (h .single r hr) (polyAppend (h .joint (fun _ => List.replicate 8 false)
      (polyConst _)) (h .pair n hn))

private def numericLengths (n r : ℕ) : List (ℕ × ℕ) :=
  (26, 1) :: (List.replicate n (14, 1) ++ List.replicate (n * r + (n * 8 + n * n)) (2, 1))

private theorem polyLengths {n r : Bits → Bits} (hn : IsPolyTime n) (hr : IsPolyTime r) :
    IsPolyTime (fun s => bitEncode (numericLengths (n s).length (r s).length)) := by
  have hl := polyEmitConst (delimit (bitEncode ((14, 1) : ℕ × ℕ))) hn
  have hs := polyEmitConst (delimit (bitEncode ((2, 1) : ℕ × ℕ))) (polyShortCount hn hr)
  simpa [numericLengths, shortCount, bitEncode_eq_flatMap,
    List.flatMap_def, List.map_const'] using
    polyAppend (polyConst (delimit (bitEncode ((26, 1) : ℕ × ℕ)))) (polyAppend hl hs)

private theorem polyBoundValue {n k r c d e : Bits → Bits} (hn : IsPolyTime n)
    (hk : IsPolyTime k) (hr : IsPolyTime r) (hc : IsPolyTime c) (hd : IsPolyTime d)
    (he : IsPolyTime e) :
    IsPolyTime (fun s => encodeNat (boundValue (n s).length (k s).length (r s).length
      (c s).length (d s).length (e s).length)) := by
  have hn := polyNumber hn
  have hk := polyNumber hk
  have hr := polyNumber hr
  have hc := polyNumber hc
  have hd := polyNumber hd
  have he := polyNumber he
  have h1 := polyConst (encodeNat 1)
  have h2 := polyConst (encodeNat 2)
  have h3 := polyConst (encodeNat 3)
  have h4 := polyConst (encodeNat 4)
  have h6 := polyConst (encodeNat 6)
  have h8 := polyConst (encodeNat 8)
  have h12 := polyConst (encodeNat 12)
  have hN := polyAdd h1 (polyAdd hn (polyAdd (polyMul hn hr)
    (polyAdd (polyMul hn h8) (polyMul hn hn))))
  have hup := polyAdd hn h1
  have ht := polyMul (polyMul h3 hn) hup
  exact polyAdd (polyMul h2 (polyAdd
    (polyAdd (polyAdd (polyAdd
      (polyMul (polyAdd hr h1) (polyAdd ht (polyMul h12 hc)))
      (polyMul h6 (polyAdd hk h2)))
      (polyMul h8 (polyAdd (polyAdd ht (polyMul h12 hn)) (polyMul (polyMul h3 hk) hd))))
      (polyMul (polyMul hn hup) (polyAdd (polyMul h4 he) h3)))
      (polyMul (polyMul h12 hc) (polyAdd hn hk))))
    (polyMul hN (polyAdd hN h1))

/-! ### Correctness of the serialized instance -/

private theorem pivot_index (n r : ℕ) : (jobIndex n r pivot).val = 0 := rfl

private theorem vertex_index {n r : ℕ} (v : Fin n) :
    (jobIndex n r (vertex v)).val = v.val + 1 := by
  change 1 + v.val = v.val + 1
  omega

private theorem single_index {n r : ℕ} (u : Fin n) (v : Fin r) :
    (jobIndex n r (singleJob u v)).val = singleIndex n r u v := by
  change 1 + (n + (v.val + r * u.val)) = _
  unfold singleIndex
  ring

private theorem joint_index {n r : ℕ} (u : Fin n) (v : Fin 8) :
    (jobIndex n r (jointJob u v)).val = jointIndex n r u v := by
  change 1 + (n + (n * r + (v.val + 8 * u.val))) = _
  unfold jointIndex
  ring

private theorem pair_index {n r : ℕ} (u v : Fin n) :
    (jobIndex n r (pairJob u v)).val = pairIndex n r u v := by
  change 1 + (n + (n * r + (n * 8 + (v.val + n * u.val)))) = _
  unfold pairIndex
  ring

private theorem lengths_eq_numeric (n r : ℕ) : lengths n r = numericLengths n r := by
  apply List.ext_getElem
  · simp [lengths, numericLengths, jobCount, Nat.add_comm, Nat.add_left_comm]
  intro i hi hj
  let f := jobIndex n r
  obtain ⟨j, he⟩ := f.surjective ⟨i, by simpa [lengths] using hi⟩
  have hn : (f j).val = i := congrArg Fin.val he
  simp only [lengths, List.getElem_ofFn]
  change (12 * idealLength (f.symm ⟨i, _⟩) + 2, 1) = _
  rw [← he, Equiv.symm_apply_apply]
  have later (h : n < i) : (numericLengths n r)[i] = (2, 1) := by
    have hi' : i ≠ 0 := by omega
    cases i with
    | zero => exact (hi' rfl).elim
    | succ j =>
      simp only [numericLengths, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  rcases j with j | v | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · obtain rfl := Subsingleton.elim j (0 : Fin 1)
    have h : i = 0 := hn.symm.trans (pivot_index n r)
    subst i
    rfl
  · change (14, 1) = _
    have hv := (vertex_index (r := r) v).symm.trans hn
    subst i
    simp only [← hv]
    simp only [numericLengths, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simpa only [List.length_replicate] using v.isLt),
      List.getElem_replicate]
  · change (2, 1) = _
    have hn := (single_index (r := r) u v).symm.trans hn
    exact (later (by unfold singleIndex at hn; omega)).symm
  · change (2, 1) = _
    have hn := (joint_index (r := r) u v).symm.trans hn
    exact (later (by unfold jointIndex at hn; omega)).symm
  · change (2, 1) = _
    have hn := (pair_index (r := r) u v).symm.trans hn
    exact (later (by unfold pairIndex at hn; omega)).symm

private theorem arcList_mem {n r : ℕ} (es : Bits) (e : ℕ × ℕ) :
    e ∈ arcList n r es ↔ e ∈ precedence (n := n) (r := r) (fun u v => forbidden es u v) := by
  obtain ⟨x, y⟩ := e
  rw [mem_precedence]
  simp only [arcList, List.mem_append, List.mem_flatMap, List.mem_range, or_assoc]
  constructor
  · rintro (⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩)
    · let j : Job n r := singleJob ⟨u, hu⟩ ⟨v, hv⟩
      simp only [arcBlock, List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨vertex ⟨u, hu⟩, j, by simp [j, singleJob, predecessors],
        (vertex_index _).trans h.1.symm, (single_index _ _).trans h.2.symm⟩
    · let j : Job n r := jointJob ⟨u, hu⟩ ⟨v, hv⟩
      simp only [arcBlock, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with h | h
      · exact ⟨pivot, j, by simp [j, jointJob, predecessors], h.1.symm,
          (joint_index _ _).trans h.2.symm⟩
      · exact ⟨vertex ⟨u, hu⟩, j, by simp [j, jointJob, predecessors],
          (vertex_index _).trans h.1.symm, (joint_index _ _).trans h.2.symm⟩
    · let j : Job n r := pairJob ⟨u, hu⟩ ⟨v, hv⟩
      by_cases hb : forbidden es u v = true
      · simp only [arcBlock, hb, ite_true, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h | h
        · exact ⟨pivot, j, by simp [j, pairJob, predecessors, hb], h.1.symm,
            (pair_index _ _).trans h.2.symm⟩
        · exact ⟨vertex ⟨u, hu⟩, j, by simp [j, pairJob, predecessors, hb],
            (vertex_index _).trans h.1.symm, (pair_index _ _).trans h.2.symm⟩
        · exact ⟨vertex ⟨v, hv⟩, j, by simp [j, pairJob, predecessors, hb],
            (vertex_index _).trans h.1.symm, (pair_index _ _).trans h.2.symm⟩
      · have hf : forbidden es u v = false := Bool.eq_false_of_not_eq_true hb
        simp only [arcBlock, hf, Bool.false_eq_true, ite_false, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h
        · exact ⟨vertex ⟨u, hu⟩, j, by simp [j, pairJob, predecessors, hb],
            (vertex_index _).trans h.1.symm, (pair_index _ _).trans h.2.symm⟩
        · exact ⟨vertex ⟨v, hv⟩, j, by simp [j, pairJob, predecessors, hb],
            (vertex_index _).trans h.1.symm, (pair_index _ _).trans h.2.symm⟩
  · rintro ⟨i, j, hi, rfl, rfl⟩
    rcases j with j | j | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
    · simp [predecessors] at hi
    · simp [predecessors] at hi
    · left
      refine ⟨u, u.isLt, v, v.isLt, ?_⟩
      replace hi : i = vertex u := by simpa only [predecessors, List.mem_singleton] using hi
      subst i
      simp [arcBlock, vertex_index, ← singleJob.eq_def, single_index]
    · right; left
      refine ⟨u, u.isLt, v, v.isLt, ?_⟩
      simp only [predecessors, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;>
        simp [arcBlock, pivot_index, vertex_index, ← jointJob.eq_def, joint_index]
    · right; right
      refine ⟨u, u.isLt, v, v.isLt, ?_⟩
      cases hb : forbidden es u v <;>
        simp only [predecessors, hb, Bool.false_eq_true, ite_false, ite_true,
          List.mem_cons, List.not_mem_nil, or_false] at hi
      · rcases hi with rfl | rfl <;>
          simp [arcBlock, hb, vertex_index, ← pairJob.eq_def, pair_index]
      · rcases hi with rfl | rfl | rfl <;>
          simp [arcBlock, hb, pivot_index, vertex_index, ← pairJob.eq_def, pair_index]

private def built (n k r c d e : ℕ) (es : Bits) : Bits :=
  delimit (bitEncode (numericLengths n r)) ++
    (delimit (bitEncode (arcList n r es)) ++ encodeNat (boundValue n k r c d e))

private theorem built_accepts {n a : ℕ} (hk : a + 2 ≤ n) (es : Bits) :
    precedenceUnitWeightCompletionDec
      (built n (a + 2) (2 * a + 1) (n - (a + 2)) (a + 2 - 1) (n - 1) es) = true ↔
      ∃ S : Finset (Fin n), S.card = a + 2 ∧
        ∀ u ∈ S, ∀ v ∈ S, forbidden es u v = false := by
  let r := 2 * a + 1
  let k := a + 2
  let bad (u v : Fin n) := forbidden es u v
  let K := 12 * baseCost n r k + jobCount n r * (jobCount n r + 1)
  let i : PrecedenceUnitWeightCompletionInstance := (lengths n r, arcList n r es, K)
  have he : built n k r (n - k) (k - 1) (n - 1) es = bitEncode i := by
    rw [built, boundValue_correct (s := k) hk (by omega : 0 < n), ← lengths_eq_numeric]
    rfl
  have hw : WellFormed i := by
    have h := scheduling_wellFormed (r := r) bad k
    refine ⟨?_, h.2⟩
    intro p hp
    exact h.1 p ((arcList_mem es p).mp hp)
  change precedenceUnitWeightCompletionDec (built n k r (n - k) (k - 1) (n - 1) es) = true ↔ _
  rw [he]
  simp only [precedenceUnitWeightCompletionDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  rw [← scheduling_feasible hk bad]
  simp only [PrecedenceUnitWeightCompletionFeasible,
    PrecedenceWeightedCompletion.PrecedenceWeightedCompletionFeasible, i, schedulingInstance, K,
    arcList_mem, r, k, bad]

private def acceptedWord : Bits :=
  bitEncode (([(2, 1)], [], 2) : PrecedenceUnitWeightCompletionInstance)

private theorem acceptedWord_true : precedenceUnitWeightCompletionDec acceptedWord = true := by
  simp only [acceptedWord, precedenceUnitWeightCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by simp [WellFormed, PrecedenceWeightedCompletion.WellFormed],
    [0], by decide, by simp, ?_⟩
  decide

private def convertGraph (x : Bits) : Bits :=
  let dense := cliqueToDensest x
  let k := unary x
  let n := unary (tailRun x)
  if dense.isEmpty || decide (n.length < k.length) then []
  else if k.length < 2 then acceptedWord
  else built n.length k.length (copies k.tail.tail).length (unary (isToVc x)).length
    k.tail.length n.tail.length (firstFrame (afterFrame dense))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hk := polyUnary
  have hn := polyTailRun.comp polyUnary
  have hd := isPolyTime_cliqueToDensest
  have hr := ((hk.comp polyTail).comp polyTail).comp polyCopies
  have hc := isPolyTime_isToVc.comp polyUnary
  have hes := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hbound := polyBoundValue hn hk hr hc (hk.comp polyTail) (hn.comp polyTail)
  have hinst := polyPack (polyLengths hn hr) (polyPack (polyArcList hn hr hes) hbound)
  have hlt := polyNatLt (polyNumber hn) (polyNumber hk)
  have hsmall := polyNatLt (polyNumber hk) (polyConst (encodeNat 2))
  simp only [Computability.decode_encodeNat] at hlt hsmall
  have hcheck := IsPolyTime.combine Bool.or (hd.comp polyIsEmpty) hlt
  convert polyIte hcheck (polyConst []) (polyIte hsmall (polyConst acceptedWord) hinst)
    using 2 with x
  simp only [convertGraph, built, decide_eq_true_eq, Function.comp_apply]

private theorem edge_or_diagonal {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (u v : Fin n) :
    forbidden (bitEncode (edgesOfBits n bits)) u v = false ↔
      u = v ∨ (toGraph n bits).Adj u v := by
  classical
  change (!(decide (u.val = v.val) || isListed _ _ _ || isListed _ _ _)) = false ↔ _
  rw [Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_true]
  simp only [decide_eq_true_eq, isListed_encode]
  let Z := (pairs n).zip bits
  have hkeys : Z.map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have hnd : (Z.map Prod.fst).Nodup := by rw [hkeys]; exact pairs_nodup n
  have hmarked (p : ℕ × ℕ) : p ∈ edgesOfBits n bits ↔ (p, true) ∈ Z := by
    simp only [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
      List.mem_filterMap]
    constructor
    · rintro ⟨⟨q, b⟩, hq, he⟩
      cases b <;> simp at he
      simpa [he] using hq
    · exact fun hp => ⟨(p, true), hp, rfl⟩
  have horient (p : ℕ × ℕ) (hp : p ∈ edgesOfBits n bits) : p.1 < p.2 := by
    have hh : p ∈ Z.map Prod.fst := List.mem_map.mpr ⟨_, (hmarked p).mp hp, rfl⟩
    rw [hkeys] at hh
    exact (mem_pairs.mp hh).1
  have increasing (p q : Fin n) (hp : p < q) :
      ((p.val, q.val) ∈ edgesOfBits n bits ∨ (q.val, p.val) ∈ edgesOfBits n bits) ↔
        (toGraph n bits).Adj p q := by
    have hp' : p.val < q.val := hp
    have hk : (p.val, q.val) ∈ Z.map Prod.fst := by
      rw [hkeys]
      exact mem_pairs.mpr ⟨hp', q.isLt⟩
    obtain ⟨⟨key, b⟩, hz, he : key = (p.val, q.val)⟩ := List.mem_map.mp hk
    subst key
    have hread : adjBits n bits p q = b := by
      rw [adjBits, min_eq_left hp'.le, max_eq_right hp'.le,
        KGVerify.lookup_of_mem hnd hz]
      rfl
    have hiff : (p.val, q.val) ∈ edgesOfBits n bits ↔ b = true := by
      rw [hmarked]
      exact ⟨fun h => Option.some.inj
        ((KGVerify.lookup_of_mem hnd hz).symm.trans (KGVerify.lookup_of_mem hnd h)),
        fun h => h ▸ hz⟩
    have hn : (q.val, p.val) ∉ edgesOfBits n bits := fun h => hp'.not_gt (horient _ h)
    simp [hiff, hn, toGraph, hp.ne, hread]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simpa [Fin.ext_iff, huv.ne, Fin.val_ne_of_ne huv.ne, or_assoc] using increasing u v huv
  · simp
  · simpa [Fin.ext_iff, hvu.ne, Fin.val_ne_of_ne hvu.ne, Fin.val_ne_of_ne hvu.ne.symm,
      or_comm, (toGraph n bits).adj_comm v u] using increasing v u hvu

private theorem clique_iff_no_forbidden {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    (∃ S : Finset (Fin n), (toGraph n bits).IsNClique k S) ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, forbidden (bitEncode (edgesOfBits n bits)) u v = false := by
  simp only [SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨S, hc, hcard⟩
    refine ⟨S, hcard, fun u hu v hv => (edge_or_diagonal hb u v).mpr ?_⟩
    by_cases he : u = v
    · exact Or.inl he
    · exact Or.inr (hc hu hv he)
  · rintro ⟨S, hcard, hc⟩
    exact ⟨S, fun u hu v hv hne => ((edge_or_diagonal hb u v).mp
      (hc u hu v hv)).resolve_left hne, hcard⟩

private theorem convertGraph_correct (x : Bits) :
    cliqueDec x = precedenceUnitWeightCompletionDec (convertGraph x) := by
  have empty_false : precedenceUnitWeightCompletionDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none (P := fun _ k G => ∃ S, G.IsNClique k S) hx]
    simp [convertGraph, cliqueToDensest, hx, empty_false]
  | some g =>
    obtain ⟨k, n, bits⟩ := g
    obtain rfl := decodeKG_eq_some_iff.mp hx
    simp only [convertGraph, cliqueToDensest, decodeKG_encodeKG]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, ite_true]
      have hdense :
          bitEncode ((n, edgesOfBits n bits, k, k.choose 2) : ℕ × List (ℕ × ℕ) × ℕ × ℕ) =
            delimit (encodeNat n) ++
              (delimit (bitEncode (edgesOfBits n bits)) ++
                (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
      rw [hdense]
      have hne (u r : Bits) : (delimit u ++ r).isEmpty = false := by cases u <;> rfl
      simp only [hne, Bool.false_or, encodeKG, unary_read, tailRun_read, List.length_replicate,
        afterFrame_delimit, firstFrame_delimit, decide_eq_true_eq]
      by_cases hkn : k ≤ n
      · rw [ite_eq_right (Nat.not_lt_of_ge hkn)]
        apply Bool.eq_iff_iff.mpr
        change cliqueDec (encodeKG k n bits) = true ↔ _
        rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
        have hc (z : ℕ) : (List.replicate z true).tail.length = z - 1 := by simp
        cases k with
        | zero =>
          simpa only [Nat.zero_lt_succ, ite_true, acceptedWord_true, iff_true] using
            (show ∃ S, (toGraph n bits).IsNClique 0 S from ⟨∅, by simp⟩)
        | succ k =>
          cases k with
          | zero =>
            simpa only [show 1 < 2 by decide, ite_true, acceptedWord_true, iff_true] using
              (show ∃ S, (toGraph n bits).IsNClique 1 S from
                ⟨{⟨0, hkn⟩}, SimpleGraph.isNClique_singleton.mpr rfl⟩)
          | succ a =>
            have hk : a + 2 ≤ n := hkn
            have hv : unary (isToVc (encodeKG (a + 2) n bits)) =
                List.replicate (n - (a + 2)) true := by
              simp only [isToVc, decodeKG_encodeKG, hk, ite_true]
              exact unary_read ..
            simp only [encodeKG] at hv
            simp only [ite_eq_right (show ¬ a + 1 + 1 < 2 by omega), hv, copies,
              hc, List.length_tail, List.length_replicate, Nat.add_sub_cancel]
            exact (clique_iff_no_forbidden hb).trans (built_accepts hk _).symm
      · rw [ite_eq_left (Nat.lt_of_not_ge hkn), empty_false, Bool.eq_false_iff]
        intro h
        obtain ⟨_, S, hs⟩ := kgDec_encodeKG_eq_true.mp h
        exact hkn (hs.card_eq ▸ by simpa using S.card_le_univ)
    · simp only [hb, ite_false, List.isEmpty_nil, Bool.true_or, ite_true, empty_false]
      rw [Bool.eq_false_iff]
      exact fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4]; Lenstra and Rinnooy Kan
(1978); Lawler (1978). -/
public theorem satDec_polyManyOneRed_precedenceUnitWeightCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceUnitWeightCompletionDec := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_cliqueDec
  exact ⟨convertGraph ∘ f, hf.comp polyConvertGraph, fun x =>
    (he x).trans (convertGraph_correct (f x))⟩

end

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
