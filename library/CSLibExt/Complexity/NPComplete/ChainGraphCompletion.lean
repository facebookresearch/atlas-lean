/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainGraphCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to CHAIN GRAPH COMPLETION

Reduce from MINIMUM LINEAR ARRANGEMENT. Number each endpoint by the number of strictly
smaller entries in the list of all endpoint occurrences. This uses only twice the edge
count plus three rows, regardless of the binary vertex count. An order can be packed
onto the active vertices without increasing distances, leaving unused rows at the end.

For each edge, make a block with one column per row. Each column requires its own row,
and the two endpoint columns require both endpoints. In decreasing order of completed
neighborhoods, each column is a prefix. Extending the two endpoint prefixes to the later
endpoint increases their total size by exactly the distance between the endpoints.

The construction and its proof are derived here. For the underlying hardness result:
M. Yannakakis, *Computing the minimum fill-in is NP-complete*, SIAM Journal on Algebraic and
Discrete Methods 2 (1981), 77-79, doi:10.1137/0602010 (not read; unverified);
A. Natanzon, R. Shamir and R. Sharan, *Complexity classification of some edge modification
problems*, Discrete Applied Mathematics 113 (2001), 109-128,
doi:10.1016/S0166-218X(00)00391-7, Section 3.1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

open Finset
open MinimumLinearArrangement (MinimumLinearArrangementInstance MinimumLinearArrangementFeasible
  minimumLinearArrangementDec)

private abbrev Edge := ℕ × ℕ

/-! ### Ranking only the endpoints -/

-- Give the active vertices consecutive positions, then extend to a permutation of all rows.
private theorem pack {α : Type} [Finite α] {n : ℕ} (r : α → Fin n) (hr : Function.Injective r)
    (f : α → ℕ) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin n), ∀ x y, Nat.dist (p (r x)).val (p (r y)).val ≤
      Nat.dist (f x) (f y) := by
  classical
  let _ := Fintype.ofFinite α
  let below (x : α) := univ.filter fun z => f z < f x
  have hsub {x y} (h : f x ≤ f y) : below x ⊆ below y := fun z hz =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  have hlt {x y} (h : f x < f y) : (below x).card < (below y).card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (hsub h.le)).mpr ⟨x, by simp [below, h], by simp [below]⟩
  have hn : Fintype.card α ≤ n := by simpa using Fintype.card_le_of_injective r hr
  let pos (x : α) : Fin n := ⟨(below x).card, by
    refine lt_of_lt_of_le (card_lt_card ?_) (show #(@univ α _) ≤ n by simpa using hn)
    exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨x, mem_univ _, by simp [below]⟩⟩
  have hp : Function.Injective pos := by
    intro x y he
    have he' : (below x).card = (below y).card := congrArg Fin.val he
    exact hf (le_antisymm (not_lt.mp fun h => (hlt h).ne he'.symm)
      (not_lt.mp fun h => (hlt h).ne he'))
  obtain ⟨p, h⟩ := Equiv.Perm.exists_extending_pair r pos hr hp
  have hgap (x y) : (below y).card - (below x).card ≤ f y - f x := by
    rcases le_total (f x) (f y) with hxy | hyx
    · rw [← card_sdiff_of_subset (hsub hxy), ← Nat.card_Ico]
      refine card_le_card_of_injOn f (fun z hz => ?_) hf.injOn
      simp only [SetLike.mem_coe, mem_sdiff, below, mem_filter, mem_univ, true_and, not_lt] at hz
      exact mem_Ico.mpr ⟨hz.2, hz.1⟩
    · rw [Nat.sub_eq_zero_of_le (card_le_card (hsub hyx))]
      exact Nat.zero_le _
  refine ⟨p, fun x y => ?_⟩
  rw [h, h]
  exact Nat.add_le_add (hgap y x) (hgap x y)

private def labels (es : List Edge) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

-- Padding makes the fixed cost per block nonnegative, even for an empty list of edges.
private def side (es : List Edge) : ℕ := (labels es).length + 3

private def row (es : List Edge) (v : ℕ) : Fin (side es) :=
  ⟨(labels es).countP (fun u => decide (u < v)),
    lt_of_le_of_lt List.countP_le_length (by unfold side; omega)⟩

private abbrev Active (es : List Edge) := ↥(labels es).toFinset

private theorem row_inj (es : List Edge) : Function.Injective fun v : Active es => row es v := by
  have strict : StrictMono fun v : Active es => (row es v).val := by
    intro x y h
    change (x : ℕ) < y at h
    let s := (labels es).filter fun u => decide (u < y.val)
    have hx : x.val ∈ s := List.mem_filter.mpr ⟨List.mem_toFinset.mp x.property, by simp [h]⟩
    have hlt : s.countP (fun u => decide (u < x.val)) < s.length :=
      List.countP_lt_length_iff.mpr ⟨_, hx, by simp⟩
    have he : s.filter (fun u => decide (u < x.val)) =
        (labels es).filter (fun u => decide (u < x.val)) := by
      rw [List.filter_filter]
      apply congrArg (fun p => (labels es).filter p)
      funext u
      simp only [Bool.and_eq_left_iff_imp, decide_eq_true_eq]
      exact fun hu => lt_trans hu h
    rw [List.countP_eq_length_filter, he] at hlt
    simpa only [row, List.countP_eq_length_filter] using hlt
  exact fun _ _ he => strict.injective (congrArg Fin.val he)

variable {es : List Edge}

private def left (i : Fin es.length) : Active es :=
  ⟨(es.get i).1, List.mem_toFinset.mpr (List.mem_append_left _
    (List.mem_map.mpr ⟨_, List.get_mem es i, rfl⟩))⟩

private def right (i : Fin es.length) : Active es :=
  ⟨(es.get i).2, List.mem_toFinset.mpr (List.mem_append_right _
    (List.mem_map.mpr ⟨_, List.get_mem es i, rfl⟩))⟩

private def cost (p : Equiv.Perm (Fin (side es))) : ℕ :=
  ∑ i : Fin es.length, Nat.dist (p (row es (left i))).val (p (row es (right i))).val

private theorem feasible_iff {n k : ℕ} (hw : MinimumLinearArrangement.WellFormed (n, es, k)) :
    MinimumLinearArrangementFeasible (n, es, k) ↔
      ∃ p : Equiv.Perm (Fin (side es)), cost (es := es) p ≤ k := by
  have hbound (v : Active es) : v.val < n := by
    have hv : v.val ∈ es.map Prod.fst ++ es.map Prod.snd := List.mem_toFinset.mp v.property
    rw [List.mem_append] at hv
    rcases hv with hv | hv <;> obtain ⟨e, he, hv⟩ := List.mem_map.mp hv <;> rw [← hv]
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hsum (l : List ℕ) :
      (es.map (fun e => Nat.dist (l.idxOf e.1) (l.idxOf e.2))).sum =
        ∑ i : Fin es.length, Nat.dist (l.idxOf (left i).val) (l.idxOf (right i).val) := by
    conv => lhs; rw [← List.ofFn_get es, List.map_ofFn, List.sum_ofFn]
    rfl
  unfold MinimumLinearArrangementFeasible
  dsimp only
  constructor
  · rintro ⟨l, hl, h⟩
    have hi : Function.Injective fun v : Active es => l.idxOf v.val := by
      intro x y he
      exact Subtype.ext ((List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr (hbound x)))).mp he)
    obtain ⟨p, hp⟩ := pack _ (row_inj es) _ hi
    rw [hsum] at h
    exact ⟨p, le_trans (sum_le_sum fun i _ => hp (left i) (right i)) h⟩
  · rintro ⟨p, hp⟩
    let v (x : Active es) : Fin n := ⟨x.val, hbound x⟩
    obtain ⟨q, hq⟩ := pack v (fun _ _ he => Subtype.ext (congrArg Fin.val he)) _
      (Fin.val_injective.comp (p.injective.comp (row_inj es)))
    -- Read back the inverse permutation as in `extendTable` in `MinimumLinearArrangementMemNP`.
    let l := List.ofFn fun i => (q.symm i).val
    have hd : l.Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp q.symm.injective)
    have hs : l ⊆ List.range n := by
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact List.mem_range.mpr (q.symm i).isLt
    have hidx (x : Active es) : l.idxOf x.val = (q (v x)).val := by
      let j : Fin l.length := ⟨(q (v x)).val, by simp [l]⟩
      have hj : l.get j = x.val := by
        rw [List.get_eq_getElem, List.getElem_ofFn]
        exact congrArg Fin.val (q.symm_apply_apply (v x))
      rw [← hj, List.get_idxOf hd]
    refine ⟨l, (hd.subperm hs).perm_of_length_le (by simp [l]), ?_⟩
    rw [hsum]
    apply le_trans _ hp
    exact sum_le_sum fun i _ => by rw [hidx, hidx]; exact hq (left i) (right i)

/-! ### The forced columns and their shortest prefixes -/

section Columns

variable {m n : ℕ}

private def matrix (A : Fin m → Fin n → Finset (Fin n)) : Finset (Fin n × Fin (m * n)) :=
  univ.filter fun e => e.1 ∈ Function.uncurry A (finProdFinEquiv.symm e.2)

private theorem mem_matrix {A : Fin m → Fin n → Finset (Fin n)} {x j : Fin n} {i : Fin m} :
    (x, finProdFinEquiv (i, j)) ∈ matrix A ↔ x ∈ A i j := by
  simp only [matrix, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  rfl

private theorem matrix_card (A : Fin m → Fin n → Finset (Fin n)) :
    (matrix A).card = ∑ i, ∑ j, (A i j).card := by
  rw [matrix, card_filter, Fintype.sum_prod_type, sum_comm, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp

private def required (a b j : Fin n) : Finset (Fin n) :=
  if j = a ∨ j = b then {a, b} else {j}

private theorem required_card {a b : Fin n} (hab : a ≠ b) :
    ∑ j, (required a b j).card = n + 2 := by
  have h (j : Fin n) : (required a b j).card =
      1 + (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
    by_cases ha : j = a
    · subst j; simp [required, hab]
    by_cases hb : j = b
    · subst j; simp [required, hab, hab.symm]
    simp [required, ha, hb]
  simp [h, sum_add_distrib]

private def lastPos (p : Equiv.Perm (Fin n)) (a b j : Fin n) : Fin n :=
  if j = a ∨ j = b then max (p a) (p b) else p j

private theorem lastPos_spec (p : Equiv.Perm (Fin n)) (a b j : Fin n) :
    (∀ x ∈ required a b j, p x ≤ lastPos p a b j) ∧
      ∃ x ∈ required a b j, p x = lastPos p a b j := by
  unfold required lastPos
  split
  · rcases le_total (p a) (p b) with h | h
    · exact ⟨by simp, b, by simp, (max_eq_right h).symm⟩
    · exact ⟨by simp, a, by simp, (max_eq_left h).symm⟩
  · simp

private def filled (p : Equiv.Perm (Fin n)) (a b j : Fin n) : Finset (Fin n) :=
  univ.filter fun x => p x ≤ lastPos p a b j

private theorem filled_card (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    ∑ j, (filled p a b j).card = n * (n - 1) / 2 + n + Nat.dist (p a).val (p b).val := by
  have h (j : Fin n) : (filled p a b j).card = (p j).val + 1 +
      (if j = a then (p b).val - (p a).val else 0) +
      (if j = b then (p a).val - (p b).val else 0) := by
    have he : (filled p a b j).image p = Iic (lastPos p a b j) := by
      ext x
      obtain ⟨y, rfl⟩ := p.surjective x
      simp [filled]
    rw [← card_image_of_injective _ p.injective, he, Fin.card_Iic]
    by_cases ha : j = a
    · subst j
      by_cases hb : a = b
      · subst b; simp [lastPos]
      simp [lastPos, hb]; omega
    by_cases hb : j = b
    · subst j; simp [lastPos, ha]; omega
    simp [lastPos, ha, hb]
  have hs : ∑ j, (p j).val = n * (n - 1) / 2 := by
    rw [Equiv.sum_comp p Fin.val, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [h, sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, ite_true, Nat.dist]
  omega

-- Sort by decreasing neighborhood size. Comparable sets of equal size coincide.
private theorem ordered {F : Finset (Fin n × Fin m)} (hc : IsChainGraph F) :
    ∃ p : Equiv.Perm (Fin n), ∀ x y, p x ≤ p y → ∀ j, (y, j) ∈ F → (x, j) ∈ F := by
  let N (x : Fin n) := univ.filter fun j => (x, j) ∈ F
  let d (x : Fin n) := (N x).card
  refine ⟨(Tuple.sortDesc d).symm, fun x y h j hj => ?_⟩
  have hd : d y ≤ d x := by simpa using Tuple.antitone_sortDesc d h
  rcases hc x y with hxy | hyx
  · have hs : N x ⊆ N y := fun k hk => mem_filter.mpr ⟨mem_univ _, hxy k (mem_filter.mp hk).2⟩
    have hm : j ∈ N y := mem_filter.mpr ⟨mem_univ _, hj⟩
    rw [← eq_of_subset_of_card_le hs hd] at hm
    exact (mem_filter.mp hm).2
  · exact hyx j hj

end Columns

/-! ### Emitting the incidence list -/

private def block (n i a b : ℕ) : List Edge :=
  (List.range n).map (fun j => (j, j + n * i)) ++ [(a, b + n * i), (b, a + n * i)]

private def emit (es : List Edge) (k : ℕ) : ChainGraphCompletionInstance :=
  let n := side es
  (n, es.length * n, es.zipIdx.flatMap (fun e =>
    block n e.2 (row es e.1.1).val (row es e.1.2).val), k + es.length * (n * (n - 1) / 2 - 2))

private def initial (es : List Edge) :=
  matrix fun i : Fin es.length => required (row es (left i)) (row es (right i))

private def completion (es : List Edge) (p : Equiv.Perm (Fin (side es))) :=
  matrix fun i : Fin es.length => filled p (row es (left i)) (row es (right i))

private theorem initial_card {n k : ℕ} (hw : MinimumLinearArrangement.WellFormed (n, es, k)) :
    (initial es).card = es.length * (side es + 2) := by
  have h (i : Fin es.length) : row es (left i) ≠ row es (right i) := by
    intro he
    exact (hw.2 _ (List.get_mem es i)).2.2.1 (congrArg Subtype.val (row_inj es he))
  simp only [initial, matrix_card, required_card (h _), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

private theorem in_block {n : ℕ} (i : ℕ) {x j a b : Fin n} (hx : x ∈ required a b j) :
    (x.val, j.val + n * i) ∈ block n i a.val b.val := by
  have diag (y : Fin n) : (y.val, y.val + n * i) ∈ block n i a.val b.val :=
    List.mem_append_left _ (List.mem_map.mpr ⟨y.val, List.mem_range.mpr y.isLt, rfl⟩)
  unfold required at hx
  split at hx
  · rename_i h
    rw [mem_insert, mem_singleton] at hx
    rcases h with rfl | rfl <;> rcases hx with rfl | rfl <;> first | exact diag _ | simp [block]
  · rw [mem_singleton] at hx
    exact hx.symm ▸ diag j

-- Every required pair is emitted. Since their number equals the list length, there
-- can be no repetitions, out-of-range entries, or extra edges.
private theorem emit_spec {n k : ℕ} (hw : MinimumLinearArrangement.WellFormed (n, es, k)) :
    WellFormed (emit es k) ∧ Edges (emit es k) = initial es := by
  let L := (emit es k).2.2.1
  let val (e : Fin (side es) × Fin (es.length * side es)) := (e.1.val, e.2.val)
  have hv : Function.Injective val := by
    intro x y h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hin : (initial es).image val ⊆ L.toFinset := by
    intro e he
    obtain ⟨⟨x, c⟩, h, rfl⟩ := mem_image.mp he
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := es.length) (n := side es)).surjective c
    rw [initial, mem_matrix] at h
    apply List.mem_toFinset.mpr
    refine List.mem_flatMap.mpr ⟨(es.get i, i.val), List.mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
    · exact List.getElem?_eq_getElem i.isLt
    · exact in_block i.val h
  have hlen : ((initial es).image val).card = L.length := by
    rw [card_image_of_injective _ hv, initial_card hw]
    simp [L, emit, List.length_flatMap, block]
  have heq := eq_of_subset_of_card_le hin (hlen.symm ▸ L.toFinset_card_le)
  have hmem (e : Edge) : e ∈ L ↔ ∃ z ∈ initial es, val z = e := by
    rw [← List.mem_toFinset, ← heq, mem_image]
  refine ⟨⟨List.nodup_iff_le_length_dedup.mpr ?_, ?_⟩, ?_⟩
  · change L.length ≤ L.toFinset.card
    rw [← heq, hlen]
  · intro e he
    obtain ⟨z, _, rfl⟩ := (hmem e).mp he
    exact ⟨z.1.isLt, z.2.isLt⟩
  · ext z
    rw [Edges, mem_filter, and_iff_right (mem_univ _)]
    change val z ∈ L ↔ z ∈ initial es
    rw [hmem]
    exact ⟨fun ⟨y, hy, he⟩ => hv he ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩

private theorem extends_initial (p : Equiv.Perm (Fin (side es))) :
    initial es ⊆ completion es p := by
  rintro ⟨x, c⟩ h
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := es.length) (n := side es)).surjective c
  rw [initial, mem_matrix] at h
  rw [completion, mem_matrix]
  exact mem_filter.mpr ⟨mem_univ _, (lastPos_spec p _ _ _).1 x h⟩

private theorem completion_chain (p : Equiv.Perm (Fin (side es))) :
    IsChainGraph (completion es p) := by
  have h (x y) (hxy : p x ≤ p y) (c) (hy : (y, c) ∈ completion es p) :
      (x, c) ∈ completion es p := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := es.length) (n := side es)).surjective c
    rw [completion, mem_matrix] at hy ⊢
    exact mem_filter.mpr ⟨mem_univ _, le_trans hxy (mem_filter.mp hy).2⟩
  intro x y
  exact (le_total (p x) (p y)).elim (fun hxy => .inr (h x y hxy)) (fun hyx => .inl (h y x hyx))

private theorem completion_minimal {F : Finset (Fin (side es) × Fin (es.length * side es))}
    (h : initial es ⊆ F) (hc : IsChainGraph F) :
    ∃ p : Equiv.Perm (Fin (side es)), completion es p ⊆ F := by
  obtain ⟨p, hp⟩ := ordered hc
  refine ⟨p, ?_⟩
  rintro ⟨x, c⟩ hx
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := es.length) (n := side es)).surjective c
  rw [completion, mem_matrix] at hx
  obtain ⟨y, hy, he⟩ := (lastPos_spec p (row es (left i)) (row es (right i)) j).2
  exact hp x y (he.symm ▸ (mem_filter.mp hx).2) _ (h (mem_matrix.mpr hy))

private theorem within_budget {n k : ℕ} (hw : MinimumLinearArrangement.WellFormed (n, es, k))
    (p : Equiv.Perm (Fin (side es))) :
    (completion es p \ initial es).card ≤ (emit es k).2.2.2 ↔ cost (es := es) p ≤ k := by
  let N := side es
  let t := N * (N - 1) / 2
  have ht : 2 ≤ t := by
    have hN : 3 ≤ N := by simp [N, side]
    have h := Nat.mul_le_mul hN (show 2 ≤ N - 1 by omega)
    unfold t
    omega
  have hcard : (completion es p).card = es.length * (t + N) + cost (es := es) p := by
    simp only [completion, matrix_card, filled_card, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, cost, N, t, Nat.mul_add]
  rw [card_sdiff_of_subset (extends_initial p), hcard, initial_card hw]
  change es.length * (t + N) + cost (es := es) p - es.length * (N + 2) ≤
    k + es.length * (t - 2) ↔ _
  have he : t + N = (N + 2) + (t - 2) := by omega
  rw [he, Nat.mul_add]
  omega

private theorem emit_correct {n k : ℕ} (hw : MinimumLinearArrangement.WellFormed (n, es, k)) :
    MinimumLinearArrangementFeasible (n, es, k) ↔ ChainGraphCompletionFeasible (emit es k) := by
  rw [feasible_iff hw, ChainGraphCompletionFeasible, (emit_spec hw).2]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨completion es p, extends_initial p, (within_budget hw p).mpr hp, completion_chain p⟩
  · rintro ⟨F, hs, hk, hc⟩
    obtain ⟨p, hp⟩ := completion_minimal hs hc
    exact ⟨p, (within_budget hw p).mp (le_trans (card_le_card (sdiff_subset_sdiff hp le_rfl)) hk)⟩

/-! ### Polynomial time on the binary encoding -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyRaw (comp pair fst snd boolOp natEq natLt const natMul natAdd natSub natDiv)

private def bad (g : MinimumLinearArrangementInstance) (e : Edge) : Bool :=
  !(decide (e.1 < g.1) && decide (e.2 < g.1) && decide (g.2.1.count e = 1) &&
    decide (g.2.1.count (e.2, e.1) = 0))

private def valid (g : MinimumLinearArrangementInstance) : Bool :=
  decide (g.2.1.countP (bad g) = 0)

private theorem valid_iff (g : MinimumLinearArrangementInstance) :
    valid g = true ↔ MinimumLinearArrangement.WellFormed g := by
  simp only [valid, decide_eq_true_eq, List.countP_eq_zero, bad, Bool.not_eq_true',
    Bool.not_eq_false, Bool.and_eq_true, List.count_eq_zero]
  constructor
  · intro h
    refine ⟨List.nodup_iff_count_eq_one.mpr fun e he => (h e he).1.2, fun e he => ?_⟩
    obtain ⟨⟨⟨hu, hv⟩, _⟩, hr⟩ := h e he
    refine ⟨hu, hv, ?_, hr⟩
    exact fun heq => hr (by rwa [show (e.2, e.1) = e from Prod.ext heq.symm heq])
  · rintro ⟨hd, h⟩ e he
    exact ⟨⟨⟨(h e he).1, (h e he).2.1⟩, List.count_eq_one_of_mem hd he⟩, (h e he).2.2.2⟩

private def reject : ChainGraphCompletionInstance := (0, 0, [(0, 0)], 0)

private def reduce (g : MinimumLinearArrangementInstance) : ChainGraphCompletionInstance :=
  if valid g then emit g.2.1 g.2.2 else reject

private theorem rawCountP {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).countP (p x) := by
  have h := PolyRaw.listFlatMap (f := fun x b => if p x b then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton snd) PolyRaw.nil)
  refine (comp h PolyRaw.length).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons b bs ih => cases hb : p x b <;> simp [hb, ih]

-- The edge count test follows the private `polyCount` proof for L21Labeling.
private theorem rawCount : PolyRaw fun q : List Edge × Edge => q.1.count q.2 := by
  have hx : PolyRaw fun q : (List Edge × Edge) × Edge => q.1.2 := comp fst snd
  have hy : PolyRaw fun q : (List Edge × Edge) × Edge => q.2 := snd
  refine rawCountP (l := fun q : List Edge × Edge => q.1) (p := fun q e => e == q.2) fst ?_
  refine (boolOp (· && ·) (comp (pair (comp hy fst) (comp hx fst)) natEq)
    (comp (pair (comp hy snd) (comp hx snd)) natEq)).congr fun q => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, Prod.ext_iff]
  simp

private theorem rawValid : PolyRaw valid := by
  have hn : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => q.1.1 := comp fst fst
  have he : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => q.1.2.1 :=
    comp (comp fst snd) fst
  have hx : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => q.2.1 := comp snd fst
  have hy : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => q.2.2 := comp snd snd
  have hb := boolOp (· && ·) (comp (pair hx hn) natLt) (comp (pair hy hn) natLt)
  have hc := comp (pair (comp (pair he snd) rawCount) (const 1)) natEq
  have hr := comp (pair (comp (pair he (pair hy hx)) rawCount) (const 0)) natEq
  have hbad : PolyRaw fun q : MinimumLinearArrangementInstance × Edge => bad q.1 q.2 :=
    boolOp (fun a b => !(a && b)) (boolOp (· && ·) hb hc) hr
  have h := rawCountP (p := bad) (comp snd fst) hbad
  exact (pair h (const 0)).comp natEq

private theorem rawLabels : PolyRaw fun g : MinimumLinearArrangementInstance => labels g.2.1 := by
  have h : PolyRaw fun g : MinimumLinearArrangementInstance => g.2.1 := comp snd fst
  exact PolyRaw.append (PolyRaw.listMap (f := fun _ (e : Edge) => e.1) h (comp snd fst))
    (PolyRaw.listMap (f := fun _ (e : Edge) => e.2) h (comp snd snd))

private theorem rawRow : PolyRaw fun q : MinimumLinearArrangementInstance × ℕ =>
    (row q.1.2.1 q.2).val :=
  rawCountP (l := fun q : MinimumLinearArrangementInstance × ℕ => labels q.1.2.1)
    (p := fun q u => decide (u < q.2)) (comp (g := fun g : MinimumLinearArrangementInstance =>
      labels g.2.1) fst rawLabels) (comp (pair snd (comp fst snd)) natLt)

private theorem rawSide : PolyRaw fun g : MinimumLinearArrangementInstance => side g.2.1 :=
  natAdd (comp rawLabels PolyRaw.length) (const 3)

private theorem rawBlock : PolyRaw fun q : MinimumLinearArrangementInstance × Edge × ℕ =>
    block (side q.1.2.1) q.2.2 (row q.1.2.1 q.2.1.1).val (row q.1.2.1 q.2.1.2).val := by
  have hr : PolyRaw fun g : MinimumLinearArrangementInstance => List.range (side g.2.1) := by
    refine (comp (PolyRaw.append rawLabels (const [0, 0, 0])) PolyRaw.rangeLength).congr ?_
    intro g
    simp [side]
  have ho : PolyRaw fun q : MinimumLinearArrangementInstance × Edge × ℕ =>
      side q.1.2.1 * q.2.2 := natMul (comp (f := Prod.fst) fst rawSide) (comp snd snd)
  have ha := comp (pair (PolyRaw.fst (β := Edge × ℕ)) (comp snd (comp fst fst))) rawRow
  have hb := comp (pair (PolyRaw.fst (β := Edge × ℕ)) (comp snd (comp fst snd))) rawRow
  have hd := PolyRaw.listMap (f := fun (q : MinimumLinearArrangementInstance × Edge × ℕ) j =>
      (j, j + side q.1.2.1 * q.2.2)) (comp fst hr) (pair snd (natAdd snd (comp fst ho)))
  exact PolyRaw.append hd (PolyRaw.cons (pair ha (natAdd hb ho))
    (PolyRaw.singleton (pair hb (natAdd ha ho))))

private theorem rawReduce : PolyRaw reduce := by
  have hm : PolyRaw fun g : MinimumLinearArrangementInstance => g.2.1.length :=
    comp (comp snd fst) PolyRaw.length
  have hl := PolyRaw.listFlatMapIdx (h := fun g : MinimumLinearArrangementInstance => g.2.1)
    (f := fun g e => block (side g.2.1) e.2 (row g.2.1 e.1.1).val (row g.2.1 e.1.2).val)
    (comp snd fst) rawBlock
  have ht := natDiv (natMul rawSide (natSub rawSide (const 1))) (const 2)
  have hk := natAdd (comp snd snd) (natMul hm (natSub ht (const 2)))
  exact PolyRaw.ite rawValid (pair rawSide (pair (natMul hm rawSide) (pair hl hk))) (const reject)

/-- **SAT reduces to CHAIN GRAPH COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1981); Natanzon, Shamir and Sharan (2001),
Section 3.1. -/
public theorem satDec_polyManyOneRed_chainGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainGraphCompletionDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
    ⟨fun x => bitEncode ((bitDecode (α := MinimumLinearArrangementInstance) x).elim reject reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
          polyCanonical_nat))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat)) rawReduce reject).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hno : ¬WellFormed reject := by simp [WellFormed, reject]
  cases hx : bitDecode (α := MinimumLinearArrangementInstance) x with
  | none => simp [minimumLinearArrangementDec, chainGraphCompletionDec, hx, hno]
  | some g =>
    by_cases hw : MinimumLinearArrangement.WellFormed g
    · obtain ⟨n, es, k⟩ := g
      simp [minimumLinearArrangementDec, chainGraphCompletionDec, hx, reduce, valid_iff, hw,
        (emit_spec hw).1, emit_correct hw]
    · simp [minimumLinearArrangementDec, chainGraphCompletionDec, hx, reduce, valid_iff, hw, hno]

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
