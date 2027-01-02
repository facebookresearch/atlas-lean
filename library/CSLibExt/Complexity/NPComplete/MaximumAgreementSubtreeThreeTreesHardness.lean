/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Enum

/-!
# SAT reduces to MAXIMUM AGREEMENT SUBTREE for three trees

This module proves `satDec_polyManyOneRed_maximumAgreementSubtreeThreeTrees`: SAT reduces to
MAXIMUM AGREEMENT SUBTREE for three trees.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

open BitstringEncoding ComplexityTheory
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

-- The construction starts from INDEPENDENT SET. For a graph with `m` edges on `0, …, n - 1`, the
-- leaves form `2 m + 1` rows of length `n`, so every vertex has a column of leaves. The clusters
-- other than the root and the single leaves are pairs. The first tree pairs each even row with
-- the next row along the columns, the second tree does this for the odd rows, and the third tree
-- pairs the ends of the edge number `j` in the row `2 j`. No two trees share a pair, so they agree
-- on a set of at least three leaves exactly when it contains none of the pairs. Such a set has at
-- most `m` leaves in a column, or `m + 1` if it holds all even rows of the column, and the
-- vertices of the columns of the second kind are independent. The bound on its size is `n m + k`.

/-! ### Trees whose inner clusters are pairs -/

section Trees

variable {N : ℕ} {P Q : List (ℕ × ℕ)} {Y : Finset (Fin N)}

-- The root and the leaves `0, …, N - 1`, with a vertex above the two leaves of each pair in `P`.
private def tree (N : ℕ) (P : List (ℕ × ℕ)) : List (List ℕ) :=
  List.range N :: ((List.range N).map fun x => [x]) ++ P.map fun p => [p.1, p.2]

-- The pairs in `P` join distinct numbers below `N`.
private def Proper (N : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2

-- Two pairs that meet are the same.
private def Matching (P : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ x, x = p.1 ∨ x = p.2 → x = q.1 ∨ x = q.2 → p = q

private abbrev vals (Y : Finset (Fin N)) : Finset ℕ := Y.map Fin.valEmbedding

-- No pair in `P` has both ends in `s`.
private def Avoids (P : List (ℕ × ℕ)) (s : Finset ℕ) : Prop :=
  ∀ p ∈ P, ¬(p.1 ∈ s ∧ p.2 ∈ s)

private theorem mem_tree {C : Finset (Fin N)} :
    C ∈ clusters N (tree N P) ↔ C = Finset.univ ∨ (∃ x, C = {x}) ∨
      ∃ p ∈ P, C = Finset.univ.filter fun x : Fin N => x.val = p.1 ∨ x.val = p.2 := by
  simp only [clusters, tree, List.mem_toFinset, List.mem_map, List.cons_append, List.mem_cons,
    List.mem_append]
  constructor
  · rintro ⟨_, rfl | ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · exact .inl (by ext; simp)
    · exact .inr (.inl ⟨⟨x, List.mem_range.mp hx⟩, by ext; simp [Fin.ext_iff]⟩)
    · exact .inr (.inr ⟨p, hp, by simp⟩)
  · rintro (rfl | ⟨x, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, .inl rfl, by ext; simp⟩
    · exact ⟨_, .inr (.inl ⟨x, by simp, rfl⟩), by ext; simp [Fin.ext_iff]⟩
    · exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), by simp⟩

private theorem tree_lt (hP : Proper N P) : ∀ c ∈ tree N P, ∀ x ∈ c, x < N := by
  intro c hc x hx
  simp only [tree, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hc
  obtain rfl | ⟨y, hy, rfl⟩ | ⟨p, hp, rfl⟩ := hc
  · exact List.mem_range.mp hx
  · exact List.mem_singleton.mp hx ▸ List.mem_range.mp hy
  · have := hP p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

private theorem tree_hierarchy (hN : 0 < N) (hP : Proper N P) (hm : Matching P) :
    IsHierarchy Finset.univ (clusters N (tree N P)) := by
  refine ⟨mem_tree.mpr (.inl rfl), fun C hC => ⟨?_, C.subset_univ⟩,
    fun x _ => mem_tree.mpr (.inr (.inl ⟨x, rfl⟩)), fun C hC D hD => ?_⟩
  · obtain rfl | ⟨x, rfl⟩ | ⟨p, hp, rfl⟩ := mem_tree.mp hC
    · exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    · exact Finset.singleton_nonempty x
    · exact ⟨⟨p.1, (hP p hp).1⟩, by simp⟩
  have single (x : Fin N) (A : Finset (Fin N)) : {x} ⊆ A ∨ Disjoint {x} A := by
    by_cases h : x ∈ A <;> simp [h]
  obtain rfl | ⟨x, rfl⟩ | ⟨p, hp, rfl⟩ := mem_tree.mp hC
  · exact .inr (.inl D.subset_univ)
  · exact (single x D).imp_right .inr
  obtain rfl | ⟨x, rfl⟩ | ⟨q, hq, rfl⟩ := mem_tree.mp hD
  · exact .inl (Finset.subset_univ _)
  · exact .inr ((single x _).imp_right fun h => h.symm)
  by_cases h : p = q
  · exact .inl (h ▸ subset_rfl)
  · refine .inr (.inr (Finset.disjoint_left.mpr fun x hx hx' => h (hm p hp q hq x ?_ ?_)))
    · simpa using hx
    · simpa using hx'

-- A set that avoids the pairs meets each of them in at most one leaf, so they add no cluster.
private theorem restrict_tree (h : Avoids P (vals Y)) :
    restrict (clusters N (tree N P)) Y = restrict (clusters N (tree N [])) Y := by
  ext C
  simp only [restrict, Finset.mem_filter, Finset.mem_image, mem_tree, List.not_mem_nil, false_and,
    exists_false, or_false]
  refine and_congr_left fun ⟨z, hz⟩ => ⟨?_, fun ⟨A, hA, hC⟩ => ⟨A, hA.imp_right .inl, hC⟩⟩
  rintro ⟨A, hA | hA | ⟨p, hp, rfl⟩, rfl⟩
  · exact ⟨A, .inl hA, rfl⟩
  · exact ⟨A, .inr hA, rfl⟩
  refine ⟨{z}, .inr ⟨z, rfl⟩, ?_⟩
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hz ⊢
  refine and_congr_left fun hx => ⟨fun e => e ▸ hz.1, fun hx' => ?_⟩
  have both {u v : Fin N} (hu : u ∈ Y) (hv : v ∈ Y) (h₁ : u.val = p.1) (h₂ : v.val = p.2) :
      False := h p hp ⟨Finset.mem_map.mpr ⟨u, hu, h₁⟩, Finset.mem_map.mpr ⟨v, hv, h₂⟩⟩
  rcases hz.1 with e | e <;> rcases hx' with e' | e'
  · exact Fin.ext (e'.trans e.symm)
  · exact (both hz.2 hx e e').elim
  · exact (both hx hz.2 e' e).elim
  · exact Fin.ext (e'.trans e.symm)

-- If two trees agree on at least three leaves, then a pair of the first tree among these leaves
-- is also a pair of the second tree.
private theorem exists_pair (hP : Proper N P) (hY : 3 ≤ Y.card)
    (h : restrict (clusters N (tree N P)) Y = restrict (clusters N (tree N Q)) Y) {p : ℕ × ℕ}
    (hp : p ∈ P) (h₁ : p.1 ∈ vals Y) (h₂ : p.2 ∈ vals Y) :
    ∃ q ∈ Q, (p.1 = q.1 ∨ p.1 = q.2) ∧ (p.2 = q.1 ∨ p.2 = q.2) := by
  obtain ⟨a, ha, hap⟩ := Finset.mem_map.mp h₁
  obtain ⟨b, hb, hbp⟩ := Finset.mem_map.mp h₂
  rw [Fin.valEmbedding_apply] at hap hbp
  have hab : a ≠ b := fun e => (hP p hp).2.2 (hap ▸ hbp ▸ congrArg Fin.val e)
  let C := (Finset.univ.filter fun x : Fin N => x.val = p.1 ∨ x.val = p.2) ∩ Y
  have hC : C ∈ restrict (clusters N (tree N P)) Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (mem_tree.mpr (.inr (.inr ⟨p, hp, rfl⟩))),
      a, by simp [C, ha, hap]⟩
  rw [h] at hC
  obtain ⟨D, hD, hDC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
  have haD : a ∈ D := (Finset.mem_inter.mp (hDC ▸ (by simp [C, ha, hap] : a ∈ C))).1
  have hbD : b ∈ D := (Finset.mem_inter.mp (hDC ▸ (by simp [C, hb, hbp] : b ∈ C))).1
  obtain rfl | ⟨x, rfl⟩ | ⟨q, hq, rfl⟩ := mem_tree.mp hD
  · have hsub : Y ⊆ {a, b} := fun x hx => by
      have hxC : x ∈ C := hDC ▸ Finset.mem_inter.mpr ⟨Finset.mem_univ x, hx⟩
      simpa [C, hx, ← hap, ← hbp, Fin.ext_iff] using hxC
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · exact (hab ((Finset.mem_singleton.mp haD).trans (Finset.mem_singleton.mp hbD).symm)).elim
  · exact ⟨q, hq, hap ▸ by simpa using haD, hbp ▸ by simpa using hbD⟩

end Trees

/-! ### Counting in rows and columns -/

section Rows

variable {n x : ℕ} {S : Finset ℕ}

-- The number in the row `i` and the column `v`.
private theorem cell {i v : ℕ} (hv : v < n) : (n * i + v) / n = i ∧ (n * i + v) % n = v :=
  (Nat.div_mod_unique (Nat.zero_lt_of_lt hv)).mpr ⟨Nat.add_comm v (n * i), hv⟩

-- Suppose that `p` holds at no two consecutive places of a column. In the first `2 m + 1` rows it
-- then holds at most `n m + |S|` times, for a set `S` of columns where it holds in all even rows.
private theorem exists_columns (p : ℕ → Prop) [DecidablePred p] :
    ∀ m, (∀ x < n * (2 * m), ¬(p x ∧ p (x + n))) →
      ∃ S ⊆ Finset.range n, (∀ v ∈ S, ∀ j ≤ m, p (n * (2 * j) + v)) ∧
        Nat.count p (n * (2 * m + 1)) ≤ n * m + S.card
  | 0, _ => ⟨(Finset.range n).filter p, Finset.filter_subset _ _, by simp, by
      simp [Nat.count_eq_card_filter_range]⟩
  | m + 1, h => by
    have e₁ : n * (2 * m + 1) = n * (2 * m) + n := rfl
    have e₂ : n * (2 * (m + 1)) = n * (2 * m + 1) + n := rfl
    have e₃ : n * (2 * (m + 1) + 1) = n * (2 * m + 1) + n + n := rfl
    obtain ⟨S, hS, hp, hc⟩ := exists_columns p m fun x hx => h x (by omega)
    let B := (Finset.range n).filter fun v => p (n * (2 * m + 1) + v)
    let C := (Finset.range n).filter fun v => p (n * (2 * m + 1) + n + v)
    have hB : ∀ v ∈ S ∪ C, v ∉ B := by
      intro v hv hvB
      obtain ⟨hvn, hvB⟩ := Finset.mem_filter.mp hvB
      have hvn := Finset.mem_range.mp hvn
      rcases Finset.mem_union.mp hv with hv | hv
      · exact h (n * (2 * m) + v) (by omega)
          ⟨hp v hv m le_rfl, (by omega : n * (2 * m) + v + n = n * (2 * m + 1) + v) ▸ hvB⟩
      · exact h (n * (2 * m + 1) + v) (by omega) ⟨hvB, (by omega :
          n * (2 * m + 1) + n + v = n * (2 * m + 1) + v + n) ▸ (Finset.mem_filter.mp hv).2⟩
    refine ⟨S ∩ C, Finset.inter_subset_left.trans hS, fun v hv j hj => ?_, ?_⟩
    · obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
      rcases Nat.le_succ_iff.mp hj with hj | rfl
      · exact hp v hvS j hj
      · exact (Finset.mem_filter.mp hvC).2
    · have h₁ := Finset.card_union_add_card_inter S C
      have h₂ : (S ∪ C).card + B.card ≤ n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hB)]
        exact (Finset.card_le_card (Finset.union_subset (Finset.union_subset hS
          (Finset.filter_subset _ _)) (Finset.filter_subset _ _))).trans_eq (Finset.card_range n)
      rw [e₃, Nat.count_add, Nat.count_add, Nat.count_eq_card_filter_range _ n,
        Nat.count_eq_card_filter_range _ n]
      change _ + B.card + C.card ≤ n * m + n + _
      omega

-- The even rows of the columns in `S` and the odd rows of the other columns.
private abbrev Chosen (n : ℕ) (S : Finset ℕ) (x : ℕ) : Prop := x / n % 2 = 0 ↔ x % n ∈ S

private theorem chosen_add (hn : 0 < n) : Chosen n S (x + n) ↔ ¬Chosen n S x := by
  have h : (x / n).succ % 2 = 0 ↔ ¬x / n % 2 = 0 := by omega
  rw [Chosen, Chosen, Nat.add_div_right x hn, Nat.add_mod_right, h, not_iff]

private theorem count_chosen (hn : 0 < n) (hS : S ⊆ Finset.range n) :
    ∀ m, Nat.count (Chosen n S) (n * (2 * m + 1)) = n * m + S.card
  | 0 => by
    have h : ∀ v ∈ Finset.range n, Chosen n S v ↔ v ∈ S := fun v hv => by
      simp [Chosen, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, Finset.mem_range.mp hv]
    simp [Nat.count_eq_card_filter_range, Finset.filter_congr h, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hS]
  | m + 1 => by
    have h := List.length_eq_countP_add_countP
      (fun v => decide (Chosen n S (n * (2 * m + 1) + v))) (l := List.range n)
    change Nat.count _ (n * (2 * m + 1) + n + n) = n * m + n + _
    rw [Nat.count_add, Nat.count_add, count_chosen hn hS m]
    simp only [Nat.count, Nat.add_right_comm _ n, chosen_add hn, List.length_range,
      decide_eq_true_eq] at h ⊢
    omega

private theorem count_eq_card {N : ℕ} {Y : Finset (Fin N)} (p : ℕ → Prop) [DecidablePred p]
    (h : ∀ x : Fin N, x ∈ Y ↔ p x) : Nat.count p N = Y.card := by
  rw [Nat.count_eq_card_filter_range, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, h]
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.isLt, hy⟩⟩

end Rows

/-! ### The three trees of a graph -/

-- The pairs of a row `i` with the next row, for the `i < 2 m` of parity `c`.
private def steps (n m c : ℕ) : List (ℕ × ℕ) :=
  (List.range (n * (2 * m))).flatMap fun x => if x / n % 2 = c then [(x, x + n)] else []

-- The ends of the edge number `j` in the row `2 j`.
private def rungs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.map fun e => (n * (2 * e.2) + e.1.1, n * (2 * e.2) + e.1.2)

private def target (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    MaximumAgreementSubtreeThreeTreesInstance :=
  let N := n * (2 * es.length + 1)
  (N, tree N (steps n es.length 0), tree N (steps n es.length 1), tree N (rungs n es),
    n * es.length + k)

section Graph

variable {n m k c : ℕ} {es : List (ℕ × ℕ)} {p : ℕ × ℕ}

private theorem mem_steps :
    p ∈ steps n m c ↔ ∃ x < n * (2 * m), x / n % 2 = c ∧ p = (x, x + n) := by
  simp only [steps, List.mem_flatMap, List.mem_range]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  split <;> simp_all

private theorem mem_rungs : p ∈ rungs n es ↔
    ∃ j, ∃ h : j < es.length, p = (n * (2 * j) + es[j].1, n * (2 * j) + es[j].2) := by
  simp only [rungs, List.mem_map, List.exists_mem_zipIdx', eq_comm (a := p)]

private theorem steps_proper (hn : 0 < n) : Proper (n * (2 * m + 1)) (steps n m c) := by
  intro p hp
  obtain ⟨x, hx, -, rfl⟩ := mem_steps.mp hp
  rw [Nat.mul_succ]
  dsimp only
  omega

private theorem steps_matching (hn : 0 < n) : Matching (steps n m c) := by
  intro p hp q hq z hz hz'
  obtain ⟨x, -, hx, rfl⟩ := mem_steps.mp hp
  obtain ⟨y, -, hy, rfl⟩ := mem_steps.mp hq
  have hx' := Nat.add_div_right x hn
  have hy' := Nat.add_div_right y hn
  obtain rfl | rfl : z = x ∨ z = x + n := hz <;> obtain h | h : _ = y ∨ _ = y + n := hz'
  · rw [h]
  · subst h
    omega
  · subst h
    omega
  · rw [Nat.add_right_cancel h]

private theorem rungs_proper (hes : Proper n es) :
    Proper (n * (2 * es.length + 1)) (rungs n es) := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := mem_rungs.mp hp
  have := hes _ (List.getElem_mem hj)
  have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 hj.le)
  rw [Nat.mul_succ]
  dsimp only
  omega

private theorem rungs_matching (hes : Proper n es) : Matching (rungs n es) := by
  intro p hp q hq z hz hz'
  obtain ⟨i, hi, rfl⟩ := mem_rungs.mp hp
  obtain ⟨j, hj, rfl⟩ := mem_rungs.mp hq
  have he := hes _ (List.getElem_mem hi)
  have hf := hes _ (List.getElem_mem hj)
  have row {t u : ℕ} (hu : u < n) (h : z = n * t + u) : z / n = t := h ▸ (cell hu).1
  have h₁ : z / n = 2 * i := hz.elim (row he.1) (row he.2.1)
  have h₂ : z / n = 2 * j := hz'.elim (row hf.1) (row hf.2.1)
  obtain rfl : i = j := by omega
  rfl

private theorem target_wellFormed (hn : 0 < n) (hes : Proper n es) :
    WellFormed (target n es k) := by
  have hN : 0 < n * (2 * es.length + 1) := Nat.mul_pos hn (Nat.succ_pos _)
  have h (c : ℕ) := steps_proper (m := es.length) (c := c) hn
  exact ⟨by simpa [target] using ⟨tree_lt (h 0), tree_lt (h 1), tree_lt (rungs_proper hes)⟩,
    tree_hierarchy hN (h 0) (steps_matching hn), tree_hierarchy hN (h 1) (steps_matching hn),
    tree_hierarchy hN (rungs_proper hes) (rungs_matching hes)⟩

private theorem target_iff (hn : 0 < n) (hes : Proper n es) (hk : 3 ≤ k) :
    MaximumAgreementSubtreeThreeTreesFeasible (target n es k) ↔
      ∃ S ⊆ Finset.range n, k ≤ S.card ∧ Avoids es S := by
  constructor
  · rintro ⟨Y, hY, h₁, h₂⟩
    change n * es.length + k ≤ Y.card at hY
    have hY' : 3 ≤ Y.card := by omega
    obtain ⟨S, hS, hp, hc⟩ := exists_columns (n := n) (fun x => x ∈ vals Y) es.length
      fun x hx ⟨hxY, hxY'⟩ => by
        obtain hc | hc := Nat.mod_two_eq_zero_or_one (x / n)
        · obtain ⟨q, hq, h⟩ := exists_pair (steps_proper hn) hY' h₁
            (mem_steps.mpr ⟨x, hx, hc, rfl⟩) hxY hxY'
          obtain ⟨y, -, hy, rfl⟩ := mem_steps.mp hq
          have : x ≠ y := by rintro rfl; omega
          dsimp only at h
          omega
        · obtain ⟨q, hq, h⟩ := exists_pair (steps_proper hn) hY' h₁.symm
            (mem_steps.mpr ⟨x, hx, hc, rfl⟩) hxY hxY'
          obtain ⟨y, -, hy, rfl⟩ := mem_steps.mp hq
          have : x ≠ y := by rintro rfl; omega
          dsimp only at h
          omega
    have hc := (count_eq_card (Y := Y) (fun x => x ∈ vals Y)
      fun x => (Finset.mem_map' Fin.valEmbedding).symm).symm.trans_le hc
    refine ⟨S, hS, by omega, fun e he h => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨q, hq, h⟩ := exists_pair (rungs_proper hes) hY' h₂.symm
      (mem_rungs.mpr ⟨j, hj, rfl⟩) (hp _ h.1 j hj.le) (hp _ h.2 j hj.le)
    obtain ⟨y, -, -, rfl⟩ := mem_steps.mp hq
    have := hes _ he
    dsimp only at h
    omega
  · rintro ⟨S, hS, hk', hs⟩
    let Y : Finset (Fin (n * (2 * es.length + 1))) := Finset.univ.filter fun x => Chosen n S x
    have hY {x : ℕ} (hx : x ∈ vals Y) : Chosen n S x := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hy).2
    have a (c : ℕ) : Avoids (steps n es.length c) (vals Y) := by
      rintro p hp ⟨h₁, h₂⟩
      obtain ⟨x, -, -, rfl⟩ := mem_steps.mp hp
      exact (chosen_add hn).mp (hY h₂) (hY h₁)
    have b : Avoids (rungs n es) (vals Y) := by
      rintro p hp ⟨h₁, h₂⟩
      obtain ⟨j, hj, rfl⟩ := mem_rungs.mp hp
      have he := hes _ (List.getElem_mem hj)
      have even {v : ℕ} (hv : v < n) (h : n * (2 * j) + v ∈ vals Y) : v ∈ S := by
        have h := hY h
        rw [Chosen, (cell hv).1, (cell hv).2] at h
        exact h.mp (Nat.mul_mod_right 2 j)
      exact hs _ (List.getElem_mem hj) ⟨even he.1 h₁, even he.2.1 h₂⟩
    refine ⟨Y, ?_, (restrict_tree (a 0)).trans (restrict_tree (a 1)).symm,
      (restrict_tree (a 1)).trans (restrict_tree b).symm⟩
    change n * es.length + k ≤ Y.card
    rw [← count_eq_card (Y := Y) (Chosen n S) fun x => by simp [Y], count_chosen hn hS]
    omega

end Graph

/-! ### Independent sets of the encoded graphs -/

section Karp

variable {n k : ℕ} {bits : List Bool}

private theorem edges_proper : Proper (n + 3) (edgesOfBits n bits) := fun e he => by
  have := edge_increasing he
  omega

-- Three more vertices without edges make the bound at least three.
private theorem independent_iff (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ S ⊆ Finset.range (n + 3), k + 3 ≤ S.card ∧ Avoids (edgesOfBits n bits) S := by
  have mem (s : Finset (Fin n)) (v : Fin n) : v.val ∈ vals s ↔ v ∈ s :=
    Finset.mem_map' Fin.valEmbedding
  have lt {s : Finset (Fin n)} {x : ℕ} (hx : x ∈ vals s) : x < n := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hx
    exact v.isLt
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨vals s ∪ Finset.Ico n (n + 3), fun x hx => ?_, ?_, fun e he h => ?_⟩
    · have := (Finset.mem_union.mp hx).imp lt fun h => (Finset.mem_Ico.mp h).2
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' =>
        (Finset.mem_Ico.mp hx').1.not_gt (lt hx)), Finset.card_map, hs.card_eq, Nat.card_Ico]
      omega
    · obtain ⟨h₁, h₂⟩ := edge_increasing he
      have old {x : ℕ} (hx : x < n) (h : x ∈ vals s ∪ Finset.Ico n (n + 3)) :
          (⟨x, hx⟩ : Fin n) ∈ s :=
        (mem s ⟨x, hx⟩).mp ((Finset.mem_union.mp h).resolve_right fun h =>
          (Finset.mem_Ico.mp h).1.not_gt hx)
      exact hs.isIndepSet (old (h₁.trans h₂) h.1) (old h₂ h.2) (Fin.ne_of_lt h₁)
        ⟨Fin.ne_of_lt h₁, (mem_edges hb h₁ h₂).mp he⟩
  · rintro ⟨S, hS, hk, hs⟩
    let T : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ S
    have hT : S ⊆ vals T ∪ Finset.Ico n (n + 3) := fun x hx => by
      have hx' := Finset.mem_range.mp (hS hx)
      by_cases h : x < n
      · exact Finset.mem_union_left _ ((mem T ⟨x, h⟩).mpr (by simpa [T] using hx))
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨not_lt.mp h, hx'⟩)
    have hc := (Finset.card_le_card hT).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, Nat.card_Ico] at hc
    obtain ⟨s, hsT, hsk⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
    have mem' {v : Fin n} (hv : v ∈ s) : v.val ∈ S := (Finset.mem_filter.mp (hsT hv)).2
    refine ⟨s, fun u hu v hv hne h => ?_, hsk⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hs _ ((mem_edges hb hlt v.isLt).mpr h.2) ⟨mem' hu, mem' hv⟩
    · exact hs _ ((mem_edges hb hlt u.isLt).mpr h.symm.2) ⟨mem' hv, mem' hu⟩

end Karp

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} [BitstringEncoding α] {N n m k : α → ℕ} {P es : α → List (ℕ × ℕ)}

private theorem polyTree (hN : PolyRaw fun a => List.range (N a)) (hP : PolyRaw P) :
    PolyRaw fun a => tree (N a) (P a) :=
  (PolyRaw.cons hN (PolyRaw.listMap hN PolyRaw.snd.singleton)).append
    (PolyRaw.listMap hP (PolyRaw.snd_fst.cons PolyRaw.snd_snd.singleton))

private theorem polySteps (hn : PolyRaw n) (c : ℕ)
    (hr : PolyRaw fun a => List.range (n a * (2 * m a))) :
    PolyRaw fun a => steps (n a) (m a) c := by
  have hn' : PolyRaw fun p : α × ℕ => n p.1 := PolyRaw.fst.comp hn
  have hx : PolyRaw fun p : α × ℕ => p.2 := PolyRaw.snd
  have hc := ((((hx.natDiv hn').pair (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw).pair
    (PolyRaw.const c)).comp PolyRaw.natEq
  exact PolyRaw.listFlatMap hr ((hc.ite (hx.pair (hx.natAdd hn')).singleton PolyRaw.nil).congr
    fun p => by simp)

private theorem polyRungs (hn : PolyRaw n) (hes : PolyRaw es) :
    PolyRaw fun a => rungs (n a) (es a) := by
  have he : PolyRaw fun p : α × (ℕ × ℕ) × ℕ => p.2.1 := PolyRaw.snd_fst
  have hj : PolyRaw fun p : α × (ℕ × ℕ) × ℕ => p.2.2 := PolyRaw.snd_snd
  have hr := (PolyRaw.fst.comp hn).natMul ((PolyRaw.const 2).natMul hj)
  exact PolyRaw.listMapIdx hes
    ((hr.natAdd (he.comp PolyRaw.fst)).pair (hr.natAdd (he.comp PolyRaw.snd)))

private theorem polyTarget (hn : PolyRaw n) (hes : PolyRaw es) (hk : PolyRaw k) (q : Polynomial ℕ)
    (hq : ∀ a, n a * (2 * (es a).length + 1) ≤ q.eval (bitEncode a).length) :
    PolyRaw fun a => target (n a) (es a) (k a) := by
  have hm := hes.comp PolyRaw.length
  have h2 := (PolyRaw.const 2).natMul hm
  have hN := hn.natMul (h2.natAdd (PolyRaw.const 1))
  have hR := PolyRaw.range hN q hq
  have hr := PolyRaw.range (hn.natMul h2) q fun a =>
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (hq a)
  exact hN.pair ((polyTree hR (polySteps hn 0 hr)).pair ((polyTree hR (polySteps hn 1 hr)).pair
    ((polyTree hR (polyRungs hn hes)).pair ((hn.natMul hm).natAdd hk))))

-- `cliqueToDensest x` writes the number of vertices in binary. The length of `x` bounds it, so
-- that the leaves can be listed in polynomial time.
private def emit (a : List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ) :
    MaximumAgreementSubtreeThreeTreesInstance :=
  target (min a.2.1 a.1.length + 3) a.2.2.1 (a.2.2.2.1 + 3)

private theorem polyEmit : PolyRaw emit := by
  have hx := (PolyRaw.fst (α := List Bool) (β := ℕ × List (ℕ × ℕ) × ℕ × ℕ)).comp PolyRaw.length
  have hv := PolyRaw.snd_fst (β := List Bool) (γ := ℕ) (δ := List (ℕ × ℕ) × ℕ × ℕ)
  have hr := PolyRaw.snd_snd (β := List Bool) (γ := ℕ) (δ := List (ℕ × ℕ) × ℕ × ℕ)
  have hn := (hv.natSub (hv.natSub hx)).congr fun _ => tsub_tsub_eq_min ..
  refine polyTarget (hn.natAdd (PolyRaw.const 3)) (hr.comp PolyRaw.fst)
    ((hr.comp PolyRaw.snd_fst).natAdd (PolyRaw.const 3))
    ((Polynomial.X + 3) * (2 * Polynomial.X + 1)) fun a => ?_
  have h₁ := PolyRaw.length_le_encode_list a.1
  have h₂ := PolyRaw.length_le_encode_list a.2.2.1
  have h : a.1.length ≤ (bitEncode a).length ∧ a.2.2.1.length ≤ (bitEncode a).length := by
    rw [PolyRaw.encode_prod a, PolyRaw.encode_prod a.2, PolyRaw.encode_prod a.2.2]
    simp only [List.length_append, length_delimit]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  exact Nat.mul_le_mul (by omega) (by omega)

end PolyTime

/-- **SAT reduces to MAXIMUM AGREEMENT SUBTREE for three trees.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Amir and Keselman (1997). -/
public theorem satDec_polyManyOneRed_maximumAgreementSubtreeThreeTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumAgreementSubtreeThreeTreesDec := by
  obtain ⟨F, hF, hFe⟩ := polyEmit
  have hc := isPolyTime_cliqueToDensest
  refine satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    ⟨fun x => if (cliqueToDensest x).isEmpty then [] else
      F (delimit (bitEncode x) ++ cliqueToDensest x),
      polyIte (hc.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hc).comp hF),
      fun x => ?_⟩)
  have bad : maximumAgreementSubtreeThreeTreesDec [] = false := rfl
  cases hx : decodeKG x with
  | none => simp [indSetDec, kgDec_of_decodeKG_eq_none hx, cliqueToDensest, hx, bad]
  | some i =>
    obtain ⟨k, n, bits⟩ := i
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hn : n ≤ (encodeKG k n bits).length := by
        simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
        omega
      have hd : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
        rw [PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      simp only [cliqueToDensest, hx, hb, ↓reduceIte, hd, Bool.false_eq_true, true_and]
      rw [← PolyRaw.encode_pair, hFe, emit, min_eq_left hn, maximumAgreementSubtreeThreeTreesDec,
        bitDecode_bitEncode]
      simp only [decide_eq_true_eq]
      rw [and_iff_right (target_wellFormed (Nat.succ_pos _) edges_proper),
        target_iff (Nat.succ_pos _) edges_proper (Nat.le_add_left _ _), independent_iff hb]
    · simp [cliqueToDensest, hx, hb, bad]

end MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
