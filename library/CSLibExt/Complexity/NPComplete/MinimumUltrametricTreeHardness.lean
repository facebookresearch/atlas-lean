/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MINIMUM ULTRAMETRIC TREE

This module proves that SAT reduces to MINIMUM ULTRAMETRIC TREE
(`satDec_polyManyOneRed_minimumUltrametricTree`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

-- The reduction follows the library's reduction from SAT to PARTITION INTO CLIQUES with the bound
-- `3`. A graph on the vertices `0, …, n - 1` becomes `n + 1` species, the last one adjacent to no
-- vertex, with dissimilarity `2` between adjacent vertices and `4` otherwise, and the bound `n + 5`
-- on the total weight. A partition into at most three cliques gives the tree whose clusters are
-- the classes of two or more vertices, dated `2`, below the root, dated `4`. Conversely, in a tree
-- for these dissimilarities each leaf edge weighs at least `1` below the date `2`, each part (a
-- largest cluster dated below `4`) adds at least `1` between the dates `2` and `4`, and the parts
-- are cliques; so a tree of weight at most `n + 5` has at most four parts, one of them the last
-- species alone. A well-formed instance with more than `2 |E| + 3` vertices has four vertices on no
-- edge, so it is a no-instance and maps to a malformed instance; this keeps the matrix polynomial
-- in the size of the input.

/-! ### Dated hierarchies -/

section Dated

variable {N : ℕ}

-- The conditions of `MinimumUltrametricTreeFeasible` on a dated hierarchy `(H, h, par)` for
-- the dissimilarity `d`, except the bound on the total weight.
private structure Dated (d : Fin N → Fin N → ℕ) (H : Finset (Finset (Fin N)))
    (h : Finset (Fin N) → ℝ) (par : Finset (Fin N) → Finset (Fin N)) : Prop where
  hier : IsHierarchy univ H
  leaf : ∀ x, h {x} = 0
  mono : ∀ C ∈ H, ∀ D ∈ H, C ⊂ D → h C < h D
  up : ∀ C ∈ H, C ≠ univ → par C ∈ H ∧ C ⊂ par C ∧ ∀ D ∈ H, C ⊂ D → par C ⊆ D
  dist : ∀ x y, x ≠ y → ∀ C ∈ H, x ∈ C → y ∈ C → (∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) →
    (d x y : ℝ) ≤ h C

namespace Dated

variable {d : Fin N → Fin N → ℕ} {H : Finset (Finset (Fin N))} {h : Finset (Fin N) → ℝ}
  {par : Finset (Fin N) → Finset (Fin N)}

private theorem nested (T : Dated d H h par) {C D : Finset (Fin N)} (hC : C ∈ H) (hD : D ∈ H)
    {x : Fin N} (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C :=
  (T.hier.2.2.2 C hC D hD).imp_right (·.resolve_right fun hd => disjoint_left.1 hd hxC hxD)

private theorem date_mono (T : Dated d H h par) {C D : Finset (Fin N)} (hC : C ∈ H) (hD : D ∈ H)
    (hCD : C ⊆ D) : h C ≤ h D := by
  rcases hCD.eq_or_ssubset with rfl | hs
  · exact le_rfl
  · exact (T.mono C hC D hD hs).le

private theorem singleton_mem (T : Dated d H h par) (x : Fin N) : ({x} : Finset (Fin N)) ∈ H :=
  T.hier.2.2.1 x (mem_univ x)

private theorem date_le_par (T : Dated d H h par) {C : Finset (Fin N)} (hC : C ∈ H)
    (hne : C ≠ univ) : h C ≤ h (par C) :=
  (T.mono C hC _ (T.up C hC hne).1 (T.up C hC hne).2.1).le

-- The date of a cluster bounds the dissimilarity of any two of its distinct members.
private theorem le_date (T : Dated d H h par) {C : Finset (Fin N)} (hC : C ∈ H) {x y : Fin N}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : (d x y : ℝ) ≤ h C := by
  classical
  obtain ⟨D, hD, hmin⟩ := (H.filter fun D => x ∈ D ∧ y ∈ D).exists_min_image card
    ⟨C, mem_filter.2 ⟨hC, hx, hy⟩⟩
  simp only [mem_filter] at hD hmin
  have key : ∀ E ∈ H, x ∈ E → y ∈ E → D ⊆ E := fun E hE hxE hyE => by
    rcases T.nested hD.1 hE hD.2.1 hxE with h1 | h1
    · exact h1
    · rcases h1.eq_or_ssubset with h2 | h2
      · exact h2.ge
      · exact absurd (hmin E ⟨hE, hxE, hyE⟩) (not_le.2 (card_lt_card h2))
  exact (T.dist x y hxy D hD.1 hD.2.1 hD.2.2 key).trans (T.date_mono hD.1 hC (key C hC hx hy))

-- A cluster with two distinct members has a child: a cluster strictly inside it whose parent
-- it is.
private theorem exists_child (T : Dated d H h par) {C : Finset (Fin N)} (hC : C ∈ H)
    {x y : Fin N} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ D ∈ H, D ⊂ C ∧ D ≠ univ ∧ par D = C := by
  classical
  have hxC : ({x} : Finset (Fin N)) ⊂ C :=
    Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hx, fun h' => hxy (by
      rw [← h'] at hy; exact (mem_singleton.1 hy).symm)⟩
  obtain ⟨D, hD, hmax⟩ := (H.filter fun D => x ∈ D ∧ D ⊂ C).exists_max_image card
    ⟨{x}, mem_filter.2 ⟨T.singleton_mem x, mem_singleton_self x, hxC⟩⟩
  simp only [mem_filter] at hD hmax
  have hDu : D ≠ univ := fun h' => (hD.2.2.trans_le (subset_univ C)).ne h'
  obtain ⟨hp, hDp, hmin⟩ := T.up D hD.1 hDu
  refine ⟨D, hD.1, hD.2.2, hDu, ?_⟩
  rcases (hmin C hC hD.2.2).eq_or_ssubset with h' | h'
  · exact h'
  · exact absurd (hmax _ ⟨hp, hDp.subset hD.2.1, h'⟩) (not_le.2 (card_lt_card hDp))

end Dated

-- The parts of a dated hierarchy: the clusters other than the root that are dated below `4` and
-- whose parent is dated `4` or later.
open Classical in
private noncomputable def parts (H : Finset (Finset (Fin N))) (h : Finset (Fin N) → ℝ)
    (par : Finset (Fin N) → Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (H.erase univ).filter fun C => h C < 4 ∧ 4 ≤ h (par C)

-- A date clamped to the band below `2`, and to the band from `2` to `4`.
private noncomputable def lo (t : ℝ) : ℝ := min t 2

private noncomputable def mid (t : ℝ) : ℝ := max 2 (min t 4)

private theorem band {a b : ℝ} (hab : a ≤ b) : (lo b - lo a) + (mid b - mid a) ≤ b - a := by
  simp only [lo, mid, min_def, max_def]
  split_ifs <;> linarith

namespace Dated

variable {d : Fin N → Fin N → ℕ} {H : Finset (Finset (Fin N))} {h : Finset (Fin N) → ℝ}
  {par : Finset (Fin N) → Finset (Fin N)}

-- Below date `2`, each leaf edge has length `2`: the total is the number of species.
private theorem card_le_sum_lo (T : Dated d H h par) (hd2 : ∀ x y, x ≠ y → 2 ≤ d x y)
    (hN : 2 ≤ N) : (N : ℝ) ≤ ∑ C ∈ H.erase univ, (lo (h (par C)) - lo (h C)) / 2 := by
  classical
  have hne : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ univ := fun x hx => by
    have h1 : (univ : Finset (Fin N)).card = 1 := by rw [← hx, card_singleton]
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have hsub : univ.image (fun x : Fin N => ({x} : Finset (Fin N))) ⊆ H.erase univ := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := mem_image.1 hC
    exact mem_erase.2 ⟨hne x, T.singleton_mem x⟩
  have hnn : ∀ C ∈ H.erase univ, 0 ≤ (lo (h (par C)) - lo (h C)) / 2 := fun C hC => by
    obtain ⟨hCu, hCH⟩ := mem_erase.1 hC
    have : lo (h C) ≤ lo (h (par C)) := min_le_min_right 2 (T.date_le_par hCH hCu)
    linarith
  calc (N : ℝ) = ∑ _C ∈ univ.image (fun x : Fin N => ({x} : Finset (Fin N))), (1 : ℝ) := by
        rw [sum_const, card_image_of_injective _ singleton_injective, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = ∑ C ∈ univ.image (fun x : Fin N => ({x} : Finset (Fin N))),
          (lo (h (par C)) - lo (h C)) / 2 := by
        refine sum_congr rfl fun C hC => ?_
        obtain ⟨x, -, rfl⟩ := mem_image.1 hC
        obtain ⟨hp, hxp, -⟩ := T.up _ (T.singleton_mem x) (hne x)
        obtain ⟨y, hy, hyx⟩ : ∃ y ∈ par {x}, y ≠ x := by
          by_contra hcon
          push Not at hcon
          exact hxp.ne (eq_singleton_iff_unique_mem.2 ⟨hxp.subset (mem_singleton_self x),
            hcon⟩).symm
        have h2' : (2 : ℝ) ≤ d x y := by exact_mod_cast hd2 x y hyx.symm
        have h2 : (2 : ℝ) ≤ h (par {x}) :=
          h2'.trans (T.le_date hp (hxp.subset (mem_singleton_self x)) hy hyx.symm)
        simp only [lo, T.leaf x, min_eq_right h2]
        norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun C hC _ => hnn C hC

-- Between dates `2` and `4`, the edges below a cluster have total length at least its date
-- (clamped to that band) minus `2`.
private theorem mid_sub_le (T : Dated d H h par) (C : Finset (Fin N)) (hC : C ∈ H) :
    (mid (h C) - 2) / 2 ≤ ∑ D ∈ H.filter (· ⊂ C), (mid (h (par D)) - mid (h D)) / 2 := by
  classical
  induction C using Finset.strongInduction with
  | H C ih =>
    have hnn : ∀ D ∈ H.filter (· ⊂ C), 0 ≤ (mid (h (par D)) - mid (h D)) / 2 := fun D hD => by
      obtain ⟨hDH, hDC⟩ := mem_filter.1 hD
      have : mid (h D) ≤ mid (h (par D)) :=
        max_le_max le_rfl (min_le_min_right 4 (T.date_le_par hDH (ne_top_of_lt hDC)))
      linarith
    by_cases hpair : ∃ x ∈ C, ∃ y ∈ C, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair
      obtain ⟨D, hD, hDC, -, hpD⟩ := T.exists_child hC hx hy hxy
      have hsub : insert D (H.filter (· ⊂ D)) ⊆ H.filter (· ⊂ C) := by
        intro E hE
        rcases mem_insert.1 hE with rfl | hE
        · exact mem_filter.2 ⟨hD, hDC⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.trans hDC⟩
      have hDnot : D ∉ H.filter (· ⊂ D) := fun h' => (mem_filter.1 h').2.ne rfl
      calc (mid (h C) - 2) / 2
          = (mid (h (par D)) - mid (h D)) / 2 + (mid (h D) - 2) / 2 := by rw [hpD]; ring
        _ ≤ (mid (h (par D)) - mid (h D)) / 2 +
              ∑ E ∈ H.filter (· ⊂ D), (mid (h (par E)) - mid (h E)) / 2 := by
            gcongr
            exact ih D hDC hD
        _ = ∑ E ∈ insert D (H.filter (· ⊂ D)), (mid (h (par E)) - mid (h E)) / 2 := by
            rw [sum_insert hDnot]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun E hE _ => hnn E hE
    · push Not at hpair
      obtain ⟨x, hx⟩ := (T.hier.2.1 C hC).1
      have hCx : C = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => hpair y hy x hx⟩
      have h0 : (mid (h C) - 2) / 2 = 0 := by
        rw [hCx, T.leaf]
        norm_num [mid]
      rw [h0]
      exact sum_nonneg hnn

private theorem parts_mem {P : Finset (Fin N)} (hP : P ∈ parts H h par) :
    P ∈ H ∧ P ≠ univ ∧ h P < 4 ∧ 4 ≤ h (par P) := by
  classical
  simp only [parts, mem_filter, mem_erase] at hP
  exact ⟨hP.1.2, hP.1.1, hP.2⟩

-- Two distinct parts are disjoint: no cluster lies inside both.
private theorem parts_disjoint (T : Dated d H h par) {P Q : Finset (Fin N)}
    (hP : P ∈ parts H h par) (hQ : Q ∈ parts H h par) {x : Fin N} (hxP : x ∈ P) (hxQ : x ∈ Q) :
    P = Q := by
  obtain ⟨hPH, hPu, hP4, hPp⟩ := parts_mem hP
  obtain ⟨hQH, hQu, hQ4, hQp⟩ := parts_mem hQ
  by_contra hPQ
  rcases T.nested hPH hQH hxP hxQ with h1 | h1
  · have := T.date_mono (T.up P hPH hPu).1 hQH
      ((T.up P hPH hPu).2.2 Q hQH (Finset.ssubset_iff_subset_ne.2 ⟨h1, hPQ⟩))
    linarith
  · have := T.date_mono (T.up Q hQH hQu).1 hPH
      ((T.up Q hQH hQu).2.2 P hPH (Finset.ssubset_iff_subset_ne.2 ⟨h1, Ne.symm hPQ⟩))
    linarith

-- Between dates `2` and `4`, each part contributes at least `1`.
private theorem card_parts_le_sum_mid (T : Dated d H h par) :
    ((parts H h par).card : ℝ) ≤ ∑ C ∈ H.erase univ, (mid (h (par C)) - mid (h C)) / 2 := by
  classical
  have hnn : ∀ C ∈ H.erase univ, 0 ≤ (mid (h (par C)) - mid (h C)) / 2 := fun C hC => by
    obtain ⟨hCu, hCH⟩ := mem_erase.1 hC
    have : mid (h C) ≤ mid (h (par C)) :=
      max_le_max le_rfl (min_le_min_right 4 (T.date_le_par hCH hCu))
    linarith
  have hmem : ∀ {P D}, P ∈ parts H h par → D ∈ insert P (H.filter (· ⊂ P)) → D ∈ H ∧ D ⊆ P :=
    fun hP hD => by
      rcases mem_insert.1 hD with rfl | hD
      · exact ⟨(parts_mem hP).1, le_rfl⟩
      · exact ⟨(mem_filter.1 hD).1, (mem_filter.1 hD).2.subset⟩
  have hdisj : (parts H h par : Set (Finset (Fin N))).PairwiseDisjoint
      fun P => insert P (H.filter (· ⊂ P)) := by
    intro P hP Q hQ hPQ
    refine disjoint_left.2 fun D hDP hDQ => hPQ ?_
    obtain ⟨hDH, hDsP⟩ := hmem hP hDP
    obtain ⟨-, hDsQ⟩ := hmem hQ hDQ
    obtain ⟨x, hx⟩ := (T.hier.2.1 D hDH).1
    exact T.parts_disjoint hP hQ (hDsP hx) (hDsQ hx)
  have hsub : (parts H h par).biUnion (fun P => insert P (H.filter (· ⊂ P))) ⊆ H.erase univ := by
    intro D hD
    obtain ⟨P, hP, hDP⟩ := mem_biUnion.1 hD
    obtain ⟨hDH, hDsP⟩ := hmem hP hDP
    obtain ⟨-, hPu, -, -⟩ := parts_mem hP
    exact mem_erase.2 ⟨fun e => hPu (eq_univ_of_forall fun y => hDsP (e ▸ mem_univ y)), hDH⟩
  calc ((parts H h par).card : ℝ) = ∑ _P ∈ parts H h par, (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ P ∈ parts H h par, ∑ D ∈ insert P (H.filter (· ⊂ P)),
          (mid (h (par D)) - mid (h D)) / 2 := by
        refine sum_le_sum fun P hP => ?_
        obtain ⟨hPH, -, hP4, hPp⟩ := parts_mem hP
        have hPnot : P ∉ H.filter (· ⊂ P) := fun h' => (mem_filter.1 h').2.ne rfl
        rw [sum_insert hPnot]
        have h1 := T.mid_sub_le P hPH
        have h2 : mid (h (par P)) = 4 := by
          simp only [mid, min_eq_right hPp]
          norm_num
        have h3 : mid (h P) ≤ 4 := max_le (by norm_num) (min_le_right _ _)
        linarith
    _ = ∑ D ∈ (parts H h par).biUnion (fun P => insert P (H.filter (· ⊂ P))),
          (mid (h (par D)) - mid (h D)) / 2 := (sum_biUnion hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun D hD _ => hnn D hD

-- The total weight is at least the number of species plus the number of parts.
private theorem card_add_card_parts_le (T : Dated d H h par) (hd2 : ∀ x y, x ≠ y → 2 ≤ d x y)
    (hN : 2 ≤ N) :
    (N : ℝ) + (parts H h par).card ≤ ∑ C ∈ H.erase univ, (h (par C) - h C) / 2 := by
  have h1 := T.card_le_sum_lo hd2 hN
  have h2 := T.card_parts_le_sum_mid
  have h3 : ∑ C ∈ H.erase univ, ((lo (h (par C)) - lo (h C)) / 2 +
      (mid (h (par C)) - mid (h C)) / 2) ≤ ∑ C ∈ H.erase univ, (h (par C) - h C) / 2 :=
    sum_le_sum fun C hC => by
      have := band (T.date_le_par (mem_erase.1 hC).2 (mem_erase.1 hC).1)
      linarith
  rw [sum_add_distrib] at h3
  linarith

-- Every species lies in a part, when the root is dated `4` or later.
private theorem exists_part (T : Dated d H h par) (hroot : 4 ≤ h univ) (x : Fin N) :
    ∃ P ∈ parts H h par, x ∈ P := by
  classical
  obtain ⟨M, hM, hmax⟩ := (H.filter fun C => x ∈ C ∧ h C < 4).exists_max_image card
    ⟨{x}, mem_filter.2 ⟨T.singleton_mem x, mem_singleton_self x, by rw [T.leaf]; norm_num⟩⟩
  simp only [mem_filter] at hM hmax
  have hMu : M ≠ univ := fun e => by
    rw [e] at hM
    linarith [hM.2.2]
  refine ⟨M, ?_, hM.2.1⟩
  simp only [parts, mem_filter, mem_erase]
  refine ⟨⟨hMu, hM.1⟩, hM.2.2, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hp, hMp, -⟩ := T.up M hM.1 hMu
  exact absurd (hmax _ ⟨hp, hMp.subset hM.2.1, hlt⟩) (not_le.2 (card_lt_card hMp))

-- Two distinct members of a part have dissimilarity below `4`.
private theorem lt_four_of_mem_parts (T : Dated d H h par) {P : Finset (Fin N)}
    (hP : P ∈ parts H h par) {x y : Fin N} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    d x y < 4 := by
  obtain ⟨hPH, -, hP4, -⟩ := parts_mem hP
  have := T.le_date hPH hx hy hxy
  exact_mod_cast this.trans_lt hP4

end Dated

end Dated

/-! ### The instance map -/

open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)

-- The dissimilarity of the species `a` and `b`: `0` on the diagonal, `2` between vertices joined
-- by an edge of `E`, in either orientation, and `4` otherwise.
private def dist (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a = b then 0 else if (a, b) ∈ E ∨ (b, a) ∈ E then 2 else 4

private theorem dist_of_ne {E : List (ℕ × ℕ)} {a b : ℕ} (hab : a ≠ b) :
    dist E a b = if (a, b) ∈ E ∨ (b, a) ∈ E then 2 else 4 :=
  ite_eq_right hab

-- The rows of the matrix on the species `0, …, n`; the species `n` is adjacent to no vertex.
private def rows (n : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (n + 1)).map fun a => (List.range (n + 1)).map fun b => dist E a b

private theorem entry_rows {n : ℕ} {E : List (ℕ × ℕ)} (K : ℕ) {a b : ℕ} (ha : a < n + 1)
    (hb : b < n + 1) : entry (rows n E, K) a b = dist E a b := by
  simp [entry, rows, List.getD_eq_getElem?_getD, List.getElem?_range ha,
    List.getElem?_range hb]

-- The species `n` is at dissimilarity `4` from every other species.
private theorem dist_last {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {b : ℕ}
    (hb : b ≠ n) : dist E n b = 4 := by
  rw [dist_of_ne (Ne.symm hb), ite_eq_right]
  rintro (he | he)
  · exact absurd (hE _ he).1 (lt_irrefl n)
  · exact absurd (hE _ he).2 (lt_irrefl n)

-- A dated hierarchy for the dissimilarity `dist E` on `n + 1` species, of weight at most `n + 5`,
-- gives a partition of the vertices `0, …, n - 1` into at most three cliques.
private theorem feasible_of_dated {n N : ℕ} {E : List (ℕ × ℕ)} (hn : 1 ≤ n) (hN : N = n + 1)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {d : Fin N → Fin N → ℕ}
    (hent : ∀ x y : Fin N, d x y = dist E x y) {H : Finset (Finset (Fin N))}
    {h : Finset (Fin N) → ℝ} {par : Finset (Fin N) → Finset (Fin N)} (T : Dated d H h par)
    (hW : ∑ C ∈ H.erase univ, (h (par C) - h C) / 2 ≤ n + 5) :
    PartitionIntoCliquesFeasible (n, E, 3) := by
  classical
  have hd2 : ∀ x y : Fin N, x ≠ y → 2 ≤ d x y := fun x y hxy => by
    rw [hent, dist_of_ne (Fin.val_ne_of_ne hxy)]
    split_ifs <;> omega
  let z : Fin N := ⟨n, by omega⟩
  have hz : ∀ y : Fin N, y ≠ z → d z y = 4 := fun y hy => by
    rw [hent]
    exact dist_last hE (fun e => hy (Fin.ext e))
  let v0 : Fin N := ⟨0, by omega⟩
  have hv0 : v0 ≠ z := fun e => by
    have := congrArg Fin.val e
    simp only [v0, z] at this
    omega
  have hroot : 4 ≤ h univ := by
    have := T.le_date T.hier.1 (mem_univ z) (mem_univ v0) hv0.symm
    rwa [hz v0 hv0, Nat.cast_ofNat] at this
  have hcard : (parts H h par).card ≤ 4 := by
    have h1 := T.card_add_card_parts_le hd2 (by omega)
    have h2 : (N : ℝ) = n + 1 := by exact_mod_cast hN
    have h3 : ((parts H h par).card : ℝ) ≤ 4 := by linarith
    exact_mod_cast h3
  obtain ⟨Pz, hPz, hzPz⟩ := T.exists_part hroot z
  have hsep : ∀ {P} (hP : P ∈ parts H h par) (y : Fin N), y ∈ P → y ≠ z → z ∉ P :=
    fun hP y hy hyz hzP => by
      have := T.lt_four_of_mem_parts hP hzP hy hyz.symm
      rw [hz y hyz] at this
      exact lt_irrefl 4 this
  let sp : Fin n → Fin N := fun v => ⟨v, by omega⟩
  have hsp : ∀ v, sp v ≠ z := fun v e => by
    have := congrArg Fin.val e
    simp only [sp, z] at this
    omega
  choose M hM hvM using fun v : Fin n => T.exists_part hroot (sp v)
  have hMne : ∀ v, M v ∈ (parts H h par).erase Pz := fun v =>
    mem_erase.2 ⟨fun e => hsep (hM v) (sp v) (hvM v) (hsp v) (e ▸ hzPz), hM v⟩
  refine ⟨((parts H h par).erase Pz).card, ?_, fun v => ((parts H h par).erase Pz).equivFin
    ⟨M v, hMne v⟩, fun j => ?_⟩
  · change _ ≤ 3
    rw [card_erase_of_mem hPz]
    omega
  · intro v hv w hw hvw
    have hv' : ((parts H h par).erase Pz).equivFin ⟨M v, hMne v⟩ = j := hv
    have hw' : ((parts H h par).erase Pz).equivFin ⟨M w, hMne w⟩ = j := hw
    have hMvw : M v = M w :=
      congrArg Subtype.val (((parts H h par).erase Pz).equivFin.injective (hv'.trans hw'.symm))
    have hne : sp v ≠ sp w := fun e => hvw (Fin.ext (by simpa [sp] using congrArg Fin.val e))
    have hlt := T.lt_four_of_mem_parts (hM v) (hvM v) (hMvw ▸ hvM w) hne
    rw [hent] at hlt
    have hvw' : (v : ℕ) ≠ w := Fin.val_ne_of_ne hvw
    simp only [dist, sp, hvw', ↓reduceIte] at hlt
    split_ifs at hlt with ha
    · rw [PartitionIntoCliques.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨hvw, ha⟩
    · omega

-- A tree of weight at most `n + 5` gives a partition of the vertices into at most three cliques.
private theorem feasible_of_tree {n : ℕ} {E : List (ℕ × ℕ)} (hn : 1 ≤ n)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hT : MinimumUltrametricTreeFeasible (rows n E, n + 5)) :
    PartitionIntoCliquesFeasible (n, E, 3) := by
  obtain ⟨H, h, par, hH, hleaf, hmono, hup, hdist, hW⟩ := hT
  have hN : (rows n E, n + 5).1.length = n + 1 := by simp [rows]
  refine feasible_of_dated hn hN hE (fun x y => entry_rows _ (hN ▸ x.2) (hN ▸ y.2))
    ⟨hH, hleaf, hmono, hup, hdist⟩ ?_
  simpa using hW

-- A partition of the vertices `0, …, n - 1` into at most three cliques gives a dated hierarchy
-- for the dissimilarity `dist E` on `n + 1` species, of weight at most `n + 5`: the classes with
-- two or more vertices are clusters dated `2`, below the root dated `4`.
private theorem dated_of_feasible {n N : ℕ} {E : List (ℕ × ℕ)} (hn : 1 ≤ n) (hN : N = n + 1)
    (hP : PartitionIntoCliquesFeasible (n, E, 3)) :
    ∃ (H : Finset (Finset (Fin N))) (h : Finset (Fin N) → ℝ)
      (par : Finset (Fin N) → Finset (Fin N)),
      Dated (fun x y : Fin N => dist E x y) H h par ∧
        ∑ C ∈ H.erase univ, (h (par C) - h C) / 2 ≤ n + 5 := by
  classical
  obtain ⟨k, hk, c, hc⟩ := hP
  let B : Fin k → Finset (Fin N) := fun j =>
    univ.filter fun y => ∃ hy : (y : ℕ) < n, c ⟨y, hy⟩ = j
  let cls : Fin N → Finset (Fin N) := fun x => if hx : (x : ℕ) < n then B (c ⟨x, hx⟩) else ∅
  let big : Finset (Finset (Fin N)) := (univ.filter fun j => 2 ≤ (B j).card).image B
  let H : Finset (Finset (Fin N)) :=
    insert univ (univ.image (fun x => ({x} : Finset (Fin N))) ∪ big)
  let h : Finset (Fin N) → ℝ := fun C => if C = univ then 4 else if C.card = 1 then 0 else 2
  let par : Finset (Fin N) → Finset (Fin N) := fun C =>
    if C.card = 1 ∧ 2 ≤ (C.biUnion cls).card then C.biUnion cls else univ
  -- basic facts
  let z : Fin N := ⟨n, by omega⟩
  have memB : ∀ {j y}, y ∈ B j ↔ ∃ hy : (y : ℕ) < n, c ⟨y, hy⟩ = j := by
    intro j y
    simp [B]
  have hzB : ∀ j, z ∉ B j := fun j hz => by
    obtain ⟨hy, -⟩ := memB.1 hz
    exact lt_irrefl n hy
  have hBu : ∀ j, B j ≠ univ := fun j e => hzB j (e ▸ mem_univ z)
  have hBdisj : ∀ {i j}, i ≠ j → Disjoint (B i) (B j) := fun hij => disjoint_left.2
    fun y hi hj => by
      obtain ⟨hy, rfl⟩ := memB.1 hi
      obtain ⟨hy', e⟩ := memB.1 hj
      exact hij e
  have hsingle_ne : ∀ x : Fin N, ({x} : Finset (Fin N)) ≠ univ := fun x e => by
    have h1 : (univ : Finset (Fin N)).card = 1 := by rw [← e, card_singleton]
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have hmemH : ∀ {C}, C ∈ H ↔ C = univ ∨ (∃ x, C = {x}) ∨ ∃ j, 2 ≤ (B j).card ∧ B j = C := by
    intro C
    simp only [H, big, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h1 | ⟨x, rfl⟩ | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨x, rfl⟩)
      · exact Or.inr (Or.inr h1)
    · rintro (h1 | ⟨x, rfl⟩ | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨x, rfl⟩)
      · exact Or.inr (Or.inr h1)
  have hcls : ∀ {x : Fin N} (hx : (x : ℕ) < n), cls x = B (c ⟨x, hx⟩) := fun hx => by
    simp [cls, hx]
  have hcls_self : ∀ {x : Fin N}, (x : ℕ) < n → x ∈ cls x := fun hx => by
    rw [hcls hx]
    exact memB.2 ⟨hx, rfl⟩
  -- two members of a class are adjacent
  have hadj : ∀ {j} {x y : Fin N}, x ∈ B j → y ∈ B j → x ≠ y →
      ((x : ℕ), (y : ℕ)) ∈ E ∨ ((y : ℕ), (x : ℕ)) ∈ E := by
    intro j x y hx hy hxy
    obtain ⟨hx', rfl⟩ := memB.1 hx
    obtain ⟨hy', e⟩ := memB.1 hy
    have h1 := hc (c ⟨x, hx'⟩) (show c ⟨x, hx'⟩ = c ⟨x, hx'⟩ from rfl) e
      (fun e' => hxy (Fin.ext (by simpa using congrArg Fin.val e')))
    rw [PartitionIntoCliques.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at h1
    exact h1.2
  have hclsB : ∀ {x y : Fin N}, y ∈ cls x → ∃ hx : (x : ℕ) < n, y ∈ B (c ⟨x, hx⟩) := by
    intro x y hy
    by_cases hx : (x : ℕ) < n
    · exact ⟨hx, by rwa [hcls hx] at hy⟩
    · simp [cls, hx] at hy
  have hBcls : ∀ {j} {x : Fin N}, x ∈ B j → cls x = B j := fun hx => by
    obtain ⟨hx', rfl⟩ := memB.1 hx
    exact hcls hx'
  have hBne : ∀ {j}, 2 ≤ (B j).card → (B j).Nonempty := fun h2 => card_pos.1 (by omega)
  have hBsub : ∀ {i j}, B i ⊆ B j → (B i).Nonempty → i = j := fun hij hne => by
    obtain ⟨y, hy⟩ := hne
    by_contra e
    exact disjoint_left.1 (hBdisj e) hy (hij hy)
  have hh_univ : h univ = 4 := by simp [h]
  have hh_single : ∀ x, h {x} = 0 := fun x => by simp [h, hsingle_ne x]
  have hh_B : ∀ {j}, 2 ≤ (B j).card → h (B j) = 2 := by
    intro j h2
    have : (B j).card ≠ 1 := by omega
    simp [h, hBu, this]
  have hpar_big : ∀ {x}, 2 ≤ (cls x).card → par {x} = cls x := by
    intro x h2
    simp [par, h2]
  have hpar_small : ∀ {x}, ¬ 2 ≤ (cls x).card → par {x} = univ := by
    intro x h2
    simp [par, h2]
  have hpar_B : ∀ {j}, 2 ≤ (B j).card → par (B j) = univ := by
    intro j h2
    have : (B j).card ≠ 1 := by omega
    simp [par, this]
  have hne_of_ssubset_single : ∀ {C : Finset (Fin N)} {y}, C ⊂ {y} → C.Nonempty → False :=
    fun hC hne => hne.ne_empty (ssubset_singleton_iff.1 hC)
  -- the dated hierarchy
  have hier : IsHierarchy univ H := by
    refine ⟨mem_insert_self _ _, fun C hC => ⟨?_, subset_univ C⟩, fun x _ => ?_, ?_⟩
    · rcases hmemH.1 hC with rfl | ⟨x, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨z, mem_univ z⟩
      · exact singleton_nonempty x
      · exact hBne hj
    · exact hmemH.2 (Or.inr (Or.inl ⟨x, rfl⟩))
    · intro C hC D hD
      rcases hmemH.1 hC with rfl | ⟨x, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl (subset_univ D))
      · by_cases hxD : x ∈ D
        · exact Or.inl (singleton_subset_iff.2 hxD)
        · exact Or.inr (Or.inr (disjoint_singleton_left.2 hxD))
      · rcases hmemH.1 hD with rfl | ⟨y, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl (subset_univ _)
        · by_cases hy : y ∈ B i
          · exact Or.inr (Or.inl (singleton_subset_iff.2 hy))
          · exact Or.inr (Or.inr (disjoint_singleton_right.2 hy))
        · by_cases hij : i = j
          · exact Or.inl (hij ▸ le_rfl)
          · exact Or.inr (Or.inr (hBdisj hij))
  have hNe : ∀ {C}, C ∈ H → C.Nonempty := fun hC => (hier.2.1 _ hC).1
  have hmono : ∀ C ∈ H, ∀ D ∈ H, C ⊂ D → h C < h D := by
    intro C hC D hD hCD
    have hCu : C ≠ univ := fun e => by
      rw [e] at hCD
      exact hCD.2 (subset_univ D)
    have hC2 : h C ≤ 2 := by
      simp only [h, hCu, ↓reduceIte]
      split_ifs <;> norm_num
    rcases hmemH.1 hD with rfl | ⟨y, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [hh_univ]
      linarith
    · exact (hne_of_ssubset_single hCD (hNe hC)).elim
    · rw [hh_B hj]
      rcases hmemH.1 hC with rfl | ⟨x, rfl⟩ | ⟨i, hi, rfl⟩
      · exact (hCu rfl).elim
      · rw [hh_single]
        norm_num
      · exact absurd (hBsub hCD.subset (hBne hi) ▸ hCD) (lt_irrefl _)
  have hup : ∀ C ∈ H, C ≠ univ → par C ∈ H ∧ C ⊂ par C ∧ ∀ D ∈ H, C ⊂ D → par C ⊆ D := by
    intro C hC hCu
    rcases hmemH.1 hC with rfl | ⟨x, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (hCu rfl).elim
    · by_cases h2 : 2 ≤ (cls x).card
      · rw [hpar_big h2]
        have hx : (x : ℕ) < n := by
          by_contra hx
          simp [cls, hx] at h2
        refine ⟨hmemH.2 (Or.inr (Or.inr ⟨_, by rwa [← hcls hx], (hcls hx).symm⟩)),
          Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 (hcls_self hx), fun e => by
            rw [← e, card_singleton] at h2
            omega⟩, fun D hD hxD => ?_⟩
        rcases hmemH.1 hD with rfl | ⟨y, rfl⟩ | ⟨j, hj, rfl⟩
        · exact subset_univ _
        · exact (hne_of_ssubset_single hxD (singleton_nonempty x)).elim
        · rw [hBcls (hxD.subset (mem_singleton_self x))]
      · rw [hpar_small h2]
        refine ⟨mem_insert_self _ _, Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _,
          hsingle_ne x⟩, fun D hD hxD => ?_⟩
        rcases hmemH.1 hD with rfl | ⟨y, rfl⟩ | ⟨j, hj, rfl⟩
        · exact le_rfl
        · exact (hne_of_ssubset_single hxD (singleton_nonempty x)).elim
        · exact absurd (hBcls (hxD.subset (mem_singleton_self x)) ▸ hj) h2
    · rw [hpar_B hj]
      refine ⟨mem_insert_self _ _, Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, hBu j⟩,
        fun D hD hBD => ?_⟩
      rcases hmemH.1 hD with rfl | ⟨y, rfl⟩ | ⟨i, hi, rfl⟩
      · exact le_rfl
      · exact (hne_of_ssubset_single hBD (hBne hj)).elim
      · exact absurd (hBsub hBD.subset (hBne hj) ▸ hBD) (lt_irrefl _)
  have hdist : ∀ x y : Fin N, x ≠ y → ∀ C ∈ H, x ∈ C → y ∈ C →
      (∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) → (dist E x y : ℝ) ≤ h C := by
    intro x y hxy C hC hx hy hmin
    have hxy' : (x : ℕ) ≠ y := Fin.val_ne_of_ne hxy
    by_cases hs : ∃ j, x ∈ B j ∧ y ∈ B j
    · obtain ⟨j, hxj, hyj⟩ := hs
      have h2 : 2 ≤ (B j).card := Finset.one_lt_card.2 ⟨x, hxj, y, hyj, hxy⟩
      have hCB := hmin _ (hmemH.2 (Or.inr (Or.inr ⟨j, h2, rfl⟩))) hxj hyj
      have hCu : C ≠ univ := fun e => hBu j (eq_univ_of_forall fun w => hCB (e ▸ mem_univ w))
      have hC1 : C.card ≠ 1 := fun e => by
        obtain ⟨a, rfl⟩ := card_eq_one.1 e
        exact hxy ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm)
      have hd : dist E x y = 2 := by rw [dist_of_ne hxy', ite_eq_left (hadj hxj hyj hxy)]
      simp [h, hCu, hC1, hd]
    · have hCu : C = univ := by
        rcases hmemH.1 hC with e | ⟨a, rfl⟩ | ⟨j, -, rfl⟩
        · exact e
        · exact (hxy ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm)).elim
        · exact (hs ⟨j, hx, hy⟩).elim
      rw [hCu, hh_univ]
      have : dist E x y ≤ 4 := by
        rw [dist_of_ne hxy']
        split_ifs <;> omega
      exact_mod_cast this
  refine ⟨H, h, par, ⟨hier, hh_single, hmono, hup, hdist⟩, ?_⟩
  -- the weight: one per species, one more for each species outside the classes of two or more
  -- vertices, and one for each such class
  have hS : ∀ x, (h (par {x}) - h {x}) / 2 = if 2 ≤ (cls x).card then 1 else 2 := fun x => by
    rw [hh_single]
    split_ifs with h2
    · have hx : (x : ℕ) < n := by
        by_contra hx
        simp [cls, hx] at h2
      rw [hpar_big h2, hcls hx, hh_B (by rwa [← hcls hx])]
      norm_num
    · rw [hpar_small h2, hh_univ]
      norm_num
  have hBig : ∀ C ∈ big, (h (par C) - h C) / 2 = 1 := fun C hC => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hC
    have hj2 : 2 ≤ (B j).card := (mem_filter.1 hj).2
    rw [hpar_B hj2, hh_univ, hh_B hj2]
    norm_num
  have hEr : H.erase univ = univ.image (fun x => ({x} : Finset (Fin N))) ∪ big := by
    apply erase_insert
    simp only [big, mem_union, mem_image, mem_univ, true_and, mem_filter, not_or, not_exists,
      not_and]
    exact ⟨fun x e => hsingle_ne x e, fun j _ e => hBu j e⟩
  have hdisjSB : Disjoint (univ.image (fun x => ({x} : Finset (Fin N)))) big := by
    rw [disjoint_left]
    intro C hC1 hC2
    obtain ⟨x, -, rfl⟩ := mem_image.1 hC1
    obtain ⟨j, hj, e⟩ := mem_image.1 hC2
    have := (mem_filter.1 hj).2
    rw [e, card_singleton] at this
    omega
  rw [hEr, sum_union hdisjSB, sum_image (fun x _ y _ e => singleton_injective e),
    sum_congr rfl hBig, sum_congr rfl (fun x _ => hS x)]
  have hsplit : ∀ x, (if 2 ≤ (cls x).card then (1 : ℝ) else 2) =
      1 + if ¬ 2 ≤ (cls x).card then 1 else 0 := fun x => by
    split_ifs <;> norm_num
  rw [sum_congr rfl (fun x _ => hsplit x), sum_add_distrib, sum_boole, sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  -- the counting bound
  let V : Finset (Fin n) := univ.filter fun v => ¬ 2 ≤ (B (c v)).card
  let sp : Fin n → Fin N := fun v => ⟨v, by omega⟩
  have hT : (univ.filter fun x : Fin N => ¬ 2 ≤ (cls x).card) ⊆ insert z (V.image sp) := by
    intro x hx
    rw [mem_insert, mem_image]
    by_cases hxn : (x : ℕ) < n
    · refine Or.inr ⟨⟨x, hxn⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
      have := (mem_filter.1 hx).2
      rwa [hcls hxn] at this
    · exact Or.inl (Fin.ext (by simp [z]; omega))
  have hVinj : Set.InjOn c V := fun v hv w hw e => by
    have hv' : sp v ∈ B (c v) := memB.2 ⟨v.2, rfl⟩
    have hw' : sp w ∈ B (c v) := memB.2 ⟨w.2, e.symm⟩
    have h1 : (B (c v)).card ≤ 1 := by
      have := (mem_filter.1 hv).2
      omega
    have := card_le_one.1 h1 _ hv' _ hw'
    exact Fin.ext (by simpa [sp] using congrArg Fin.val this)
  have hVJ : V.image c ⊆ univ.filter fun j => ¬ 2 ≤ (B j).card := fun j hj => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
  have hcount := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun j => 2 ≤ (B j).card)
  have h1 : (univ.filter fun x : Fin N => ¬ 2 ≤ (cls x).card).card ≤ 1 + V.card := by
    have := (card_le_card hT).trans (card_insert_le _ _)
    have h' : (V.image sp).card ≤ V.card := card_image_le
    omega
  have h2 : V.card ≤ (univ.filter fun j => ¬ 2 ≤ (B j).card).card := by
    rw [← card_image_of_injOn hVinj]
    exact card_le_card hVJ
  have h3 : big.card ≤ (univ.filter fun j => 2 ≤ (B j).card).card := card_image_le
  have hk3 : k ≤ 3 := hk
  rw [card_univ, Fintype.card_fin] at hcount
  have h4 : ((univ.filter fun x : Fin N => ¬ 2 ≤ (cls x).card).card : ℝ) + big.card ≤ 4 := by
    exact_mod_cast (by omega : (univ.filter fun x : Fin N => ¬ 2 ≤ (cls x).card).card +
      big.card ≤ 4)
  have hN' : (N : ℝ) = n + 1 := by exact_mod_cast hN
  linarith

-- A partition of the vertices into at most three cliques gives a tree of weight at most `n + 5`.
private theorem tree_of_feasible {n : ℕ} {E : List (ℕ × ℕ)} (hn : 1 ≤ n)
    (hP : PartitionIntoCliquesFeasible (n, E, 3)) :
    MinimumUltrametricTreeFeasible (rows n E, n + 5) := by
  have hl : (rows n E, n + 5).1.length = n + 1 := by simp [rows]
  obtain ⟨H, h, par, T, hW⟩ := dated_of_feasible hn hl hP
  have hent : ∀ x y : Fin (rows n E, n + 5).1.length,
      entry (rows n E, n + 5) x y = dist E x y := fun x y =>
    entry_rows _ (hl ▸ x.2) (hl ▸ y.2)
  refine ⟨H, h, par, T.hier, T.leaf, T.mono, T.up, fun x y hxy C hC hx hy hmin => ?_, ?_⟩
  · rw [hent]
    exact T.dist x y hxy C hC hx hy hmin
  · simpa using hW

-- The matrix is a metric on `n + 1 ≥ 1` species.
private theorem wellFormed_rows (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) :
    WellFormed (rows n E, K) := by
  have hl : (rows n E).length = n + 1 := by simp [rows]
  refine ⟨by simp only [hl]; omega, fun row hrow => ?_, fun a ha b hb => ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hrow
    simp [hl]
  · simp only [hl] at ha hb
    rw [entry_rows K ha hb, entry_rows K hb ha]
    refine ⟨⟨fun e => by simp [dist, e], fun e => ?_⟩, ?_, fun c hc => ?_⟩
    · by_contra hab
      rw [dist_of_ne hab] at e
      split_ifs at e
    · rcases eq_or_ne a b with rfl | hab
      · rfl
      · rw [dist_of_ne hab, dist_of_ne hab.symm]
        exact if_congr or_comm rfl rfl
    · simp only [hl] at hc
      rw [entry_rows K ha hc, entry_rows K hb hc]
      rcases eq_or_ne a c with rfl | hac
      · simp [dist]
      rcases eq_or_ne a b with rfl | hab
      · simp [dist]
      rcases eq_or_ne b c with rfl | hbc
      · simp [dist]
      rw [dist_of_ne hac, dist_of_ne hab, dist_of_ne hbc]
      split_ifs <;> omega

/-! ### Well-formed instances -/

-- No two positions of `E` carry the same edge, in either orientation.
private def pairOk (E : List (ℕ × ℕ)) : Bool :=
  !(E.zipIdx.any fun p => E.zipIdx.any fun q =>
    decide (q.2 < p.2) && ((decide (q.1.1 = p.1.1) && decide (q.1.2 = p.1.2)) ||
      (decide (q.1.1 = p.1.2) && decide (q.1.2 = p.1.1))))

private theorem pairOk_iff {E : List (ℕ × ℕ)} :
    pairOk E = true ↔ E.Pairwise fun a b => a ≠ b ∧ a ≠ b.swap := by
  rw [pairOk, Bool.not_eq_true', List.any_eq_false, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    have h1 := h (E[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj))
    rw [List.any_eq_true] at h1
    push Not at h1
    have h2 := h1 (E[i], i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
    simp only [hij, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ne_eq, not_or, not_and] at h2
    exact ⟨fun e => h2.1 (congrArg Prod.fst e) (congrArg Prod.snd e),
      fun e => h2.2 (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  · intro h p hp hany
    rw [List.any_eq_true] at hany
    obtain ⟨q, hq, hf⟩ := hany
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp hq
    obtain ⟨hpj, hpe⟩ := hp
    obtain ⟨hqi, hqe⟩ := hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf
    obtain ⟨hlt, hcase⟩ := hf
    obtain ⟨h1, h2⟩ := h q.2 p.2 hqi hpj hlt
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 (by rw [hqe, hpe]; exact Prod.ext e1 e2)
    · exact h2 (by rw [hqe, hpe]; exact Prod.ext e1 e2)

private theorem pairwise_iff {E : List (ℕ × ℕ)} (hloop : ∀ e ∈ E, e.1 ≠ e.2) :
    (E.Pairwise fun a b => a ≠ b ∧ a ≠ b.swap) ↔ E.Nodup ∧ ∀ e ∈ E, (e.2, e.1) ∉ E := by
  constructor
  · intro h
    refine ⟨h.imp fun h' => h'.1, fun e he hs => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hs
    rw [List.pairwise_iff_getElem] at h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (h i j hi hj hij).2 (by rw [hje]; rfl)
    · exact hloop _ he (congrArg Prod.fst hje)
    · exact (h j i hj hi hij).2 (by rw [hje]; rfl)
  · rintro ⟨hnd, hrev⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    refine ⟨fun e => (Nat.ne_of_lt hij) ((hnd.getElem_inj_iff).1 e), fun e => ?_⟩
    have := List.getElem_mem hi
    rw [e] at this
    exact hrev _ (List.getElem_mem hj) this

-- The checkable well-formedness: the bound is `3`, there are at least three vertices, and the
-- edge list is simple.
private def wfB (i : PartitionIntoCliquesInstance) : Bool :=
  decide (i.2.2 = 3) && !decide (i.1 < 3) &&
    !(i.2.1.any fun e => !(decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2))) &&
    pairOk i.2.1

private theorem wfB_iff (i : PartitionIntoCliquesInstance) :
    wfB i = true ↔ PartitionIntoCliquesFixedK.WellFormed 3 i := by
  obtain ⟨n, E, K⟩ := i
  have hedges : (!(E.any fun e => !(decide (e.1 < n) && decide (e.2 < n) &&
      !decide (e.1 = e.2)))) = true ↔ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    rw [Bool.not_eq_true', List.any_eq_false]
    refine forall₂_congr fun e _ => ?_
    simp [and_assoc]
  simp only [wfB, Bool.and_eq_true, hedges, pairOk_iff, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, PartitionIntoCliquesFixedK.WellFormed,
    PartitionIntoCliques.WellFormed]
  constructor
  · rintro ⟨⟨⟨hK, hn⟩, he⟩, hp⟩
    have hloop : ∀ e ∈ E, e.1 ≠ e.2 := fun e h => (he e h).2.2
    obtain ⟨hnd, hrev⟩ := (pairwise_iff hloop).1 hp
    exact ⟨⟨⟨hnd, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2, hrev e h⟩⟩, by omega,
      by omega⟩, hK⟩
  · rintro ⟨⟨⟨hnd, he⟩, hK0, hKn⟩, hK⟩
    have hloop : ∀ e ∈ E, e.1 ≠ e.2 := fun e h => (he e h).2.2.1
    exact ⟨⟨⟨hK, by omega⟩, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩⟩,
      (pairwise_iff hloop).2 ⟨hnd, fun e h => (he e h).2.2.2⟩⟩

-- With the bound `3`, a well-formed instance with more than `2 |E| + 3` vertices has four
-- vertices on no edge, which no partition into three cliques separates.
private theorem not_feasible_of_large {n : ℕ} {E : List (ℕ × ℕ)} (hlarge : 2 * E.length + 3 < n) :
    ¬ PartitionIntoCliquesFeasible (n, E, 3) := by
  classical
  rintro ⟨k, hk, c, hc⟩
  have hk3 : k ≤ 3 := hk
  let S : Finset ℕ := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  have hS : S.card ≤ 2 * E.length := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [List.length_append, List.length_map]
    omega
  let I : Finset (Fin n) := univ.filter fun v => (v : ℕ) ∉ S
  have hI : 4 ≤ I.card := by
    have h1 : (univ.filter fun v : Fin n => (v : ℕ) ∈ S).card ≤ S.card := by
      rw [← card_image_of_injective _ Fin.val_injective]
      refine card_le_card fun a ha => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      exact (mem_filter.1 hv).2
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun v : Fin n => (v : ℕ) ∈ S)
    rw [card_univ, Fintype.card_fin] at h2
    have hIe : I.card = (univ.filter fun v : Fin n => ¬ (v : ℕ) ∈ S).card := rfl
    omega
  obtain ⟨v, hv, w, hw, hvw, hcvw⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := I) (t := (univ : Finset (Fin k))) (by rw [card_univ, Fintype.card_fin]; omega)
    (f := c) (fun _ _ => mem_univ _)
  have hv' : (v : ℕ) ∉ S := by
    simp only [I, mem_filter] at hv
    exact hv.2
  have hadj := hc (c v) (show c v = c v from rfl) hcvw.symm hvw
  rw [PartitionIntoCliques.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  have hvS : (v : ℕ) ∈ S := by
    rcases hadj.2 with he | he
    · exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩))
    · exact List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩))
  exact hv' hvS

/-! ### The reduction from PARTITION INTO CLIQUES with `K = 3` -/

-- The number of species kept: `n` unless the instance is too large to be a yes-instance.
private def cap (i : PartitionIntoCliquesInstance) : ℕ := min i.1 (2 * i.2.1.length + 3)

-- An instance with no species, malformed.
private def junk : MinimumUltrametricTreeInstance := ([], 0)

private def toTree (i : PartitionIntoCliquesInstance) : MinimumUltrametricTreeInstance :=
  if wfB i && decide (i.1 ≤ 2 * i.2.1.length + 3) then (rows (cap i) i.2.1, cap i + 5) else junk

private theorem feasible_iff (i : PartitionIntoCliquesInstance) :
    PartitionIntoCliquesFixedK.WellFormed 3 i ∧ PartitionIntoCliquesFeasible i ↔
      WellFormed (toTree i) ∧ MinimumUltrametricTreeFeasible (toTree i) := by
  obtain ⟨n, E, K⟩ := i
  have hjunk : ¬ WellFormed junk := fun h => by simp [junk, WellFormed] at h
  by_cases hwf : PartitionIntoCliquesFixedK.WellFormed 3 (n, E, K)
  · have hb := (wfB_iff _).2 hwf
    obtain ⟨⟨⟨-, he⟩, -, hKn⟩, hK⟩ := hwf
    simp only at hK hKn
    subst hK
    by_cases hsize : n ≤ 2 * E.length + 3
    · have hcap : cap (n, E, 3) = n := min_eq_left hsize
      simp only [toTree, hb, hsize, decide_true, Bool.and_self, ↓reduceIte, hcap]
      refine ⟨fun h => ⟨wellFormed_rows n E _, tree_of_feasible (by omega) h.2⟩,
        fun h => ⟨(wfB_iff _).1 hb, feasible_of_tree (by omega)
          (fun e h' => ⟨(he e h').1, (he e h').2.1⟩) h.2⟩⟩
    · simp only [toTree, hb, hsize, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨fun h => absurd h.2 (not_feasible_of_large (by omega)), fun h => absurd h.1 hjunk⟩
  · have hb : wfB (n, E, K) = false := by
      rw [Bool.eq_false_iff, Ne, wfB_iff]
      exact hwf
    simp only [toTree, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => absurd h.1 hwf, fun h => absurd h.1 hjunk⟩

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem any_eq {δ : Type} (l : List δ) (p : δ → Bool) :
    l.any p = decide (0 < (l.flatMap fun d => if p d then [d] else []).length) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true, List.length_pos_iff_exists_mem]
  simp [List.mem_flatMap]

-- `any` over a list computed from the input, with a test that sees the input.
private theorem polyAny {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).any (p a) := by
  have hf : PolyRaw fun q : α × δ => if p q.1 q.2 then [q.2] else [] :=
    PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  have hl := PolyRaw.comp (PolyRaw.listFlatMap (f := fun a d => if p a d then [d] else []) hh hf)
    PolyRaw.length
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hl) PolyRaw.natLt).congr fun a =>
    (any_eq _ _).symm

private theorem polyPairOk : PolyRaw pairOk := by
  have hg : PolyRaw fun r : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      decide (r.2.2 < r.1.2.2) && ((decide (r.2.1.1 = r.1.2.1.1) &&
        decide (r.2.1.2 = r.1.2.1.2)) || (decide (r.2.1.1 = r.1.2.1.2) &&
          decide (r.2.1.2 = r.1.2.1.1))) := by
    have q2 := PolyRaw.comp (PolyRaw.snd (α := List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (PolyRaw.snd (α := ℕ × ℕ) (β := ℕ))
    have q11 := PolyRaw.comp (PolyRaw.snd (α := List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)) (PolyRaw.fst (α := ℕ) (β := ℕ)))
    have q12 := PolyRaw.comp (PolyRaw.snd (α := List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)))
      (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)) (PolyRaw.snd (α := ℕ) (β := ℕ)))
    have hp := PolyRaw.comp (PolyRaw.fst (β := (ℕ × ℕ) × ℕ))
      (PolyRaw.snd (α := List (ℕ × ℕ)) (β := (ℕ × ℕ) × ℕ))
    have p2 := PolyRaw.comp hp (PolyRaw.snd (α := ℕ × ℕ) (β := ℕ))
    have p11 := PolyRaw.comp hp
      (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)) (PolyRaw.fst (α := ℕ) (β := ℕ)))
    have p12 := PolyRaw.comp hp
      (PolyRaw.comp (PolyRaw.fst (α := ℕ × ℕ) (β := ℕ)) (PolyRaw.snd (α := ℕ) (β := ℕ)))
    have lt := PolyRaw.comp (PolyRaw.pair q2 p2) PolyRaw.natLt
    have e11 := PolyRaw.comp (PolyRaw.pair q11 p11) PolyRaw.natEq
    have e22 := PolyRaw.comp (PolyRaw.pair q12 p12) PolyRaw.natEq
    have e12 := PolyRaw.comp (PolyRaw.pair q11 p12) PolyRaw.natEq
    have e21 := PolyRaw.comp (PolyRaw.pair q12 p11) PolyRaw.natEq
    exact PolyRaw.boolOp (· && ·) lt (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· && ·) e11 e22)
      (PolyRaw.boolOp (· && ·) e12 e21))
  have hinner := polyAny (h := fun c : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => c.1.zipIdx)
    (p := fun c q => decide (q.2 < c.2.2) && ((decide (q.1.1 = c.2.1.1) &&
      decide (q.1.2 = c.2.1.2)) || (decide (q.1.1 = c.2.1.2) && decide (q.1.2 = c.2.1.1))))
    (PolyRaw.comp PolyRaw.fst PolyRaw.zipIdx) hg
  have houter := polyAny (h := fun E : List (ℕ × ℕ) => E.zipIdx)
    (p := fun E p => E.zipIdx.any fun q => decide (q.2 < p.2) && ((decide (q.1.1 = p.1.1) &&
      decide (q.1.2 = p.1.2)) || (decide (q.1.1 = p.1.2) && decide (q.1.2 = p.1.1))))
    PolyRaw.zipIdx hinner
  exact (PolyRaw.boolOp (fun x _ => !x) houter houter).congr fun E => rfl

private theorem polyWfB : PolyRaw wfB := by
  have hn : PolyRaw fun i : PartitionIntoCliquesInstance => i.1 := PolyRaw.fst
  have hE : PolyRaw fun i : PartitionIntoCliquesInstance => i.2.1 := PolyRaw.snd_fst
  have hK : PolyRaw fun i : PartitionIntoCliquesInstance => i.2.2 := PolyRaw.snd_snd
  have hq1 : PolyRaw fun q : PartitionIntoCliquesInstance × (ℕ × ℕ) => q.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hq2 : PolyRaw fun q : PartitionIntoCliquesInstance × (ℕ × ℕ) => q.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hqn : PolyRaw fun q : PartitionIntoCliquesInstance × (ℕ × ℕ) => q.1.1 :=
    PolyRaw.comp PolyRaw.fst hn
  have hloop := PolyRaw.comp (PolyRaw.pair hq1 hq2) PolyRaw.natEq
  have hok := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (PolyRaw.comp (PolyRaw.pair hq1 hqn) PolyRaw.natLt)
    (PolyRaw.comp (PolyRaw.pair hq2 hqn) PolyRaw.natLt))
    (PolyRaw.boolOp (fun x _ => !x) hloop hloop)
  have hedge := polyAny (h := fun i : PartitionIntoCliquesInstance => i.2.1)
    (p := fun i e => !(decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2))) hE
    (PolyRaw.boolOp (fun x _ => !x) hok hok)
  have hK3 := PolyRaw.comp (PolyRaw.pair hK (PolyRaw.const 3)) PolyRaw.natEq
  have hn3 := PolyRaw.comp (PolyRaw.pair hn (PolyRaw.const 3)) PolyRaw.natLt
  exact (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hK3
    (PolyRaw.boolOp (fun x _ => !x) hn3 hn3)) (PolyRaw.boolOp (fun x _ => !x) hedge hedge))
      (PolyRaw.comp hE polyPairOk)).congr fun i => rfl

private theorem polyBound : PolyRaw fun i : PartitionIntoCliquesInstance =>
    2 * i.2.1.length + 3 :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.comp PolyRaw.snd_fst PolyRaw.length))
    (PolyRaw.const 3)

private theorem polyCap : PolyRaw cap := by
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.fst polyBound) PolyRaw.natLt)
    PolyRaw.fst polyBound).congr fun i => ?_
  simp only [cap, decide_eq_true_eq, min_def]
  split_ifs <;> omega

private theorem polyDist : PolyRaw fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ =>
    dist q.1.1.2.1 q.1.2 q.2 := by
  have ha : PolyRaw fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ => q.1.2 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hb : PolyRaw fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ => q.2 := PolyRaw.snd
  have hE : PolyRaw fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ => q.1.1.2.1 :=
    PolyRaw.comp (f := fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ => q.1.1)
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd_fst
  have he1 : PolyRaw fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he2 : PolyRaw fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have ra : PolyRaw fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2 :=
    PolyRaw.comp (f := fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.1)
      PolyRaw.fst ha
  have rb : PolyRaw fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.1.2 :=
    PolyRaw.comp (f := fun r : ((PartitionIntoCliquesInstance × ℕ) × ℕ) × (ℕ × ℕ) => r.1)
      PolyRaw.fst hb
  have hadj := polyAny (h := fun q : (PartitionIntoCliquesInstance × ℕ) × ℕ => q.1.1.2.1)
    (p := fun q e => decide (e.1 = q.1.2) && decide (e.2 = q.2) ||
      decide (e.1 = q.2) && decide (e.2 = q.1.2)) hE
    (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he1 ra) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he2 rb) PolyRaw.natEq))
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he1 rb) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he2 ra) PolyRaw.natEq)))
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair ha hb) PolyRaw.natEq) (PolyRaw.const 0)
    (PolyRaw.ite hadj (PolyRaw.const 2) (PolyRaw.const 4))).congr fun q => ?_
  by_cases h : q.1.2 = q.2
  · simp [dist, h]
  · rw [dist_of_ne h]
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine if_congr ?_ rfl rfl
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, v⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩

private theorem polyRows : PolyRaw fun i : PartitionIntoCliquesInstance => rows (cap i) i.2.1 := by
  have hlen : ∀ i : PartitionIntoCliquesInstance, i.2.1.length ≤ (bitEncode i).length := by
    rintro ⟨n, E, K⟩
    have := PolyRaw.length_le_encode_list E
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  have hbound : ∀ i : PartitionIntoCliquesInstance, cap i + 1 ≤
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode i).length := fun i => by
    have h1 := hlen i
    have h2 : cap i ≤ 2 * i.2.1.length + 3 := min_le_right _ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hr := PolyRaw.range (PolyRaw.natAdd polyCap (PolyRaw.const 1)) _ hbound
  have hbound' : ∀ p : PartitionIntoCliquesInstance × ℕ, cap p.1 + 1 ≤
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval (bitEncode p).length := fun p => by
    have h1 := hlen p.1
    have h2 : cap p.1 ≤ 2 * p.1.2.1.length + 3 := min_le_right _ _
    have h3 : (bitEncode p.1).length ≤ (bitEncode p).length := by
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hr' := PolyRaw.range (PolyRaw.comp PolyRaw.fst (PolyRaw.natAdd polyCap (PolyRaw.const 1)))
    _ hbound'
  have hinner := PolyRaw.listMap (h := fun p : PartitionIntoCliquesInstance × ℕ =>
    List.range (cap p.1 + 1)) (f := fun p b => dist p.1.2.1 p.2 b) hr' polyDist
  exact (PolyRaw.listMap (h := fun i : PartitionIntoCliquesInstance => List.range (cap i + 1))
    (f := fun i a => (List.range (cap i + 1)).map fun b => dist i.2.1 a b) hr hinner).congr
      fun i => rfl

private theorem polyToTree : PolyRaw toTree := by
  have hlt := PolyRaw.comp (PolyRaw.pair polyBound PolyRaw.fst) PolyRaw.natLt
  have hsize : PolyRaw fun i : PartitionIntoCliquesInstance =>
      decide (i.1 ≤ 2 * i.2.1.length + 3) :=
    (PolyRaw.boolOp (fun x _ => !x) hlt hlt).congr fun i => by
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  exact (PolyRaw.ite (PolyRaw.boolOp (· && ·) polyWfB hsize)
    (PolyRaw.pair polyRows (PolyRaw.natAdd polyCap (PolyRaw.const 5)))
      (PolyRaw.const junk)).congr fun i => rfl

-- PARTITION INTO CLIQUES with the bound `3` reduces to MINIMUM ULTRAMETRIC TREE.
private theorem fixedK_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed (PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec 3)
      minimumUltrametricTreeDec := by
  have hcan : PolyCanonical PartitionIntoCliquesInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        polyCanonical_nat)
  have hdec : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
  refine ⟨fun x => bitEncode ((bitDecode (α := PartitionIntoCliquesInstance) x).elim junk toTree),
    (PolyRaw.decodeElim hcan hdec polyToTree junk).comp polyEncode, fun x => ?_⟩
  rcases hx : bitDecode (α := PartitionIntoCliquesInstance) x with _ | i
  · simp [PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec, minimumUltrametricTreeDec, hx,
      junk, WellFormed]
  · rw [PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec, minimumUltrametricTreeDec]
    simp only [hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (feasible_iff i)

end Poly

/-! ### The reduction from SAT -/

/-- **SAT reduces to MINIMUM ULTRAMETRIC TREE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Wu, Chao and Tang (1999). -/
public theorem satDec_polyManyOneRed_minimumUltrametricTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumUltrametricTreeDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (PartitionIntoCliquesFixedK.satDec_polyManyOneRed_partitionIntoCliquesFixedK 3 le_rfl)
    fixedK_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree
