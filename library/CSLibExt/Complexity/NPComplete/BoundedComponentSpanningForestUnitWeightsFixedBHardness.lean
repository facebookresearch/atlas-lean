/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights and a fixed `B ≥ 3`

This module proves `satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB`: for
every fixed `B ≥ 3`, SAT has a polynomial-time many-one reduction to BOUNDED COMPONENT SPANNING
FOREST with unit weights and the bound `B`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

open BoundedComponentSpanningForest (BoundedComponentSpanningForestFeasible)
open ThreeDimensionalMatching (ThreeDimensionalMatchingFeasible)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (threeDMFeasible_of_finset
  dummyRank freeTriples passTriples absorbTriples portTriples colorTriples colorTriples_bounds
  colorable_iff_threeDM)

/-! ### The graph of a list of triples -/

-- The reduction composes three maps: SAT to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`), loop-free
-- 3-COLOR to 3-DIMENSIONAL MATCHING (`colorTriples`), and the map `target` of this module from
-- lists of triples to graphs, which is derived here. The instance made from `p` triples over
-- `0, …, q - 1` has `(2 * q + p) * B` vertices and allows `2 * q + p` parts, so that each part of a
-- solution has exactly `B` vertices.

private abbrev Triple := ℕ × ℕ × ℕ

-- A vertex, given by its row, below `2 * q + p`, and its column, below `B`.
private abbrev Cell := ℕ × ℕ

-- The edges. Rows `i` and `q + i`, for `i < q`, stand for the value `i` of the first and of the
-- second coordinate: each is a star on the columns `0, …, B - 2`. The last cells of these two rows
-- are joined, and this pair stands for the value `i` of the third coordinate. Row `2 * q + j`
-- stands for the triple `t j`: it is a star on all columns, whose cells `1`, `2` and `0` are joined
-- to the two stars and to the pair of the coordinates of `t j`. The center of a star is in
-- column `0`.
private def Edge (B q p : ℕ) (t : ℕ → Triple) (a b : Cell) : Prop :=
  (a = (b.1, 0) ∧ b.1 < 2 * q + p ∧ 0 < b.2 ∧ b.2 < B ∧ (b.1 < 2 * q → b.2 + 1 < B)) ∨
  (a.1 < q ∧ b.1 = q + a.1 ∧ a.2 + 1 = B ∧ b.2 + 1 = B) ∨
  ∃ j < p, b.1 = 2 * q + j ∧ ((b.2 = 1 ∧ a = ((t j).1, 0)) ∨ (b.2 = 2 ∧ a = (q + (t j).2.1, 0)) ∨
    (b.2 = 0 ∧ a.1 = (t j).2.2 ∧ a.2 + 1 = B))

private def cells (B q p : ℕ) : Finset Cell := Finset.range (2 * q + p) ×ˢ Finset.range B

private theorem mem_cells {B q p : ℕ} {v : Cell} :
    v ∈ cells B q p ↔ v.1 < 2 * q + p ∧ v.2 < B := by
  simp [cells]

private theorem cell_mem {B q p R r : ℕ} (hR : R < 2 * q + p) (hr : r < B) :
    (R, r) ∈ cells B q p := mem_cells.mpr ⟨hR, hr⟩

/-! ### From a partition into parts of `B` cells to a perfect matching -/

section Split

variable {B q p : ℕ} {t : ℕ → Triple} (hB : 3 ≤ B)
  (ht : ∀ j < p, (t j).1 < q ∧ (t j).2.1 < q ∧ (t j).2.2 < q) {P : Cell → ℕ}
  (hcard : ∀ v ∈ cells B q p, ((cells B q p).filter fun w => P w = P v).card = B)
  (hconn : ∀ (S : Set Cell), ∀ v ∈ cells B q p, v ∈ S →
    (∃ w ∈ cells B q p, P w = P v ∧ w ∉ S) →
    ∃ a ∈ cells B q p, ∃ b ∈ cells B q p, a ∈ S ∧ b ∉ S ∧ P a = P v ∧ P b = P v ∧
      (Edge B q p t a b ∨ Edge B q p t b a))

include hcard in
-- Here `P` numbers the parts, each of `B` cells. A set of `B` cells of one part is the whole part.
private theorem whole {v : Cell} (hv : v ∈ cells B q p) (T : Finset Cell) (hT : T ⊆ cells B q p)
    (hP : ∀ w ∈ T, P w = P v) (hc : B ≤ T.card) {w : Cell} (hw : w ∈ cells B q p)
    (h : P w = P v) : w ∈ T := by
  have hs : T ⊆ (cells B q p).filter fun w => P w = P v := fun x hx =>
    Finset.mem_filter.mpr ⟨hT hx, hP x hx⟩
  rw [Finset.eq_of_subset_of_card_le hs (by rw [hcard v hv]; exact hc)]
  exact Finset.mem_filter.mpr ⟨hw, h⟩

include hcard hconn in
-- A set of fewer than `B` cells has an edge to the rest of the part of any of its cells.
private theorem leave {v : Cell} (hv : v ∈ cells B q p) (T : Finset Cell) (hvT : v ∈ T)
    (hc : T.card < B) :
    ∃ a ∈ T, ∃ b ∉ T, b ∈ cells B q p ∧ P b = P v ∧ (Edge B q p t a b ∨ Edge B q p t b a) := by
  have hex : ∃ w ∈ cells B q p, P w = P v ∧ w ∉ (T : Set Cell) := by
    by_contra! hno
    have hs : ((cells B q p).filter fun w => P w = P v) ⊆ T := fun x hx =>
      hno x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    have := Finset.card_le_card hs
    rw [hcard v hv] at this
    omega
  obtain ⟨a, -, b, hb, haT, hbT, -, hPb, h⟩ := hconn T v hv hvT hex
  exact ⟨a, haT, b, hbT, hb, hPb, h⟩

include hB ht hcard hconn in
-- The part of a leaf of a star contains the center.
private theorem leaf {R r : ℕ} (hR : R < 2 * q + p) (hr : 0 < r) (hrB : r < B)
    (h₁ : R < 2 * q → r + 1 < B) (h₂ : 2 * q ≤ R → 3 ≤ r) : P (R, r) = P (R, 0) := by
  obtain ⟨a, ha, b, -, -, hPb, h⟩ := leave hcard hconn (cell_mem hR hrB) {(R, r)} (by simp)
    (by simp; omega)
  obtain rfl := Finset.mem_singleton.mp ha
  rw [← hPb]
  congr 1
  rcases h with (h | h | ⟨j, hj, h⟩) | h | h | ⟨j, hj, h⟩ <;>
    simp only [Prod.ext_iff] at h ⊢ <;> first | omega | (have := ht j hj; omega)

include hB ht hcard hconn in
-- The two cells of a pair in the last column are in one part.
private theorem pair {i : ℕ} (hi : i < q) : P (q + i, B - 1) = P (i, B - 1) := by
  obtain ⟨a, ha, b, -, -, hPb, h⟩ := leave hcard hconn (v := (q + i, B - 1))
    (cell_mem (by omega) (by omega)) {(q + i, B - 1)} (by simp) (by simp; omega)
  obtain rfl := Finset.mem_singleton.mp ha
  rw [← hPb]
  congr 1
  rcases h with (h | h | ⟨j, hj, h⟩) | h | h | ⟨j, hj, h⟩ <;>
    simp only [Prod.ext_iff] at h ⊢ <;> first | omega | (have := ht j hj; omega)

-- Cell `s` of row `2 * q + j` is joined to the center of row `R`.
private def Joined (q : ℕ) (t : ℕ → Triple) (R j s : ℕ) : Prop :=
  (s = 1 ∧ (t j).1 = R) ∨ (s = 2 ∧ q + (t j).2.1 = R)

include hB ht hcard hconn in
-- The part of the star in a row `R < 2 * q` is this star and one cell joined to its center.
private theorem element {R : ℕ} (hR : R < 2 * q) :
    ∃ j < p, ∃ s, Joined q t R j s ∧ P (2 * q + j, s) = P (R, 0) ∧
      ∀ w ∈ cells B q p, P w = P (R, 0) → (w.1 = R ∧ w.2 + 1 < B) ∨ w = (2 * q + j, s) := by
  have hv : (R, 0) ∈ cells B q p := cell_mem (by omega) (by omega)
  let T : Finset Cell := (Finset.range (B - 1)).image fun r => (R, r)
  have hTm (w : Cell) : w ∈ T ↔ w.1 = R ∧ w.2 + 1 < B := by
    simp only [T, Finset.mem_image, Finset.mem_range, Prod.ext_iff]
    exact ⟨fun ⟨r, hr, h⟩ => by omega, fun h => ⟨w.2, by omega, h.1.symm, rfl⟩⟩
  have hTc : T.card = B - 1 := by
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective R), Finset.card_range]
  have hTP : ∀ w ∈ T, P w = P (R, 0) := by
    rintro ⟨x, r⟩ hw
    obtain ⟨rfl, h₂⟩ := (hTm _).mp hw
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rfl
    · exact leaf hB ht hcard hconn (by omega) hr (by omega) (fun _ => h₂) (by omega)
  obtain ⟨a, ha, b, hb, hbb, hPb, h⟩ := leave hcard hconn hv T
    ((hTm _).mpr ⟨rfl, by dsimp only; omega⟩) (by omega)
  obtain ⟨h₁, h₂⟩ := (hTm _).mp ha
  have hbB := mem_cells.mp hbb
  have hb' : ¬(b.1 = R ∧ b.2 + 1 < B) := fun h => hb ((hTm _).mpr h)
  have key : ∃ j < p, ∃ s, Joined q t R j s ∧ b = (2 * q + j, s) := by
    simp only [Joined]
    rcases h with (h | h | ⟨j, hj, h⟩) | h | h | ⟨j, hj, h⟩ <;> simp only [Prod.ext_iff] at h ⊢
    · omega
    · omega
    · exact ⟨j, hj, b.2, by omega, h.1, rfl⟩
    all_goals omega
  obtain ⟨j, hj, s, hs, rfl⟩ := key
  refine ⟨j, hj, s, hs, hPb, fun w hw hPw => ?_⟩
  have := whole hcard hv (insert (2 * q + j, s) T)
    (Finset.insert_subset hbb fun w hw => by
      have := (hTm _).mp hw; exact mem_cells.mpr (by omega))
    (fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hPb) (hTP w))
    (by rw [Finset.card_insert_of_notMem hb]; omega) hw hPw
  exact (Finset.mem_insert.mp this).symm.imp_left (hTm _).mp

include hB ht hcard hconn in
-- The part of a pair in the last column is this pair and a star of a triple without its cells
-- `1` and `2`.
private theorem pairPart {i : ℕ} (hi : i < q) :
    ∃ j < p, (t j).2.2 = i ∧ P (2 * q + j, 0) = P (i, B - 1) ∧
      ∀ w ∈ cells B q p, P w = P (i, B - 1) →
        w.1 < 2 * q ∨ (w.1 = 2 * q + j ∧ w.2 ≠ 1 ∧ w.2 ≠ 2) := by
  have hv : (i, B - 1) ∈ cells B q p := cell_mem (by omega) (by omega)
  have hv' : (q + i, B - 1) ∈ cells B q p := cell_mem (by omega) (by omega)
  have hne : (i, B - 1) ≠ (q + i, B - 1) := fun h => by
    have := (Prod.mk.inj h).1; omega
  obtain ⟨a, ha, b, hb, hbb, hPb, h⟩ := leave hcard hconn hv {(i, B - 1), (q + i, B - 1)}
    (by simp) (by rw [Finset.card_pair hne]; omega)
  have key : ∃ j < p, (t j).2.2 = i ∧ b = (2 * q + j, 0) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff] at ha hb
    rcases h with (h | h | ⟨j, hj, h⟩) | h | h | ⟨j, hj, h⟩ <;> simp only [Prod.ext_iff] at h ⊢
    · omega
    · omega
    · have := ht j hj; exact ⟨j, hj, by omega, h.1, by omega⟩
    all_goals omega
  obtain ⟨j, hj, hji, rfl⟩ := key
  refine ⟨j, hj, hji, hPb, fun w hw hPw => ?_⟩
  let T : Finset Cell := (Finset.range (B - 3)).image fun r => (2 * q + j, r + 3)
  have hTm (w : Cell) : w ∈ T ↔ w.1 = 2 * q + j ∧ 3 ≤ w.2 ∧ w.2 < B := by
    simp only [T, Finset.mem_image, Finset.mem_range, Prod.ext_iff]
    exact ⟨fun ⟨r, hr, h⟩ => by omega, fun h => ⟨w.2 - 3, by omega, by omega, by omega⟩⟩
  have hTc : T.card = B - 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by have := (Prod.mk.inj h).2; omega),
      Finset.card_range]
  have h₀ : (2 * q + j, 0) ∉ T := fun h => by have := (hTm _).mp h; omega
  have h₁ : (q + i, B - 1) ∉ insert (2 * q + j, 0) T := by
    simp only [Finset.mem_insert, hTm, Prod.mk.injEq]; omega
  have h₂ : (i, B - 1) ∉ insert (q + i, B - 1) (insert (2 * q + j, 0) T) := by
    simp only [Finset.mem_insert, hTm, Prod.mk.injEq]; omega
  have := whole hcard hv (insert (i, B - 1) (insert (q + i, B - 1) (insert (2 * q + j, 0) T)))
    (Finset.insert_subset hv (Finset.insert_subset hv' (Finset.insert_subset hbb fun w hw => by
      have := (hTm _).mp hw; exact mem_cells.mpr (by omega))))
    (fun w hw => by
      simp only [Finset.mem_insert, hTm] at hw
      rcases hw with rfl | rfl | rfl | ⟨h₃, h₄, h₅⟩
      · rfl
      · exact pair hB ht hcard hconn hi
      · exact hPb
      · rw [show w = (2 * q + j, w.2) from Prod.ext h₃ rfl, ← hPb]
        exact leaf hB ht hcard hconn (by omega) (by omega) h₅ (by omega) (fun _ => h₄))
    (by rw [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁,
      Finset.card_insert_of_notMem h₀]; omega) hw hPw
  simp only [Finset.mem_insert, hTm, Prod.ext_iff] at this
  omega

include hB ht hcard hconn in
-- A triple's cells `1` and `2` are in the parts of the centers they are joined to exactly when its
-- cell `0` is in the part of the pair that it is joined to.
private theorem port {j : ℕ} (hj : j < p) {R s : ℕ} (hs : Joined q t R j s) :
    P (2 * q + j, s) = P (R, 0) ↔ P (2 * q + j, 0) = P ((t j).2.2, B - 1) := by
  have htj := ht j hj
  have hmem (r : ℕ) (hr : r < B) : (2 * q + j, r) ∈ cells B q p := cell_mem (by omega) hr
  have far {R' : ℕ} (hR' : R' < 2 * q) : P (2 * q + j, 0) ≠ P (R', 0) := fun h => by
    obtain ⟨j', _, s', hs', -, hw⟩ := element hB ht hcard hconn hR'
    have := hw _ (hmem 0 (by omega)) h
    simp only [Prod.mk.injEq, Joined] at this hs'
    omega
  unfold Joined at hs
  constructor
  · intro hP
    by_contra hns
    -- All cells of the row but `s` have an edge to the rest of the part of cell `0`.
    let T : Finset Cell := ((Finset.range B).erase s).image fun r => (2 * q + j, r)
    have hTm (w : Cell) : w ∈ T ↔ w.1 = 2 * q + j ∧ w.2 < B ∧ w.2 ≠ s := by
      simp only [T, Finset.mem_image, Finset.mem_erase, Finset.mem_range, Prod.ext_iff]
      exact ⟨fun ⟨r, hr, h⟩ => by omega, fun h => ⟨w.2, by omega, h.1.symm, rfl⟩⟩
    have hTc : T.card = B - 1 := by
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective _),
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    obtain ⟨a, ha, b, hb, hbb, hPb, h⟩ := leave hcard hconn (hmem 0 (by omega)) T
      ((hTm _).mpr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    have h₁ := (hTm _).mp ha
    have hbs : b ≠ (2 * q + j, s) := fun h => far (R' := R) (by omega) (by rw [← hP, ← h, hPb])
    have hb' : b.1 ≠ 2 * q + j := fun h => hb ((hTm _).mpr ⟨h, (mem_cells.mp hbb).2, fun h' =>
      hbs (Prod.ext h h')⟩)
    rcases h with (h | h | ⟨j', hj', h⟩) | h | h | ⟨j', hj', h⟩
    · simp only [Prod.ext_iff] at h; omega
    · omega
    · have := ht j' hj'; simp only [Prod.ext_iff] at h; omega
    · simp only [Prod.ext_iff] at h; omega
    · omega
    · obtain rfl : j' = j := by omega
      rcases h.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact far (R' := (t j').1) (by omega) (by rw [← hPb, h])
      · exact far (R' := q + (t j').2.1) (by omega) (by rw [← hPb, h])
      · exact hns (by rw [← hPb]; congr 1; exact Prod.ext h.1 (by dsimp only; omega))
  · intro hP
    obtain ⟨j', _, -, -, hw⟩ := pairPart hB ht hcard hconn htj.2.2
    have hne : P (2 * q + j, 0) ≠ P (2 * q + j, s) := fun h => by
      have := hw _ (hmem s (by omega)) (h.symm.trans hP)
      dsimp only at this
      omega
    obtain ⟨a, ha, b, -, -, hPb, h⟩ := leave hcard hconn (hmem s (by omega)) {(2 * q + j, s)}
      (by simp) (by simp; omega)
    obtain rfl := Finset.mem_singleton.mp ha
    rw [← hPb]
    congr 1
    rcases h with (h | h | ⟨j', hj', h⟩) | h | h | ⟨j', hj', h⟩
    · simp only [Prod.ext_iff] at h; omega
    · dsimp only at h; omega
    · have := ht j' hj'; simp only [Prod.ext_iff] at h; omega
    · exact absurd (h.1 ▸ hPb) hne
    · dsimp only at h; omega
    · dsimp only at h
      obtain rfl : j' = j := by omega
      simp only [Prod.ext_iff] at h ⊢
      omega

include hB ht hcard hconn in
-- The triples whose cell `0` is in the part of a pair are a perfect matching.
private theorem exists_matching :
    ∃ M : Finset (Fin p), M.card = q ∧ (∀ i : Fin q, ∃ r ∈ M, (t r).1 = i) ∧
      (∀ i : Fin q, ∃ r ∈ M, (t r).2.1 = i) ∧ ∀ i : Fin q, ∃ r ∈ M, (t r).2.2 = i := by
  classical
  let M : Finset (Fin p) := {r | P (2 * q + r, 0) = P ((t r).2.2, B - 1)}
  have hM (r : Fin p) : r ∈ M ↔ P (2 * q + r, 0) = P ((t r).2.2, B - 1) := by simp [M]
  have hz (i : Fin q) : ∃ r ∈ M, (t r).2.2 = i := by
    obtain ⟨j, hj, h, hP, -⟩ := pairPart hB ht hcard hconn i.isLt
    exact ⟨⟨j, hj⟩, (hM _).mpr (by rw [h]; exact hP), h⟩
  refine ⟨M, ?_, fun i => ?_, fun i => ?_, hz⟩
  · have himg : M.image (fun r : Fin p => (t r).2.2) = Finset.range q := by
      ext i
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨r, _, h⟩ => h ▸ (ht r r.isLt).2.2, fun hi => hz ⟨i, hi⟩⟩
    rw [← Finset.card_range q, ← himg, Finset.card_image_of_injOn]
    intro r hr r' hr' h
    dsimp only at h
    obtain ⟨j, hj, -, -, hw⟩ := pairPart hB ht hcard hconn (ht r r.isLt).2.2
    have key (r₁ : Fin p) (h₁ : P (2 * q + r₁, 0) = P ((t r).2.2, B - 1)) : r₁.1 = j := by
      have := hw _ (cell_mem (by omega) (by omega)) h₁
      dsimp only at this
      omega
    exact Fin.ext ((key r ((hM r).mp hr)).trans (key r' (h ▸ (hM r').mp hr')).symm)
  · obtain ⟨j, hj, s, hs, hP, -⟩ := element hB ht hcard hconn (R := i) (by omega)
    refine ⟨⟨j, hj⟩, (hM _).mpr ((port hB ht hcard hconn hj hs).mp hP), ?_⟩
    unfold Joined at hs
    dsimp only
    omega
  · obtain ⟨j, hj, s, hs, hP, -⟩ := element hB ht hcard hconn (R := q + i) (by omega)
    refine ⟨⟨j, hj⟩, (hM _).mpr ((port hB ht hcard hconn hj hs).mp hP), ?_⟩
    have := ht j hj
    unfold Joined at hs
    dsimp only
    omega

end Split

/-! ### From a perfect matching to a partition -/

section Join

variable (B q : ℕ) (t : ℕ → Triple) (sel : ℕ → Prop) (g : ℕ → ℕ)

open Classical in
-- The part of a cell, given the selected triples and a selected triple `g i` with third coordinate
-- `i`. Each part contains the center of the row with its number.
private noncomputable def part (v : Cell) : ℕ :=
  if v.1 < 2 * q then
    if v.2 + 1 = B then 2 * q + g (if v.1 < q then v.1 else v.1 - q) else v.1
  else if sel (v.1 - 2 * q) ∧ v.2 = 1 then (t (v.1 - 2 * q)).1
  else if sel (v.1 - 2 * q) ∧ v.2 = 2 then q + (t (v.1 - 2 * q)).2.1
  else v.1

open Classical in
-- A number below `B` that separates the cells of a part.
private noncomputable def slot (v : Cell) : ℕ :=
  if v.1 < 2 * q then if v.2 + 1 = B then if v.1 < q then 1 else 2 else v.2
  else if sel (v.1 - 2 * q) ∧ (v.2 = 1 ∨ v.2 = 2) then B - 1 else v.2

variable {B q p : ℕ} {t : ℕ → Triple} {sel : ℕ → Prop} {g : ℕ → ℕ} (hB : 3 ≤ B)
  (ht : ∀ j < p, (t j).1 < q ∧ (t j).2.1 < q ∧ (t j).2.2 < q) (hsel : ∀ j, sel j → j < p)
  (hx : ∀ j j', sel j → sel j' → (t j).1 = (t j').1 → j = j')
  (hy : ∀ j j', sel j → sel j' → (t j).2.1 = (t j').2.1 → j = j')
  (hg : ∀ i < q, sel (g i) ∧ (t (g i)).2.2 = i)

include hB in
-- A cell stays in its row, is in a pair, or is taken out of the star of a selected triple.
private theorem cases_part {v : Cell} (hv : v ∈ cells B q p) :
    (part B q t sel g v = v.1 ∧ slot B q sel v = v.2 ∧ (v.1 < 2 * q → v.2 + 1 < B) ∧
      (2 * q ≤ v.1 → v.2 = 1 ∨ v.2 = 2 → ¬sel (v.1 - 2 * q))) ∨
    (∃ i < q, part B q t sel g v = 2 * q + g i ∧
      ((v = (i, B - 1) ∧ slot B q sel v = 1) ∨ (v = (q + i, B - 1) ∧ slot B q sel v = 2))) ∨
    ∃ j s, v = (2 * q + j, s) ∧ sel j ∧ slot B q sel v = B - 1 ∧
      Joined q t (part B q t sel g v) j s := by
  obtain ⟨R, r⟩ := v
  obtain ⟨h₁, h₂⟩ := mem_cells.mp hv
  dsimp only at h₁ h₂ ⊢
  by_cases hR : R < 2 * q
  · by_cases hr : r + 1 = B
    · obtain rfl : r = B - 1 := by omega
      by_cases hq : R < q
      · exact Or.inr (Or.inl ⟨R, hq, by simp [part, hR, hr, hq], by simp [slot, hR, hr, hq]⟩)
      · refine Or.inr (Or.inl ⟨R - q, by omega, by simp [part, hR, hr, hq], Or.inr ⟨?_, ?_⟩⟩)
        · rw [Nat.add_sub_cancel' (by omega)]
        · simp [slot, hR, hr, hq]
    · exact Or.inl ⟨by simp [part, hR, hr], by simp [slot, hR, hr], by omega, by omega⟩
  · by_cases hs : sel (R - 2 * q) ∧ (r = 1 ∨ r = 2)
    · refine Or.inr (Or.inr ⟨R - 2 * q, r, Prod.ext (by dsimp only; omega) rfl, hs.1,
        by simp [slot, hR, hs], ?_⟩)
      rcases hs.2 with rfl | rfl
      · exact Or.inl ⟨rfl, by simp [part, hR, hs.1]⟩
      · exact Or.inr ⟨rfl, by simp [part, hR, hs.1]⟩
    · have h₃ : ¬(sel (R - 2 * q) ∧ r = 1) := fun h => hs ⟨h.1, Or.inl h.2⟩
      have h₄ : ¬(sel (R - 2 * q) ∧ r = 2) := fun h => hs ⟨h.1, Or.inr h.2⟩
      exact Or.inl ⟨by simp [part, hR, h₃, h₄], by simp [slot, hR, hs], by omega,
        fun _ h h' => hs ⟨h', h⟩⟩

include hB ht hsel hg in
private theorem part_lt {v : Cell} (hv : v ∈ cells B q p) : part B q t sel g v < 2 * q + p := by
  rcases cases_part (t := t) (sel := sel) (g := g) hB hv with
    h | ⟨i, hi, h, -⟩ | ⟨j, s, -, hj, -, h⟩
  · have := mem_cells.mp hv; omega
  · have := hsel _ (hg i hi).1; omega
  · have := ht j (hsel j hj); unfold Joined at h; omega

include hB in
private theorem slot_lt {v : Cell} (hv : v ∈ cells B q p) : slot B q sel v < B := by
  have := mem_cells.mp hv
  unfold slot
  split_ifs <;> omega

include hB in
private theorem part_center (J : ℕ) : part B q t sel g (J, 0) = J := by
  have h : ¬0 + 1 = B := by omega
  simp [part, h]

include hB ht hsel hx hy hg in
private theorem slot_inj {v w : Cell} (hv : v ∈ cells B q p) (hw : w ∈ cells B q p)
    (h : part B q t sel g v = part B q t sel g w) (hs : slot B q sel v = slot B q sel w) :
    v = w := by
  have hr (j : ℕ) (hj : sel j) := ht j (hsel j hj)
  have hi (i i' : ℕ) (hi : i < q) (hi' : i' < q) (he : g i = g i') : i = i' := by
    rw [← (hg i hi).2, ← (hg i' hi').2, he]
  have hc {v : Cell} {i : ℕ} (hi : i < q) (h : v.1 = 2 * q + g i)
      (hv : 2 * q ≤ v.1 → v.2 = 1 ∨ v.2 = 2 → ¬sel (v.1 - 2 * q)) : v.2 ≠ 1 ∧ v.2 ≠ 2 := by
    rw [h, Nat.add_sub_cancel_left] at hv
    have := hv (by omega)
    have := (hg i hi).1
    tauto
  have kv := cases_part (t := t) (sel := sel) (g := g) hB hv
  have kw := cases_part (t := t) (sel := sel) (g := g) hB hw
  unfold Joined at kv kw
  rcases kv with ⟨a₁, a₂, a₃, a₄⟩ | ⟨i, a₁, a₂, a₃⟩ | ⟨j, r, a₁, a₂, a₃, a₄⟩ <;>
  rcases kw with ⟨b₁, b₂, b₃, b₄⟩ | ⟨i', b₁, b₂, b₃⟩ | ⟨j', r', b₁, b₂, b₃, b₄⟩
  · exact Prod.ext (by omega) (by omega)
  · have := hc b₁ (by omega) a₄; omega
  · have := hr _ b₂; omega
  · have := hc a₁ (by omega) b₄; omega
  · obtain rfl := hi i i' a₁ b₁ (by omega)
    rcases a₃ with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b₃ with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first | exact a.trans b.symm | omega
  · have := hr _ b₂; omega
  · have := hr _ a₂; omega
  · have := hr _ a₂; omega
  · have := hr _ a₂
    have := hr _ b₂
    have := hx j j' a₂ b₂
    have := hy j j' a₂ b₂
    rw [a₁, b₁]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

include hB hsel hg in
-- Every cell of a part is its center, a neighbor of the center, or a neighbor of a neighbor of the
-- center in the same part.
private theorem near_center {v : Cell} (hv : v ∈ cells B q p) {J : ℕ}
    (h : part B q t sel g v = J) :
    v = (J, 0) ∨ Edge B q p t (J, 0) v ∨ Edge B q p t v (J, 0) ∨
      ∃ w ∈ cells B q p, part B q t sel g w = J ∧ Edge B q p t w v ∧ Edge B q p t w (J, 0) := by
  have hv' := mem_cells.mp hv
  rcases cases_part (t := t) (sel := sel) (g := g) hB hv with
    ⟨a₁, -, a₂, a₃⟩ | ⟨i, a₁, a₂, a₃⟩ | ⟨j, s, rfl, a₁, -, a₂⟩
  · obtain rfl := a₁.symm.trans h
    rcases Nat.eq_zero_or_pos v.2 with h₀ | h₀
    · exact Or.inl (Prod.ext rfl h₀)
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, hv'.1, h₀, hv'.2, a₂⟩))
  · obtain rfl := a₂.symm.trans h
    have hedge : Edge B q p t (i, B - 1) (2 * q + g i, 0) :=
      Or.inr (Or.inr ⟨g i, hsel _ (hg i a₁).1, rfl, Or.inr (Or.inr ⟨rfl, (hg i a₁).2.symm, by
        dsimp only; omega⟩)⟩)
    rcases a₃ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inr (Or.inr (Or.inl hedge))
    · have h₁ : i < 2 * q := by omega
      have h₂ : B - 1 + 1 = B := by omega
      exact Or.inr (Or.inr (Or.inr ⟨(i, B - 1), cell_mem (by omega) (by omega),
        by simp [part, a₁, h₁, h₂], Or.inr (Or.inl ⟨a₁, rfl, h₂, h₂⟩), hedge⟩))
  · rw [h] at a₂
    refine Or.inr (Or.inl (Or.inr (Or.inr ⟨j, hsel j a₁, rfl, ?_⟩)))
    rcases a₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, by rw [h₂]⟩
    · exact Or.inr (Or.inl ⟨h₁, by rw [h₂]⟩)

end Join

/-! ### The instance -/

-- The number of a cell in the instance, and the cell with a given number.
private def num (B : ℕ) (v : Cell) : ℕ := v.2 + B * v.1

private def cellOf (B u : ℕ) : Cell := (u / B, u % B)

private theorem num_cellOf (B u : ℕ) : num B (cellOf B u) = u := Nat.mod_add_div u B

private theorem cellOf_num {B : ℕ} {v : Cell} (h : v.2 < B) : cellOf B (num B v) = v := by
  refine Prod.ext ?_ ?_
  · change (v.2 + B * v.1) / B = v.1
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
  · change (v.2 + B * v.1) % B = v.2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private def tripleAt (ts : List Triple) (j : ℕ) : Triple := ts.getD j (0, 0, 0)

-- Whether a cell is a leaf of the star in its row.
private def isLeaf (B q : ℕ) (v : Cell) : Bool :=
  decide (0 < v.2) && (!decide (v.1 < 2 * q) || decide (v.2 + 1 < B))

-- The edges from the row of the triple `t` with number `j` to the rows of its coordinates.
private def joins (B q j : ℕ) (t : Triple) : List (Cell × Cell) :=
  [((t.1, 0), (2 * q + j, 1)), ((q + t.2.1, 0), (2 * q + j, 2)),
    ((t.2.2, B - 1), (2 * q + j, 0))]

-- The list of the edges: the stars, the pairs in the last column, and the edges between the rows of
-- the triples and the rows of their coordinates.
private def cellEdges (B q : ℕ) (ts : List Triple) : List (Cell × Cell) :=
  ((List.range (2 * q + ts.length) ×ˢ List.range B).filter (isLeaf B q)).map
      (fun v => ((v.1, 0), v)) ++
    ((List.range q).map (fun i => ((i, B - 1), (q + i, B - 1))) ++
      (List.range ts.length).flatMap fun j => joins B q j (tripleAt ts j))

-- The instance: the edges, a weight `1` for each vertex, and the bound `2 * q + p` on the number of
-- parts.
private def target (B q : ℕ) (ts : List Triple) : FixedBoundInstance :=
  ((2 * q + ts.length) * B, (cellEdges B q ts).map (fun e => (num B e.1, num B e.2)),
    List.replicate ((2 * q + ts.length) * B) 1, 2 * q + ts.length)

section Instance

variable {B q : ℕ} {ts : List Triple} (hB : 3 ≤ B)
  (ht : ∀ j < ts.length, (tripleAt ts j).1 < q ∧ (tripleAt ts j).2.1 < q ∧ (tripleAt ts j).2.2 < q)

include hB in
private theorem mem_cellEdges {a b : Cell} :
    (a, b) ∈ cellEdges B q ts ↔ Edge B q ts.length (tripleAt ts) a b := by
  obtain ⟨R, r⟩ := a
  obtain ⟨S, s⟩ := b
  simp only [cellEdges, isLeaf, joins, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_product, List.mem_range, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Edge, Prod.exists]
  refine or_congr ?_ (or_congr ?_ (exists_congr fun j => and_congr_right fun _ => ?_))
  · constructor
    · rintro ⟨R', r', h, h'⟩; omega
    · rintro h; exact ⟨S, s, by omega⟩
  · constructor
    · rintro ⟨i, h, h'⟩; omega
    · rintro h; exact ⟨R, by omega⟩
  · omega

include hB ht in
private theorem edge_cells {a b : Cell} (h : Edge B q ts.length (tripleAt ts) a b) :
    a ∈ cells B q ts.length ∧ b ∈ cells B q ts.length ∧ num B a < num B b := by
  have h' : a ∈ cells B q ts.length ∧ b ∈ cells B q ts.length ∧
      (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
    simp only [mem_cells]
    rcases h with h | h | ⟨j, hj, h⟩
    · simp only [Prod.ext_iff] at h; omega
    · omega
    · have := ht j hj; simp only [Prod.ext_iff] at h; omega
  refine ⟨h'.1, h'.2.1, ?_⟩
  have ha := (mem_cells.mp h'.1).2
  unfold num
  rcases h'.2.2 with h | ⟨h, h''⟩
  · have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · rw [h]; omega

private theorem num_lt {p : ℕ} {v : Cell} (hv : v ∈ cells B q p) : num B v < (2 * q + p) * B := by
  obtain ⟨h₁, h₂⟩ := mem_cells.mp hv
  have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h₁)
  rw [Nat.mul_succ, Nat.mul_comm B (2 * q + p)] at this
  unfold num
  omega

include hB in
private theorem cellOf_mem {p u : ℕ} (hu : u < (2 * q + p) * B) : cellOf B u ∈ cells B q p :=
  mem_cells.mpr ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ (by omega)⟩

include hB ht in
private theorem cellEdges_nodup : (cellEdges B q ts).Nodup := by
  refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map (fun v w h => (Prod.mk.inj h).2) (List.Nodup.filter _ ?_)
    exact List.Nodup.product List.nodup_range List.nodup_range
  · exact List.Nodup.map (fun i j h => (Prod.mk.inj (Prod.mk.inj h).1).1) List.nodup_range
  · refine List.nodup_flatMap.mpr ⟨fun j _ => by simp [joins], ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun j _ j' _ hne => ?_
    rintro ⟨a, b⟩ h h'
    simp only [joins, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at h h'
    omega
  · rintro ⟨a, b⟩ h _ h' rfl
    simp only [joins, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, Prod.ext_iff] at h h'
    obtain ⟨i, hi, h⟩ := h
    obtain ⟨j, hj, h'⟩ := h'
    omega
  · rintro ⟨a, b⟩ h _ h' rfl
    simp only [isLeaf, joins, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, List.mem_filter, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h h'
    obtain ⟨v, hv, h⟩ := h
    rcases h' with ⟨i, hi, h'⟩ | ⟨j, hj, h'⟩
    · omega
    · have := ht j hj; omega

include hB ht in
private theorem mem_edges {u w : ℕ} :
    (u, w) ∈ (target B q ts).2.1 ↔ Edge B q ts.length (tripleAt ts) (cellOf B u) (cellOf B w) := by
  simp only [target, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [mem_cellEdges hB] at h
    obtain ⟨ha, hb, -⟩ := edge_cells hB ht h
    rwa [cellOf_num (mem_cells.mp ha).2, cellOf_num (mem_cells.mp hb).2]
  · exact fun h => ⟨(_, _), (mem_cellEdges hB).mpr h, by rw [num_cellOf, num_cellOf]⟩

include hB ht in
private theorem target_wellFormed (hq : 0 < q) : WellFormed B (target B q ts) := by
  have hlt : ∀ e ∈ (target B q ts).2.1, e.1 < e.2 ∧ e.2 < (2 * q + ts.length) * B := by
    rintro ⟨u, w⟩ h
    obtain ⟨-, h₁, h₂⟩ := edge_cells hB ht ((mem_edges hB ht).mp h)
    rw [num_cellOf, num_cellOf] at h₂
    have := num_lt h₁
    rw [num_cellOf] at this
    exact ⟨h₂, this⟩
  refine ⟨⟨⟨?_, fun e he => ?_⟩, List.length_replicate, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · refine List.Nodup.map_on ?_ (cellEdges_nodup hB ht)
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h' he
    obtain ⟨h₁, h₂, -⟩ := edge_cells hB ht ((mem_cellEdges hB).mp h)
    obtain ⟨h₁', h₂', -⟩ := edge_cells hB ht ((mem_cellEdges hB).mp h')
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    dsimp only at e₁ e₂
    rw [← cellOf_num (mem_cells.mp h₁).2, ← cellOf_num (mem_cells.mp h₂).2, e₁, e₂,
      cellOf_num (mem_cells.mp h₁').2, cellOf_num (mem_cells.mp h₂').2]
  · obtain ⟨h₁, h₂⟩ := hlt e he
    exact ⟨h₁.trans h₂, h₂, h₁.ne, fun h => by have := (hlt _ h).1; dsimp only at this; omega⟩
  · change 0 < 2 * q + ts.length; omega
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · change 0 < B; omega
  · exact (List.mem_replicate.mp hx).2

include hB ht in
private theorem adj_iff {u w : Fin ((2 * q + ts.length) * B)} :
    (Cslib.Complexity.Karp.edgeGraph _ (target B q ts).2.1).Adj u w ↔
      Edge B q ts.length (tripleAt ts) (cellOf B u) (cellOf B w) ∨
        Edge B q ts.length (tripleAt ts) (cellOf B w) (cellOf B u) := by
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edges hB ht, mem_edges hB ht]
  refine and_iff_right_of_imp fun h he => ?_
  subst he
  rcases h with h | h <;> exact (edge_cells hB ht h).2.2.ne rfl

private theorem weight_eq {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    ∑ v with c v = j, (List.replicate n 1).getD v 0 =
      (Finset.univ.filter fun v => c v = j).card := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]

include hB ht in
-- A perfect matching, given by its triples `sel` and the triple `g i` of each third coordinate `i`,
-- gives a partition into `2 * q + p` connected parts of at most `B` vertices.
private theorem feasible_of_selection {sel : ℕ → Prop} {g : ℕ → ℕ}
    (hsel : ∀ j, sel j → j < ts.length)
    (hx : ∀ j j', sel j → sel j' → (tripleAt ts j).1 = (tripleAt ts j').1 → j = j')
    (hy : ∀ j j', sel j → sel j' → (tripleAt ts j).2.1 = (tripleAt ts j').2.1 → j = j')
    (hg : ∀ i < q, sel (g i) ∧ (tripleAt ts (g i)).2.2 = i) :
    BoundedComponentSpanningForestFeasible (withBound (target B q ts) B) := by
  classical
  let K := 2 * q + ts.length
  let c (u : Fin (K * B)) : Fin K := ⟨part B q (tripleAt ts) sel g (cellOf B u),
    part_lt hB ht hsel hg (cellOf_mem hB u.isLt)⟩
  let o (J : Fin K) : Fin (K * B) := ⟨num B (J, 0), num_lt (cell_mem J.isLt (by omega))⟩
  have ho (J : Fin K) : cellOf B (o J) = (J.1, 0) := cellOf_num (by dsimp only; omega)
  have hc (J : Fin K) : c (o J) = J := Fin.ext (by
    change part B q _ sel g (cellOf B (o J)) = J
    rw [ho, part_center hB])
  refine ⟨K, le_rfl, c, fun J => ⟨o J, hc J⟩, fun J => ⟨?_, ?_⟩⟩
  · change ((Cslib.Complexity.Karp.edgeGraph (K * B) (target B q ts).2.1).induce
      {v | c v = J}).Connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨o J, hc J⟩, fun ⟨u, hu⟩ => ?_⟩
    have hadj {x y : {v | c v = J}} (h : Edge B q ts.length (tripleAt ts) (cellOf B x.1)
        (cellOf B y.1) ∨ Edge B q ts.length (tripleAt ts) (cellOf B y.1) (cellOf B x.1)) :
        ((Cslib.Complexity.Karp.edgeGraph (K * B) (target B q ts).2.1).induce
          {v | c v = J}).Reachable x y :=
      SimpleGraph.Adj.reachable ((adj_iff hB ht).mpr h)
    rcases near_center hB hsel hg (cellOf_mem hB u.isLt) (congrArg Fin.val hu) with
      h | h | h | ⟨w, hw, hw', h₁, h₂⟩
    · have : u = o J := Fin.ext (by rw [← num_cellOf B u, h])
      subst this
      exact SimpleGraph.Reachable.refl _
    · exact hadj (Or.inl (by rw [ho]; exact h))
    · exact hadj (Or.inr (by rw [ho]; exact h))
    · have hwc := cellOf_num (mem_cells.mp hw).2
      let x : {v | c v = J} := ⟨⟨num B w, num_lt hw⟩, Fin.ext (by
        change part B q _ sel g (cellOf B (num B w)) = J
        rw [hwc, hw'])⟩
      exact (hadj (y := x) (Or.inr (by rw [ho, hwc]; exact h₂))).trans
        (hadj (Or.inl (by rw [hwc]; exact h₁)))
  · have hmaps (u : Fin (K * B)) : slot B q sel (cellOf B u) ∈ Finset.range B :=
      Finset.mem_range.mpr (slot_lt hB (cellOf_mem hB u.isLt))
    refine (weight_eq c J).trans_le ((Finset.card_le_card_of_injOn (t := Finset.range B)
      (fun u : Fin (K * B) => slot B q sel (cellOf B u)) (fun u _ => Finset.mem_coe.mpr (hmaps u))
        fun u hu w hw h => ?_).trans_eq (Finset.card_range B))
    have hu := congrArg Fin.val (Finset.mem_filter.mp hu).2
    have hw := congrArg Fin.val (Finset.mem_filter.mp hw).2
    have := slot_inj hB ht hsel hx hy hg (cellOf_mem hB u.isLt) (cellOf_mem hB w.isLt)
      (hu.trans hw.symm) h
    exact Fin.ext (by rw [← num_cellOf B u, this, num_cellOf])

include hB ht in
-- Conversely, a partition into at most `2 * q + p` parts of at most `B` vertices has only parts of
-- exactly `B` vertices, and gives a perfect matching.
private theorem matching_of_feasible
    (h : BoundedComponentSpanningForestFeasible (withBound (target B q ts) B)) :
    ∃ M : Finset (Fin ts.length), M.card = q ∧ (∀ i : Fin q, ∃ r ∈ M, (tripleAt ts r).1 = i) ∧
      (∀ i : Fin q, ∃ r ∈ M, (tripleAt ts r).2.1 = i) ∧
      ∀ i : Fin q, ∃ r ∈ M, (tripleAt ts r).2.2 = i := by
  classical
  obtain ⟨k, hk, c, -, hc⟩ := h
  let K := 2 * q + ts.length
  change k ≤ K at hk
  change Fin (K * B) → Fin k at c
  change ∀ j, ((Cslib.Complexity.Karp.edgeGraph (K * B) (target B q ts).2.1).induce
    {v | c v = j}).Connected ∧ ∑ v with c v = j, (List.replicate (K * B) 1).getD v 0 ≤ B at hc
  have hle (j : Fin k) : (Finset.univ.filter fun v => c v = j).card ≤ B := by
    rw [← weight_eq]; exact (hc j).2
  have hsum : K * B = ∑ j, (Finset.univ.filter fun v => c v = j).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_coe.mpr (Finset.mem_univ (c v)))]
    simp
  have heq (j : Fin k) : (Finset.univ.filter fun v => c v = j).card = B := by
    refine (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp ?_ j (Finset.mem_univ j)
    refine le_antisymm (Finset.sum_le_sum fun j _ => hle j) ?_
    rw [← hsum]
    simpa using Nat.mul_le_mul_right B hk
  let P (v : Cell) : ℕ := if h : num B v < K * B then c ⟨num B v, h⟩ else k
  have hP (u : Fin (K * B)) : P (cellOf B u) = c u := by
    have h : num B (cellOf B u) < K * B := by rw [num_cellOf]; exact u.isLt
    simp only [P, h, dite_true]
    congr 2
    exact Fin.ext (num_cellOf B u)
  have back {v : Cell} (hv : v ∈ cells B q ts.length) : ∃ u : Fin (K * B), cellOf B u = v :=
    ⟨⟨num B v, num_lt hv⟩, cellOf_num (mem_cells.mp hv).2⟩
  refine exists_matching (P := P) hB ht (fun v hv => ?_) (fun S v hv hvS ⟨w, hw, hwv, hwS⟩ => ?_)
  · obtain ⟨u, rfl⟩ := back hv
    refine Eq.trans (Eq.symm ?_) (heq (c u))
    rw [hP]
    refine Finset.card_bij (fun x _ => cellOf B x) (fun x hx => ?_) (fun x _ y _ h => ?_)
      fun w hw => ?_
    · exact Finset.mem_filter.mpr ⟨cellOf_mem hB x.isLt, by
        rw [hP]; exact congrArg Fin.val (Finset.mem_filter.mp hx).2⟩
    · exact Fin.ext (by rw [← num_cellOf B x, h, num_cellOf])
    · obtain ⟨hw₁, hw₂⟩ := Finset.mem_filter.mp hw
      obtain ⟨x, rfl⟩ := back hw₁
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by rw [← hP, hw₂])⟩, rfl⟩
  · obtain ⟨u, rfl⟩ := back hv
    obtain ⟨x, rfl⟩ := back hw
    rw [hP, hP] at hwv
    obtain ⟨p⟩ := (hc (c u)).1.preconnected ⟨u, rfl⟩ ⟨x, Fin.ext hwv⟩
    obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart {y | cellOf B y.1 ∈ S} hvS hwS
    have hd (y : {v | c v = c u}) : P (cellOf B y.1) = P (cellOf B u) := by
      rw [hP, hP]; exact congrArg Fin.val y.2
    exact ⟨_, cellOf_mem hB d.fst.1.isLt, _, cellOf_mem hB d.snd.1.isLt, h₁, h₂, hd _, hd _,
      (adj_iff hB ht).mp d.adj⟩

-- In a list of `q` triples that takes every value below `q` in a coordinate, no value occurs twice.
private theorem coordinate_inj {l : List Triple} (hl : l.length = q) (f : Triple → ℕ)
    (h : ∀ a < q, ∃ x ∈ l, f x = a) {i i' : Fin l.length} (he : f (l.get i) = f (l.get i')) :
    i = i' := by
  refine Finset.injOn_of_card_image_eq (s := Finset.univ) (f := fun i => f (l.get i)) ?_
    (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ i')) he
  refine le_antisymm Finset.card_image_le ?_
  have hs : Finset.range q ⊆ Finset.univ.image fun i => f (l.get i) := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := h a (Finset.mem_range.mp ha)
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simpa [hl] using Finset.card_le_card hs

private theorem tripleAt_lt (ht : ThreeDimensionalMatching.WellFormed (q, ts)) (j : ℕ)
    (hj : j < ts.length) :
    (tripleAt ts j).1 < q ∧ (tripleAt ts j).2.1 < q ∧ (tripleAt ts j).2.2 < q := by
  rw [tripleAt, List.getD_eq_getElem _ _ hj]
  exact ht _ (List.getElem_mem hj)

include hB in
private theorem feasible_iff (ht : ThreeDimensionalMatching.WellFormed (q, ts)) :
    BoundedComponentSpanningForestFeasible (withBound (target B q ts) B) ↔
      ThreeDimensionalMatchingFeasible (q, ts) := by
  have hget (r : Fin ts.length) : tripleAt ts r = ts.get r := List.getD_eq_getElem _ _ r.isLt
  constructor
  · intro h
    obtain ⟨M, hM, hx, hy, hz⟩ := matching_of_feasible hB (tripleAt_lt ht) h
    simp only [hget] at hx hy hz
    exact threeDMFeasible_of_finset q ts ht M hM hx hy hz
  · rintro ⟨l, hsub, hl, hx, hy, hz⟩
    obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    have hinj (f : Triple → ℕ) (h : ∀ a < q, ∃! x ∈ l, f x = a) (j j' : ℕ)
        (hj : ∃ i, (e i).1 = j) (hj' : ∃ i, (e i).1 = j')
        (h' : f (tripleAt ts j) = f (tripleAt ts j')) : j = j' := by
      obtain ⟨i, rfl⟩ := hj
      obtain ⟨i', rfl⟩ := hj'
      rw [hget, hget, ← he, ← he] at h'
      rw [coordinate_inj hl f (fun a ha => (h a ha).exists) h']
    have hex (i : ℕ) (hi : i < q) : ∃ j, (∃ k, (e k).1 = j) ∧ (tripleAt ts j).2.2 = i := by
      obtain ⟨x, ⟨hx, rfl⟩, -⟩ := hz i hi
      obtain ⟨k, rfl⟩ := List.get_of_mem hx
      exact ⟨_, ⟨k, rfl⟩, by rw [hget, he]⟩
    choose! g hg using hex
    exact feasible_of_selection hB (tripleAt_lt ht) (fun j ⟨i, hi⟩ => hi ▸ (e i).isLt)
      (hinj _ hx) (hinj _ hy) hg

end Instance

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

-- A graph as the number of its vertices and the list of its edges, with unary numbers.
private abbrev UnaryGraph := List Bool × List (List Bool × List Bool)

private def ones (n : ℕ) : List Bool := List.replicate n true

private def unaryGraph (n : ℕ) (es : List (ℕ × ℕ)) : UnaryGraph :=
  (ones n, es.map fun e => (ones e.1, ones e.2))

-- State `0` reads the number of vertices, states `1` and `2` the two ends of an edge. Every bit is
-- written with the framing that it has in the canonical encoding.
private def reframe : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [true, true, true, true, true, false])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true, true, true, true, true, true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true, true, true, true, false])
  | 2, false => (1, [false])

private theorem encode_ones_succ (n : ℕ) :
    bitEncode (ones (n + 1)) = true :: true :: false :: bitEncode (ones n) := rfl

private theorem reframe_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    scan reframe (fun _ => []) 0 (encodeE n es) = bitEncode (unaryGraph n es) := by
  have hv (v : ℕ) (x : List Bool) :
      scan reframe (fun _ => []) 2 (List.replicate v true ++ false :: x) =
        delimit (bitEncode (ones v)) ++ scan reframe (fun _ => []) 1 x := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, reframe, encode_ones_succ, delimit, ih]
  have hu (u v : ℕ) (x : List Bool) :
      scan reframe (fun _ => []) 1 (List.replicate u true ++ false ::
        (List.replicate v true ++ false :: x)) =
        delimit (bitEncode (ones u, ones v)) ++ scan reframe (fun _ => []) 1 x := by
    simp only [PolyRaw.encode_pair]
    induction u with
    | zero => simp [scan, reframe, hv]; rfl
    | succ u ih => simp [List.replicate_succ, scan, reframe, encode_ones_succ, delimit, ih]
  have he : scan reframe (fun _ => []) 1 (edgeBits es) =
      bitEncode (es.map fun e => (ones e.1, ones e.2)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append, List.map_cons, PolyRaw.encode_cons] at ih ⊢
      rw [hu, ih]
  rw [encodeE_eq, unaryGraph, PolyRaw.encode_pair, ← he]
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, reframe, encode_ones_succ, delimit, ih]

section Triples

variable {α : Type} [BitstringEncoding α]

private theorem polyGrid {n v e : α → ℕ} (hn : PolyRaw n) (hv : PolyRaw v) (he : PolyRaw e)
    (c : ℕ) : PolyRaw fun a => 3 * (e a * n a + v a) + c :=
  .natAdd (.natMul (.const 3) (.natAdd (.natMul he hn) hv)) (.const c)

private theorem polyOffset {n m e r : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (he : PolyRaw e)
    (hr : PolyRaw r) : PolyRaw fun a => 3 * n a * m a + e a * (n a + 1) + r a :=
  .natAdd (.natAdd (.natMul (.natMul (.const 3) hn) hm) (.natMul he (.natAdd hn (.const 1)))) hr

private theorem polyIf {β : Type} [BitstringEncoding β] {x y : α → ℕ} {f g : α → β}
    (hx : PolyRaw x) (hy : PolyRaw y) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if x a = y a then f a else g a :=
  (PolyRaw.ite (.comp (.pair hx hy) .natEq) hf hg).congr fun a => by simp

private theorem polyLt {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => decide (x a < y a) :=
  .comp (f := fun a => (x a, y a)) (.pair hx hy) .natLt

private theorem polyLtIf {β : Type} [BitstringEncoding β] {x y : α → ℕ} {f g : α → β}
    (hx : PolyRaw x) (hy : PolyRaw y) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if x a < y a then f a else g a :=
  (PolyRaw.ite (polyLt hx hy) hf hg).congr fun a => by simp

private theorem polyDummyRank {u v w : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v)
    (hw : PolyRaw w) : PolyRaw fun a => dummyRank (u a) (v a) (w a) :=
  .natSub (.natSub hw (polyLtIf hu hw (.const 1) (.const 0)))
    (polyLtIf hv hw (.const 1) (.const 0))

-- Reading the entries of a list at all its positions is a map over the indexed list.
private theorem map_range_getD {β δ : Type} (l : List δ) (d : δ) (f : ℕ → δ → β) :
    (List.range l.length).map (fun i => f i (l.getD i d)) = l.zipIdx.map fun x => f x.2 x.1 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp [hi]

variable {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hes : PolyRaw es)
  (hr : PolyRaw fun a => List.range (n a))

include hn hes in
private theorem polyFree (c : ℕ) : PolyRaw fun a => freeTriples (n a) (es a).length c := by
  have hN : PolyRaw fun p : α × ℕ => n p.1 := .comp .fst hn
  have hM : PolyRaw fun p : α × ℕ => (es p.1).length := .comp (.comp .fst hes) .length
  have hR := PolyRaw.comp hes .rangeLength
  exact .listMap hR (.pair (polyOffset hN hM .snd (.const 2))
    (.pair (polyOffset hN hM .snd (.const c)) (polyOffset hN hM .snd hN)))

include hn hes hr in
private theorem polyPass (c : ℕ) : PolyRaw fun a => passTriples (n a) (es a).length c := by
  have hN : PolyRaw fun p : (α × ℕ) × ℕ => n p.1.1 := .comp (.comp .fst .fst) hn
  have hM : PolyRaw fun p : (α × ℕ) × ℕ => (es p.1.1).length :=
    .comp (.comp (.comp .fst .fst) hes) .length
  have hV : PolyRaw fun p : (α × ℕ) × ℕ => p.1.2 := .comp .fst .snd
  have hR := PolyRaw.comp (PolyRaw.comp (.fst (α := α) (β := ℕ)) hes) .rangeLength
  have hg := polyGrid hN hV .snd c
  exact .listFlatMap hr (.listMap hR (.pair hg (.pair hg (polyOffset hN hM .snd hV))))

include hn hes hr in
private theorem polyAbsorb (c : ℕ) : PolyRaw fun a => absorbTriples (n a) (es a).length c := by
  have hN : PolyRaw fun p : (α × ℕ) × ℕ => n p.1.1 := .comp (.comp .fst .fst) hn
  have hM : PolyRaw fun p : (α × ℕ) × ℕ => (es p.1.1).length :=
    .comp (.comp (.comp .fst .fst) hes) .length
  have hV : PolyRaw fun p : (α × ℕ) × ℕ => p.1.2 := .comp .fst .snd
  have hE : PolyRaw fun p : (α × ℕ) × ℕ => (p.2 + 1) % (es p.1.1).length :=
    .comp (.pair (.natAdd .snd (.const 1)) hM) BinaryNatArith.natMod_raw
  have hR := PolyRaw.comp (PolyRaw.comp (.fst (α := α) (β := ℕ)) hes) .rangeLength
  have hg := polyGrid hN hV .snd c
  exact .listFlatMap hr (.listMap hR (.pair hg (.pair (polyGrid hN hV hE c) hg)))

-- The port triple of the vertex `v` at the edge `x.1` with number `x.2`.
private def portEntry (n m c v : ℕ) (x : (ℕ × ℕ) × ℕ) : Triple :=
  if v = x.1.1 then
    (3 * n * m + x.2 * (n + 1), 3 * n * m + x.2 * (n + 1) + c, 3 * (x.2 * n + v) + c)
  else if v = x.1.2 then
    (3 * n * m + x.2 * (n + 1) + 1, 3 * n * m + x.2 * (n + 1) + c, 3 * (x.2 * n + v) + c)
  else
    (3 * n * m + x.2 * (n + 1) + 3 + dummyRank x.1.1 x.1.2 v,
      3 * n * m + x.2 * (n + 1) + 3 + dummyRank x.1.1 x.1.2 v, 3 * (x.2 * n + v) + c)

private theorem portTriples_eq (n c : ℕ) (es : List (ℕ × ℕ)) : portTriples n es c =
    (List.range n).flatMap fun v => es.zipIdx.map (portEntry n es.length c v) :=
  congrArg (List.range n).flatMap (funext fun v =>
    map_range_getD es (0, 0) fun e uv => portEntry n es.length c v (uv, e))

include hn hes hr in
private theorem polyPort (c : ℕ) : PolyRaw fun a => portTriples (n a) (es a) c := by
  have hN : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => n p.1.1 := .comp (.comp .fst .fst) hn
  have hM : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => (es p.1.1).length :=
    .comp (.comp (.comp .fst .fst) hes) .length
  have hV : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2 := .comp .fst .snd
  have hE : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2 := .comp .snd .snd
  have hu : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.1 := .comp (.comp .snd .fst) .fst
  have hv : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.2 := .comp (.comp .snd .fst) .snd
  have hg := polyGrid hN hV hE c
  have hc := polyOffset hN hM hE (.const c)
  have hd := PolyRaw.natAdd (polyOffset hN hM hE (.const 3)) (polyDummyRank hu hv hV)
  have he : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) =>
      portEntry (n p.1.1) (es p.1.1).length c p.1.2 p.2 :=
    polyIf hV hu (.pair (polyOffset hN hM hE (.const 0)) (.pair hc hg))
      (polyIf hV hv (.pair (polyOffset hN hM hE (.const 1)) (.pair hc hg)) (.pair hd (.pair hd hg)))
  have hrow : PolyRaw fun p : α × ℕ =>
      (es p.1).zipIdx.map (portEntry (n p.1) (es p.1).length c p.2) :=
    .listMapIdx (.comp .fst hes) he
  exact (PolyRaw.listFlatMap hr hrow).congr fun a => (portTriples_eq _ _ _).symm

include hn hes hr in
private theorem polyColorTriples : PolyRaw fun a => colorTriples (n a) (es a) :=
  .append (.append (.append
    (.append (.append (polyFree hn hes 0) (polyFree hn hes 1)) (polyFree hn hes 2))
    (.append (.append (polyPass hn hes hr 0) (polyPass hn hes hr 1)) (polyPass hn hes hr 2)))
    (.append (.append (polyAbsorb hn hes hr 0) (polyAbsorb hn hes hr 1)) (polyAbsorb hn hes hr 2)))
    (.append (.append (polyPort hn hes hr 0) (polyPort hn hes hr 1)) (polyPort hn hes hr 2))

end Triples

section Target

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyFilter {l : α → List δ} {f : α → δ → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun x : α × δ => f x.1 x.2) : PolyRaw fun a => (l a).filter (f a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if f a d then [d] else []) hl
    (.ite hf (.singleton .snd) .nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split <;> rfl

private theorem polyNum {f : α → Cell} (B : ℕ) (hf : PolyRaw f) : PolyRaw fun a => num B (f a) :=
  .natAdd (.comp hf .snd) (.natMul (.const B) (.comp hf .fst))

-- The number `q`, in unary, and a list of triples over `0, …, q - 1`.
private abbrev UnaryTriples := List Bool × List Triple

private theorem polySize : PolyRaw fun y : UnaryTriples × δ => y.1.1.length :=
  .comp (.comp .fst .fst) .length

private theorem polyRows : PolyRaw fun x : UnaryTriples => 2 * x.1.length + x.2.length :=
  .natAdd (.natMul (.const 2) (.comp .fst .length)) (.comp .snd .length)

private theorem rows_le (x : UnaryTriples) :
    2 * x.1.length + x.2.length ≤ 3 * (bitEncode x).length := by
  have h₁ := PolyRaw.length_le_encode_list x.1
  have h₂ := PolyRaw.length_le_encode_list x.2
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem polyStars (B : ℕ) : PolyRaw fun x : UnaryTriples =>
    ((List.range (2 * x.1.length + x.2.length) ×ˢ List.range B).filter (isLeaf B x.1.length)).map
      fun v => (((v.1, 0), v) : Cell × Cell) := by
  have hv : PolyRaw fun y : UnaryTriples × Cell => y.2.1 := .comp .snd .fst
  have hw : PolyRaw fun y : UnaryTriples × Cell => y.2.2 := .comp .snd .snd
  have hrange := PolyRaw.range polyRows (Polynomial.C 3 * Polynomial.X) fun x => by
    simpa using rows_le x
  have hcells : PolyRaw fun x : UnaryTriples =>
      List.range (2 * x.1.length + x.2.length) ×ˢ List.range B :=
    .listFlatMap hrange (.listMap (.const (List.range B)) (.pair (.comp .fst .snd) .snd))
  have hleaf : PolyRaw fun y : UnaryTriples × Cell => isLeaf B y.1.1.length y.2 :=
    .boolOp Bool.and (polyLt (.const 0) hw)
      (.boolOp (fun u v => !u || v) (polyLt hv (.natMul (.const 2) polySize))
        (polyLt (.natAdd hw (.const 1)) (.const B)))
  exact .listMap (polyFilter hcells hleaf) (.pair (.pair hv (.const 0)) .snd)

private theorem polyPairs (B : ℕ) : PolyRaw fun x : UnaryTriples =>
    (List.range x.1.length).map fun i =>
      (((i, B - 1), (x.1.length + i, B - 1)) : Cell × Cell) := by
  have hrange := PolyRaw.comp (PolyRaw.fst (α := List Bool) (β := List Triple)) .rangeLength
  exact .listMap hrange
    (.pair (.pair .snd (.const (B - 1))) (.pair (.natAdd polySize .snd) (.const (B - 1))))

private theorem polyJoinRow (B : ℕ) :
    PolyRaw fun y : UnaryTriples × (Triple × ℕ) => joins B y.1.1.length y.2.2 y.2.1 := by
  have ht : PolyRaw fun y : UnaryTriples × (Triple × ℕ) => y.2.1 := .comp .snd .fst
  have hrow (r : ℕ) : PolyRaw fun y : UnaryTriples × (Triple × ℕ) =>
      ((2 * y.1.1.length + y.2.2, r) : Cell) :=
    .pair (.natAdd (.natMul (.const 2) polySize) (.comp .snd .snd)) (.const r)
  exact .cons (.pair (.pair (.comp ht .fst) (.const 0)) (hrow 1))
    (.cons (.pair (.pair (.natAdd polySize (.comp (.comp ht .snd) .fst)) (.const 0)) (hrow 2))
      (.singleton (.pair (.pair (.comp (.comp ht .snd) .snd) (.const (B - 1))) (hrow 0))))

private theorem joins_eq (B q : ℕ) (ts : List Triple) :
    ((List.range ts.length).flatMap fun j => joins B q j (tripleAt ts j)) =
      ts.zipIdx.flatMap fun x => joins B q x.2 x.1 := by
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (map_range_getD ts (0, 0, 0) (joins B q))

private theorem polyJoins (B : ℕ) : PolyRaw fun x : UnaryTriples =>
    (List.range x.2.length).flatMap fun j => joins B x.1.length j (tripleAt x.2 j) :=
  (PolyRaw.listFlatMapIdx (h := fun x : UnaryTriples => x.2)
    (f := fun x y => joins B x.1.length y.2 y.1) .snd (polyJoinRow B)).congr
      fun _ => (joins_eq _ _ _).symm

private theorem polyTarget (B : ℕ) :
    PolyRaw fun x : UnaryTriples => target B x.1.length x.2 := by
  have hN := PolyRaw.natMul polyRows (.const B)
  have hedges : PolyRaw fun x : UnaryTriples => cellEdges B x.1.length x.2 :=
    .append (polyStars B) (.append (polyPairs B) (polyJoins B))
  have hrange := PolyRaw.range hN (Polynomial.C 3 * Polynomial.X * Polynomial.C B) fun x => by
    simpa using Nat.mul_le_mul_right B (rows_le x)
  have hweights : PolyRaw fun x : UnaryTriples =>
      List.replicate ((2 * x.1.length + x.2.length) * B) 1 :=
    (PolyRaw.listMap (f := fun _ _ => 1) hrange (.const 1)).congr fun x => by simp
  exact .pair hN (.pair (.listMap hedges
    (.pair (polyNum B (.comp .snd .fst)) (polyNum B (.comp .snd .snd)))) (.pair hweights polyRows))

end Target

/-! ### The reduction -/

-- The instance of a graph with unary numbers.
private def instanceOf (B : ℕ) (x : UnaryGraph) : FixedBoundInstance :=
  target B ((4 * x.1.length + 1) * x.2.length)
    (colorTriples x.1.length (x.2.map fun e => (e.1.length, e.2.length)))

private theorem instanceOf_unaryGraph (B n : ℕ) (es : List (ℕ × ℕ)) :
    instanceOf B (unaryGraph n es) =
      target B ((4 * n + 1) * es.length) (colorTriples n es) := by
  simp [instanceOf, unaryGraph, ones, Function.comp_def]

private theorem polyInstanceOf (B : ℕ) : PolyRaw (instanceOf B) := by
  have hn : PolyRaw fun x : UnaryGraph => x.1.length := .comp .fst .length
  have hm : PolyRaw fun x : UnaryGraph => x.2.length := .comp .snd .length
  have hes : PolyRaw fun x : UnaryGraph => x.2.map fun e => (e.1.length, e.2.length) :=
    .listMap .snd (.pair (.comp (.comp .snd .fst) .length) (.comp (.comp .snd .snd) .length))
  have hq : PolyRaw fun x : UnaryGraph => (4 * x.1.length + 1) * x.2.length :=
    .natMul (.natAdd (.natMul (.const 4) hn) (.const 1)) hm
  have hr := PolyRaw.range hq ((Polynomial.C 4 * Polynomial.X + 1) * Polynomial.X) (fun x => by
    have h₁ := PolyRaw.length_le_encode_list x.1
    have h₂ := PolyRaw.length_le_encode_list x.2
    have h : x.1.length ≤ (bitEncode x).length ∧ x.2.length ≤ (bitEncode x).length := by
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have h' : 4 * x.1.length + 1 ≤ 4 * (bitEncode x).length + 1 := by omega
    simpa using Nat.mul_le_mul h' h.2)
  have hR := PolyRaw.comp (PolyRaw.fst (α := List Bool) (β := List (List Bool × List Bool)))
    .rangeLength
  have hu : PolyRaw fun x : UnaryGraph => (List.range ((4 * x.1.length + 1) * x.2.length)).map
      fun _ => true := .listMap (f := fun _ _ => true) hr (.const true)
  refine (PolyRaw.comp (.pair hu (polyColorTriples hn hes hR)) (polyTarget B)).congr fun x => ?_
  simp [instanceOf]

-- The graphs written by the reduction from SAT to 3-COLOR have no loops, at least three vertices
-- and at least one edge.
private theorem reduceCol_eq_encodeE (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · next φ _ =>
    have h := colGood_colSt φ
    exact ⟨_, _, rfl, h.three_le, List.length_pos_of_mem (List.mem_reverse.mpr h.palette.1),
      fun e he => h.em_lt e (List.mem_reverse.mp he)⟩
  · exact ⟨_, _, rfl, by decide, by decide, by decide⟩

/-- **SAT reduces to BOUNDED COMPONENT SPANNING FOREST with unit weights for every fixed `B ≥
3`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Dyer and Frieze (1985), Theorem 2.1(a), which proves
partitioning the vertices of a planar bipartite graph into connected sets of exactly $B$ vertices
NP-complete for every fixed $B \ge 3$; with unit weights and $K = |V|/B$ components, for a graph
with vertex set $V$, this is the problem here (derived). -/
public theorem satDec_polyManyOneRed_boundedComponentSpanningForestUnitWeightsFixedB
    (B : ℕ) (hB : 3 ≤ B) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (boundedComponentSpanningForestUnitWeightsDec B) := by
  obtain ⟨F, hF, hFe⟩ := polyInstanceOf B
  refine ⟨F ∘ scan reframe (fun _ => []) 0 ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan _ _ _)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, he, hn, hm, hes⟩ := reduceCol_eq_encodeE x
  have hq : 0 < (4 * n + 1) * es.length := Nat.mul_pos (Nat.succ_pos _) hm
  have ht : ThreeDimensionalMatching.WellFormed ((4 * n + 1) * es.length, colorTriples n es) :=
    colorTriples_bounds n es hn hm hes
  have hwf := target_wellFormed hB (tripleAt_lt ht) hq
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, reframe_encodeE,
    hFe, instanceOf_unaryGraph, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_threeDM n es hn hm hes, ← feasible_iff hB ht]
  simp only [boundedComponentSpanningForestUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact and_congr (iff_of_true (fun e h => ⟨(hes e h).1, (hes e h).2.1⟩) hwf) Iff.rfl

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
