/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Counters
public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Gates

/-!
# A diagonal array of crossings

Row signals run down and right, column signals down and left. Tiles at a common height
are sixteen positions apart. Thus their interiors are disjoint; the two output sites of a
tile are input sites in the next layer. An extra row and column of sites hold the outputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet

/-- The height of the array including margins. -/
def span (a : ExactHittingSetInstance) : ℕ := 8 * (a.2.length + (labels a).length) + 16

/-- Horizontal origin of the crossing for a row and a column. -/
def left (a : ExactHittingSetInstance) (i j : ℕ) : ℕ :=
  span a + 8 + 8 * (a.2.length - i + j)

/-- Vertical origin of a crossing. -/
def top (i j : ℕ) : ℕ := 8 + 8 * (i + j)

/-- Local marks, including the two boundary conditions on the row counter. -/
def tile (a : ExactHittingSetInstance) (i j : ℕ) : List Mark :=
  crossing (hit a i j) ++ (if j = 0 then [(6, 0, 0)] else []) ++
    (if j + 1 = (labels a).length then [(14, 8, 1)] else [])

/-- The circuit obtained by positioning one tile per incidence-matrix entry. -/
def circuit (a : ExactHittingSetInstance) : List Mark :=
  (List.range a.2.length).flatMap fun i =>
    (List.range (labels a).length).flatMap fun j =>
      (tile a i j).map fun p => (left a i j + p.1, top i j + p.2.1, p.2.2)

/-- **Circuit bounds.** Every mark is on the correct parity and inside the region where
horizontal passage through the six surrounding triangles will be forced. -/
theorem circuit_bounds (a : ExactHittingSetInstance) {p : Mark} (hp : p ∈ circuit a) :
    p.2.2 ≤ 3 ∧ (p.1 + p.2.1) % 2 = 0 ∧ 6 ≤ p.2.1 ∧ p.2.1 < span a ∧
      p.2.1 + 8 ≤ p.1 ∧ p.1 + p.2.1 + 8 ≤ 3 * span a := by
  simp only [circuit, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨i, hi, j, hj, ⟨x, y, k⟩, h, rfl⟩ := hp
  have hb : k ≤ 3 ∧ (x + y) % 2 = 0 ∧ InTile x y := by
    simp only [tile, List.mem_append] at h
    rcases h with (h | h) | h
    · have he := crossing_bounds _ _ h
      exact ⟨he.1, he.2.1, he.2.2.1⟩
    · split at h <;> simp_all [InTile]
    · split at h <;> simp_all [InTile]
  unfold InTile at hb
  simp only [left, top, span]
  omega

private def localBits (a : ExactHittingSetInstance) (d : BitsAt) (i j : ℕ) : BitsAt :=
  fun x y => d (left a i j + x) (top i j + y)

private theorem fits_circuit (a : ExactHittingSetInstance) (d : BitsAt) :
    Fits d (circuit a) ↔ ∀ i < a.2.length, ∀ j < (labels a).length,
      Fits (localBits a d i j) (crossing (hit a i j)) ∧
      (j = 0 → (localBits a d i j 6 0).val = 0) ∧
      (j + 1 = (labels a).length → (localBits a d i j 14 8).val = 1) := by
  simp only [Fits, circuit, List.forall_mem_flatMap, List.mem_range, List.forall_mem_map,
    tile, List.forall_mem_append, localBits, Reads, Nat.add_assoc]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  split <;> split <;> simp [and_assoc] <;> grind

private theorem seam_row (a : ExactHittingSetInstance) (d : BitsAt) (i j : ℕ) :
    localBits a d i j 14 8 = localBits a d i (j + 1) 6 0 := by
  simp only [localBits, left, top]; congr 1

private theorem seam_col (a : ExactHittingSetInstance) (d : BitsAt) (i j : ℕ)
    (hi : i < a.2.length) :
    localBits a d i j 2 8 = localBits a d (i + 1) j 10 0 := by
  simp only [localBits, left, top]; congr 1 <;> omega

private def asBool (x : Fin 2) : Bool := decide (x.val = 1)

private theorem read_bit (x : Fin 2) : (asBool x).toNat = x.val := by
  revert x; unfold asBool; decide

private theorem sound (a : ExactHittingSetInstance) (d : BitsAt) (hd : Fits d (circuit a)) :
    Counters a := by
  have H := (fits_circuit a d).mp hd
  refine ⟨fun i j => asBool (localBits a d i j 6 0),
    fun i j => asBool (localBits a d i j 10 0), fun i hi => ?_⟩
  have hn : 0 < (labels a).length := by simp [labels]
  refine ⟨by simp [asBool, (H i hi 0 hn).2.1 rfl], ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, (labels a).length = j + 1 := ⟨_, (Nat.sub_add_cancel hn).symm⟩
    have h := (H i hi j (by omega)).2.2 hj.symm
    rw [seam_row] at h
    simp [hj, asBool, h]
  · intro j hj
    obtain ⟨hc, hr⟩ := crossing_sound (H i hi j hj).1
    rw [seam_col _ _ _ _ hi] at hc
    rw [seam_row] at hr
    refine ⟨congrArg asBool hc, ?_⟩
    cases he : hit a i j <;> simpa [he, read_bit] using hr

private theorem interior (a : ExactHittingSetInstance) (f : ℕ → ℕ → BitsAt) :
    ∃ d : BitsAt, ∀ i ≤ a.2.length, ∀ j, ∀ x < 16, ∀ y < 8,
      localBits a d i j x y = f i j x y := by
  classical
  let d : BitsAt := fun X Y => if ∃ i ≤ a.2.length, ∃ j x y, x < 16 ∧ y < 8 ∧
      left a i j + x = X ∧ top i j + y = Y ∧ f i j x y = 1 then 1 else 0
  refine ⟨d, fun i hi j x hx y hy => ?_⟩
  simp only [localBits, d]
  split
  · rename_i h
    obtain ⟨r, hr, c, u, v, hu, hv, he, he', h⟩ := h
    unfold left at he
    unfold top at he'
    have : r = i ∧ c = j ∧ u = x ∧ v = y := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    exact h.symm
  · rename_i h
    have : f i j x y ≠ 1 := fun e => h ⟨i, hi, j, x, y, hx, hy, rfl, rfl, e⟩
    omega

private theorem complete (a : ExactHittingSetInstance) (h : Counters a) :
    ∃ d, Fits d (circuit a) := by
  obtain ⟨r, c, H⟩ := h
  have aux (i j : ℕ) : ∃ d : BitsAt, (d 6 0).val = (r i j).toNat ∧
      (d 10 0).val = (c i j).toNat ∧ (i < a.2.length → j < (labels a).length →
        Fits d (crossing (hit a i j)) ∧ (d 2 8).val = (c (i + 1) j).toNat ∧
          (d 14 8).val = (r i (j + 1)).toNat) := by
    by_cases e : i < a.2.length ∧ j < (labels a).length
    · obtain ⟨hc, hr⟩ := (H i e.1).2.2 j e.2
      obtain ⟨d, hd, hl, hu, hb, hw⟩ := crossing_complete _ _ _ _ hr
      exact ⟨d, hl, hu, fun _ _ => ⟨hd, hc.symm ▸ hb, hw⟩⟩
    · have bound (b : Bool) : b.toNat < 2 := by cases b <;> decide
      exact ⟨fun x _ => if x = 6 then ⟨_, bound (r i j)⟩ else ⟨_, bound (c i j)⟩,
        rfl, rfl, fun hi hj => (e ⟨hi, hj⟩).elim⟩
  choose f hf using aux
  obtain ⟨d, hd⟩ := interior a f
  refine ⟨d, (fits_circuit a d).mpr fun i hi j hj => ?_⟩
  obtain ⟨ht, hb, hw⟩ := (hf i j).2.2 hi hj
  have he (x y : ℕ) (hxy : InTile x y) : localBits a d i j x y = f i j x y := by
    rcases hxy with ⟨hx, hy⟩ | ⟨(rfl | rfl), rfl⟩
    · exact hd i hi.le j x hx y hy
    · rw [seam_col _ _ _ _ hi, hd _ hi _ _ (by decide) _ (by decide)]
      exact Fin.ext ((hf _ _).2.1.trans hb.symm)
    · rw [seam_row, hd _ hi.le _ _ (by decide) _ (by decide)]
      exact Fin.ext ((hf _ _).1.trans hw.symm)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, k⟩ hp
    obtain ⟨_, _, hx, hy⟩ := crossing_bounds _ _ hp
    have h := ht _ hp
    simp only [Reads] at h ⊢
    rw [he _ _ hx]
    by_cases hk : k < 2
    · rw [ite_eq_left hk] at h ⊢; exact h
    · obtain ⟨h₁, h₂⟩ := hy (Nat.le_of_not_gt hk)
      rw [ite_eq_right hk] at h ⊢
      rwa [he _ _ h₁, he _ _ h₂]
  · rintro rfl
    rw [he _ _ (by unfold InTile; decide), (hf _ _).1, (H i hi).1]; rfl
  · intro e
    rw [he _ _ (by unfold InTile; decide), hw, e, (H i hi).2.1]; rfl

/-- **Correctness of the diagonal array.** A bit assignment realizes all pins and staggered
sums exactly when the original well-formed exact hitting set instance is feasible. -/
theorem fits_circuit_iff (a : ExactHittingSetInstance) (ha : WellFormed a) :
    (∃ d, Fits d (circuit a)) ↔ ExactHittingSetFeasible a := by
  rw [← counters_iff_feasible a ha]
  exact ⟨fun ⟨d, hd⟩ => sound a d hd, complete a⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
