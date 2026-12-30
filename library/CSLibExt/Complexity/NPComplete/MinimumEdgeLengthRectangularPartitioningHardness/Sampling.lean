/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Blocks
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Contacts
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sampling arbitrary partitions

Sample every block at the same offset in both coordinates. A cut between samples forces
at least one cut along the segment joining them. The transverse coordinate recovers the
offset, so even across different samplings we can charge each fine cut at most once.
There is no alignment assumption on the fine rectangles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation

open Core

variable {P Q : List Cell} {rs : List Rect} {L k B : ℕ}

private def sample (L k : ℕ) (p : Cell) : Cell := (L * p.1 + (k + 1), L * p.2 + (k + 1))

private def first (L k a : ℕ) := (a - (k + 1) + (L - 1)) / L

private def project (L k : ℕ) (r : Rect) : Rect :=
  let x := first L k r.1
  let y := first L k r.2.1
  (x, y, first L k (r.1 + r.2.2.1) - x, first L k (r.2.1 + r.2.2.2) - y)

private theorem first_le (hL : 0 < L) (k a x : ℕ) : first L k a ≤ x ↔ a ≤ L * x + (k + 1) := by
  rw [first, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hL, Nat.succ_mul, Nat.mul_comm x L]
  omega

private theorem in_project (hL : 0 < L) (k : ℕ) {r : Rect} {p : Cell} :
    inRect (project L k r) p ↔ inRect r (sample L k p) := by
  have := first_le hL k r.1 p.1
  have := first_le hL k (r.1 + r.2.2.1) p.1
  have := first_le hL k r.2.1 p.2
  have := first_le hL k (r.2.1 + r.2.2.2) p.2
  rw [inside_iff, inside_iff]
  simp only [sample, project]
  omega

private theorem sample_mem (hq : Enumerates P.toFinset L Q) (hk : k < L - 2) (p : Cell) :
    sample L k p ∈ Q ↔ p ∈ P := by
  have hL : 0 < L := by omega
  have hp : coarse L (sample L k p) = p := by
    simp [coarse, sample, Nat.mul_add_div hL, Nat.div_eq_of_lt (show k + 1 < L by omega)]
  have he : coarse L ((sample L k p).1 + 1, (sample L k p).2) = p := by
    simp [coarse, sample, Nat.add_assoc, Nat.mul_add_div hL,
      Nat.div_eq_of_lt (show k + (1 + 1) < L by omega), Nat.div_eq_of_lt (show k + 1 < L by omega)]
  rw [hq, Pixel]
  simp only [Solid, hp, he, List.mem_toFinset]
  exact or_iff_left_of_imp And.left

private theorem project_part (hq : Enumerates P.toFinset L Q) (hk : k < L - 2)
    (h : IsRectPartition Q rs) : IsRectPartition P (rs.map (project L k)) := by
  have hL : 0 < L := by omega
  refine ⟨?_, h.2.1.map _ ?_, ?_⟩
  · intro r hr p he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (sample_mem hq hk p).mp (h.1 _ ha _ ((in_project hL k).mp he))
  · intro a b hd p he
    exact hd _ ⟨(in_project hL k).mp he.1, (in_project hL k).mp he.2⟩
  · intro p hp
    obtain ⟨r, hr, he⟩ := h.2.2 _ ((sample_mem hq hk p).mpr hp)
    exact ⟨_, List.mem_map_of_mem hr, (in_project hL k).mpr he⟩

private def path (p : Cell) (v : Bool) (j : ℕ) : Cell :=
  if v then (p.1, p.2 + j) else (p.1 + j, p.2)

private theorem path_mem (hq : Enumerates P.toFinset L Q) (hk : k < L - 2) {p : Cell}
    {v : Bool} (hp : p ∈ P.toFinset) (hp' : step p v ∈ P.toFinset) {j : ℕ} (hj : j ≤ L) :
    path (sample L k p) v j ∈ Q := by
  have hL : 0 < L := by omega
  have hi : (k + 1 + j) / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  have hd : (k + 1 + j) / L = 0 ∨ (k + 1 + j) / L = 1 :=
    (Nat.lt_succ_iff_lt_or_eq.mp hi).imp_left Nat.lt_one_iff.mp
  apply (hq _).mpr
  left
  unfold Solid
  have hstep (x) : (L * x + (k + 1) + j) / L = x + (k + 1 + j) / L := by
    rw [Nat.add_assoc, Nat.mul_add_div hL]
  cases v <;> rcases hd with he | he <;>
    simp only [path, sample, coarse, Bool.false_eq_true, ↓reduceIte, hstep, Nat.mul_add_div hL,
      Nat.div_eq_of_lt (show k + 1 < L by omega), he, Nat.add_zero, Prod.mk.eta] <;>
      first | exact hp | exact hp'

private theorem follow (h : IsRectPartition Q rs) {r : Rect} (hr : r ∈ rs) {p : Cell} {v : Bool}
    (he : (p, v) ∈ kept rs) (hp : inRect r p) : inRect r (step p v) := by
  obtain ⟨s, hs, h₁, h₂⟩ := mem_kept.mp he
  have perm := List.perm_cons_erase hr
  have hd := (perm.pairwise_iff (fun h p e => h p e.symm)).mp h.2.1
  rcases List.mem_cons.mp (perm.mem_iff.mp hs) with rfl | hs'
  · exact h₂
  · exact ((List.pairwise_cons.mp hd).1 _ hs' _ ⟨hp, h₁⟩).elim

private theorem forced (hq : Enumerates P.toFinset L Q) (hk : k < L - 2) (h : IsRectPartition Q rs)
    {p : Cell} {v : Bool} (hp : p ∈ cut P.toFinset (rs.map (project L k)) v) :
    ∃ j < L, path (sample L k p) v j ∈ cut Q.toFinset rs v := by
  have hL : 0 < L := by omega
  obtain ⟨h₁, h₂, h₃⟩ := mem_cut.mp hp
  obtain ⟨r, hr, ha⟩ := h.2.2 _ ((sample_mem hq hk p).mpr (List.mem_toFinset.mp h₁))
  by_contra hn
  have inside (j : ℕ) (hj : j ≤ L) : inRect r (path (sample L k p) v j) := by
    induction j with
    | zero => simpa [path] using ha
    | succ j ih =>
      have eq : path (sample L k p) v (j + 1) = step (path (sample L k p) v j) v := by
        cases v <;> simp [step, path, add_assoc]
      rw [eq]
      refine follow h hr ?_ (ih (by omega))
      by_contra hn'
      exact hn ⟨j, hj, mem_cut.mpr ⟨List.mem_toFinset.mpr (path_mem hq hk h₁ h₂ (by omega)),
        List.mem_toFinset.mpr (eq ▸ path_mem hq hk h₁ h₂ hj), hn'⟩⟩
  have hb := inside L le_rfl
  rw [show path (sample L k p) v L = sample L k (step p v) by
    cases v <;> simp [path, sample, step, Nat.mul_succ] <;> omega] at hb
  exact h₃ (mem_kept.mpr ⟨_, List.mem_map_of_mem hr,
    (in_project hL k).mpr ha, (in_project hL k).mpr hb⟩)

-- Recover an offset and a coarse cut base from a fine cut. Only values on the
-- segments between samples matter; this map need not recognize a segment's endpoints.
private def charge (L : ℕ) (v : Bool) (p : Cell) : Σ _ : ℕ, Cell :=
  if v then ⟨p.1 % L - 1, p.1 / L, (p.2 - p.1 % L) / L⟩
  else ⟨p.2 % L - 1, (p.1 - p.2 % L) / L, p.2 / L⟩

private theorem charge_path (hk : k < L - 2) (p : Cell) (v : Bool) {j : ℕ} (hj : j < L) :
    charge L v (path (sample L k p) v j) = ⟨k, p⟩ := by
  have hL : 0 < L := by omega
  have h (x : ℕ) : L * x + (k + 1) + j - (k + 1) = L * x + j := by omega
  cases v <;> simp [sample, path, charge, Nat.mod_eq_of_lt (show k + 1 < L by omega),
    h, Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt (show k + 1 < L by omega)]

private theorem sum_cuts (hq : Enumerates P.toFinset L Q) (h : IsRectPartition Q rs) (v : Bool) :
    (∑ k ∈ Finset.range (L - 2), (cut P.toFinset (rs.map (project L k)) v).card) ≤
      (cut Q.toFinset rs v).card := by
  rw [← Finset.card_sigma (σ := fun _ : ℕ => Cell)]
  refine (Finset.card_le_card (t := (cut Q.toFinset rs v).image (charge L v)) ?_).trans
    Finset.card_image_le
  rintro ⟨k, p⟩ hp
  obtain ⟨hk, hcut⟩ := Finset.mem_sigma.mp hp
  have hkl : k < L - 2 := Finset.mem_range.mp hk
  obtain ⟨j, hj, hmem⟩ := forced hq hkl h hcut
  exact Finset.mem_image.mpr ⟨_, hmem, charge_path hkl _ _ hj⟩

private theorem sum_length (hq : Enumerates P.toFinset L Q) (hp : P.Nodup) (hn : Q.Nodup)
    (h : IsRectPartition Q rs) :
    (∑ k ∈ Finset.range (L - 2), edgeLength P (rs.map (project L k))) ≤ edgeLength Q rs := by
  simp only [length_cuts hp, length_cuts hn, Finset.sum_add_distrib]
  exact Nat.add_le_add (sum_cuts hq h false) (sum_cuts hq h true)

private theorem slack (N B : ℕ) (hb : B ≤ 2 * N) :
    scale N * B + 16 * N < (scale N - 2) * (B + 1) := by
  rw [Nat.mul_succ, Nat.sub_mul]
  have hL : scale N = 32 * N + 8 := rfl
  omega

/-- For duplicate-free coarse and corrected enumerations, a budget `B` at most twice the
number of coarse cells is feasible exactly when the scaled budget with correction allowance
is feasible. The scale is `32 * N + 8` and the allowance is `16 * N` for `N` coarse cells. -/
public theorem feasible (hp : P.Nodup) (hn : Q.Nodup) (hq : Enumerates P.toFinset
    (scale P.toFinset.card) Q) (hb : B ≤ 2 * P.toFinset.card) :
    MinimumEdgeLengthRectangularPartitioningFeasible (P, B) ↔
      MinimumEdgeLengthRectangularPartitioningFeasible
        (Q, scale P.toFinset.card * B + 16 * P.toFinset.card) := by
  refine ⟨lift_feasible (by unfold scale; omega) hq hp hn, ?_⟩
  rintro ⟨rs, hr, he⟩
  change IsRectPartition Q rs at hr
  change edgeLength Q rs ≤ scale P.toFinset.card * B + 16 * P.toFinset.card at he
  by_contra h
  have hl := sum_length hq hp hn hr
  have hu := Finset.sum_le_sum (s := Finset.range (scale P.toFinset.card - 2))
    (f := fun _ => B + 1) (g := fun k => edgeLength P (rs.map (project (scale P.toFinset.card) k)))
    (fun k hk => Nat.lt_of_not_ge fun h' => h ⟨_, project_part hq (Finset.mem_range.mp hk) hr, h'⟩)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hu
  exact (Nat.not_lt_of_ge (hu.trans (hl.trans he))) (slack _ _ hb)

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation
