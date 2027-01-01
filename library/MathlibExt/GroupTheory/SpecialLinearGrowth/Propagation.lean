/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Incidence

/-!
# Propagation of regular intersections

Work with a positive-dimensional representation of a finite group and a
symmetric generating set `A`. Let `B` contain `A⁴` and a regular element in a
starting frame. Under the bounds of `propagate`, the class estimate gives a
lower bound on the number of diagonal elements in `A²` in this frame. Unless
the first growth inequality holds, removing all walls leaves at least half of
these elements and at least one regular element. Conjugating by generators and
repeating the argument reaches every translate of the starting frame. Counting
incidences gives the second growth bound.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups Pointwise

/-- Exponent on the longer word set in the wall estimate. The exponent on
the generating set is one larger. -/
def wallPower (n : ℕ) := n * (n + 2) + (n + 1)

/-- Constant from applying the class and wall estimates with common
constant `C`, allowing for at most `n²` walls. -/
def wallCost (n C : ℕ) := C ^ (n + 2) * (2 * (n * n)) ^ ((n + 1) * (n + 2)) * C ^ (n + 1)

/-- Constant from the class estimate and the count of incidences with
regular elements, including the `n^n` bound on eigenvalue orderings. -/
def orbitCost (n C : ℕ) := C * 2 ^ (n + 1) * (n ^ n) ^ (n + 1) * C

private theorem large_wall {n N D W C Q : ℕ}
    (cl : N ^ (n + 1) ≤ C * Q ^ n * D ^ (n + 1))
    (wall : W ^ (n + 2) ≤ C * Q) (many : D ≤ 2 * (n * n) * W) :
    N ^ (wallPower n + 1) ≤ wallCost n C * Q ^ wallPower n := by
  calc
    _ = (N ^ (n + 1)) ^ (n + 2) := by rw [← pow_mul, show wallPower n + 1 =
      (n + 1) * (n + 2) by unfold wallPower; ring]
    _ ≤ (C * Q ^ n * (2 * (n * n) * W) ^ (n + 1)) ^ (n + 2) :=
      Nat.pow_le_pow_left (cl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left many _))) _
    _ = (C * Q ^ n) ^ (n + 2) * (2 * (n * n)) ^ ((n + 1) * (n + 2)) *
          (W ^ (n + 2)) ^ (n + 1) := by
      rw [mul_pow, ← pow_mul, mul_pow _ W, ← pow_mul, mul_comm (n + 2) (n + 1)]
      ring
    _ ≤ (C * Q ^ n) ^ (n + 2) * (2 * (n * n)) ^ ((n + 1) * (n + 2)) *
          (C * Q) ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wall _)
    _ = _ := by
      rw [mul_pow, mul_pow C Q, wallCost, wallPower, pow_add Q (n * (n + 2)), pow_mul Q]
      ring

private theorem many_frames {n H N R T C Q : ℕ} (pos : 0 < H)
    (cl : N ^ (n + 1) ≤ C * Q ^ n * (2 * R) ^ (n + 1))
    (inc : H * R ≤ Q * (n ^ n * T)) (tor : T ^ (n + 1) ≤ C * H) :
    H ^ n * N ^ (n + 1) ≤ orbitCost n C * Q ^ (n + (n + 1)) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = H ^ (n + 1) * N ^ (n + 1) := by rw [pow_succ' H, mul_assoc]
    _ ≤ H ^ (n + 1) * (C * Q ^ n * (2 * R) ^ (n + 1)) := Nat.mul_le_mul_left _ cl
    _ = C * Q ^ n * 2 ^ (n + 1) * (H * R) ^ (n + 1) := by
      rw [mul_pow, mul_pow H R]
      ring
    _ ≤ C * Q ^ n * 2 ^ (n + 1) * (Q * (n ^ n * T)) ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _)
    _ = C * Q ^ n * 2 ^ (n + 1) * Q ^ (n + 1) * (n ^ n) ^ (n + 1) *
          T ^ (n + 1) := by rw [mul_pow, mul_pow]; ring
    _ ≤ C * Q ^ n * 2 ^ (n + 1) * Q ^ (n + 1) * (n ^ n) ^ (n + 1) *
          (C * H) := Nat.mul_le_mul_left _ tor
    _ = _ := by rw [orbitCost, pow_add Q n (n + 1)]; ring

variable {E G : Type*} [Field E] [Group G] {n : ℕ} (φ : G →* GL (Fin n) E)

local notation "Frame" => GL (Fin n) E

open Classical in
/-- Diagonal elements of `B` in frame `S` with equal entries at two
different indices. The set is empty if the two indices coincide. -/
def onWall (S : Frame) (B : Finset G) (p c : Fin n) :=
  (diagonals φ S B).filter fun x => p ≠ c ∧ spectrumIn S (φ x) c = spectrumIn S (φ x) p

private theorem remove_walls (hn : 0 < n) (S : Frame) (B : Finset G)
    (few : ∀ p c, 2 * (n * n) * (onWall φ S B p c).card < (diagonals φ S B).card) :
    (diagonals φ S B).card ≤ 2 * (regulars φ S B).card ∧ (regulars φ S B).Nonempty := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f (j : Fin n × Fin n) := onWall φ S B j.1 j.2
  obtain ⟨j,_,max⟩ := exists_max_image univ (fun i => (f i).card) univ_nonempty
  have cover : diagonals φ S B ⊆ regulars φ S B ∪ univ.biUnion f := by
    intro x hx
    obtain ⟨mem, diag⟩ := mem_filter.mp hx
    by_cases h : Function.Injective (spectrumIn S (φ x))
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, regular_iff.mpr ⟨diag,h⟩⟩)
    obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b), mem_univ _, mem_filter.mpr
      ⟨hx, ne, e.symm⟩⟩)
  have size : (univ.biUnion f).card ≤ (n * n) * (f j).card := by
    apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul _ _ _ max
  have total := (card_le_card cover).trans (card_union_le _ _)
  have bound : 2 * ((n * n) * (f j).card) < (diagonals φ S B).card := by
    rw [← mul_assoc]
    exact few _ _
  rw [← card_pos]
  omega

variable [DecidableEq G] {A : Finset G}

private theorem translate_short (symm : A⁻¹ = A) {S : Frame}
    (short : (regulars φ S (A ^ 2)).Nonempty) {a : G} (ha : a ∈ A) :
    (regulars φ (φ a * S) (A ^ 4)).Nonempty := by
  classical
  obtain ⟨x,hx⟩ := short
  obtain ⟨mem,reg⟩ := mem_filter.mp hx
  refine ⟨a * x * a⁻¹, mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [show 4 = (1 + 2) + 1 from rfl, pow_add, pow_add, pow_one]
    have ia : a⁻¹ ∈ A := by simpa only [symm] using inv_mem_inv ha
    exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, ha, _, mem, rfl⟩, _, ia, rfl⟩
  · rw [map_mul, map_mul, map_inv]
    exact reg.conj _

/-- In positive dimension, let `A` be a finite symmetric generating set
in a finite group. Suppose `B` contains its fourth power
and contains an element regular in some frame. Assume the class bound
for conjugation by `A` of regular elements in `B`, the wall bound in
`A²`, and the diagonal subgroup bound in the whole group, with common
constant `C` and size parameter `Q` at least the size of `A²`. Then
either the wall inequality holds or counting translates of the starting
frame gives the displayed bound involving the order of the group. -/
theorem propagate [Fintype G] (hn : 0 < n) (symm : A⁻¹ = A)
    (gen : Subgroup.closure (A : Set G) = ⊤) {B : Finset G} (four : A ^ 4 ⊆ B)
    {S : Frame} (seed : (regulars φ S B).Nonempty) {C Q : ℕ} (sqle : (A ^ 2).card ≤ Q)
    (cl : ∀ x ∈ B, ∀ T, Regular T (φ x) →
      (A.image (fun a => a * x * a⁻¹)).card ^ (n + 1) ≤ C * Q ^ n)
    (wall : ∀ T p c, (onWall φ T (A ^ 2) p c).card ^ (n + 2) ≤ C * Q)
    (tor : (diagonals φ S univ).card ^ (n + 1) ≤ C * Fintype.card G) :
    A.card ^ (wallPower n + 1) ≤ wallCost n C * Q ^ wallPower n ∨
      Fintype.card G ^ n * A.card ^ (n + 1) ≤ orbitCost n C * Q ^ (n + (n + 1)) := by
  classical
  by_cases small : A.card ^ (wallPower n + 1) ≤ wallCost n C * Q ^ wallPower n
  · exact Or.inl small
  right
  have base (T : Frame) (h : (regulars φ T B).Nonempty) :
      A.card ^ (n + 1) ≤ C * Q ^ n * (diagonals φ T (A ^ 2)).card ^ (n + 1) := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨mem,reg⟩ := mem_filter.mp hx
    apply (Nat.pow_le_pow_left (conjugate_bound φ symm reg) _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (cl x mem T reg)
  have shrink (T : Frame) (h : (regulars φ T B).Nonempty) :
      (diagonals φ T (A ^ 2)).card ≤ 2 * (regulars φ T (A ^ 2)).card ∧
        (regulars φ T (A ^ 2)).Nonempty := by
    apply remove_walls φ hn
    intro p c
    exact lt_of_not_ge fun many => small (large_wall (base T h) (wall T p c) many)
  have reach : ∀ g : G, (regulars φ (φ g * S) B).Nonempty := by
    refine generated symm gen ?_ ?_
    · simpa using seed
    intro a ha g hg
    rw [map_mul, mul_assoc]
    obtain ⟨y,hy⟩ := translate_short φ symm (shrink _ hg).2 ha
    exact ⟨y, mem_filter.mpr ((mem_filter.mp hy).imp_left fun m => four m)⟩
  obtain ⟨g,hg⟩ := incidence_bound φ S (A ^ 2)
  have h := reach g
  exact many_frames Fintype.card_pos ((base _ h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (shrink _ h).1 _)))
    (hg.trans (Nat.mul_le_mul_right _ sqle)) tor

end MetaMathlibExt.SpecialLinearGrowth
