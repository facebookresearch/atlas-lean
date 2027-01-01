/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Propagation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Finite power bounds for special linear groups

Fix a dimension at least two and a finite field larger than the detecting
degree. For a symmetric generating set containing the identity, a single
family of short words suffices for the trace, class and diagonal tests. Use
the fiber counts and propagation to obtain two alternative bounds in terms of
a single longer word set. All word lengths, exponents and constants in the
alternatives depend only on the dimension.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups Pointwise

/-- A common detecting degree for the trace, class and diagonal tests. -/
def degree (n : ℕ) := n * (2 * n) + (n * n) * 2 + torusDegree n

/-- Length and size bound for a family detecting all three tests. -/
def connectorBound (n : ℕ) := lengthBound n (degree n)

/-- Word length covering both a detecting family and the fourth power. -/
def radius (n : ℕ) := 4 + connectorBound n

/-- Word length covering the conjugacy class outputs, the diagonal
products from the square, and the square itself. -/
def powerLength (n : ℕ) :=
  radius n + 2 + connectorBound n + (radius n + 2) + (n + 2) * (connectorBound n + 2)

/-- A common upper bound for the two fiber constants times the respective
numbers of connector tuples when at most `lengthBound n (degree n)`
connectors are available. -/
def countCost (n : ℕ) :=
  connectorBound n ^ n * classLimit n + connectorBound n ^ (n + 2) * torusLimit n

variable {n : ℕ} {E G : Type*} [Field E] [IsAlgClosed E] [Group G] [DecidableEq G]
  (φ : G →* GL (Fin n) E) (faithful : Function.Injective φ)
  (det : ∀ a, (φ a).val.det = 1) {A U : Finset G}
  (size : U.card ≤ connectorBound n) (words : U ⊆ A ^ connectorBound n)
  (hit : Detects paired (degree n) (fun g : GL (Fin n) E => g.val.det = 1)
    (fun a : U => φ a.val))

local notation "Frame" => GL (Fin n) E
local notation "J" => Option (Option (Fin n))

include faithful size words hit in
private theorem class_estimate (hn : 0 < n) (symm : A⁻¹ = A) (one : 1 ∈ A)
    (x : G) (hx : x ∈ A ^ radius n) (S : Frame) (reg : Regular S (φ x)) :
    (A.image (fun a => a * x * a⁻¹)).card ^ (n + 1) ≤
      countCost n * (A ^ powerLength n).card ^ n := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B := A.image fun a => a * x * a⁻¹
  have short : B ⊆ A ^ (radius n + 2) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    rw [show radius n + 2 = 1 + radius n + 1 by omega, pow_add, pow_add, pow_one]
    have ia : a⁻¹ ∈ A := by simpa only [symm] using inv_mem_inv ha
    exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, ha, _, hx, rfl⟩, _, ia, rfl⟩
  obtain ⟨v, frame, _⟩ := reg
  have spec (b) (hb : b ∈ B) : ∃ T, Framed T (φ b) v := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    rw [map_mul, map_mul, map_inv]
    exact ⟨_, frame.conj _⟩
  have out (a) (ha : a ∈ B) (i : U) (b) (hb : b ∈ B) :
      a * i.val * b⁻¹ ∈ A ^ powerLength n := by
    apply pow_subset_pow_right one
      (Nat.le_add_right (radius n + 2 + connectorBound n + (radius n + 2)) _)
    rw [pow_add, pow_add]
    have ib : b⁻¹ ∈ A ^ (radius n + 2) := by
      simpa only [← inv_pow, symm] using inv_mem_inv (short hb)
    exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, short ha, _, words i.property, rfl⟩, _, ib, rfl⟩
  have deg : Fintype.card (Fin n) * Fintype.card (Fin n) * 2 ≤ degree n := by
    rw [Fintype.card_fin, degree]
    omega
  have bound := class_count φ faithful (fun i : U => i.val) hit deg B _ spec out
  rw [Fintype.card_fin, Fintype.card_coe, mul_right_comm] at bound
  exact bound.trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)).trans (Nat.le_add_right _ _)))

omit [DecidableEq G] in
include faithful det size hit in
private theorem diagonal_estimate (S : Frame) (p c : Fin n) (pc : p ≠ c) (wall : Bool)
    (B C : Finset G) (diag : ∀ x ∈ B, InTorus S (φ x))
    (same : wall = true → ∀ x ∈ B, spectrumIn S (φ x) c = spectrumIn S (φ x) p)
    (out : ∀ x : J → G, (∀ j, x j ∈ B ∨ x j = 1) → ∀ b : J → U,
      ordered univ.toList (fun j => (b j).val) x ∈ C) :
    B.card ^ (if wall then n + 2 else n + 1) ≤ countCost n * C.card := by
  have deg : torusDegree (Fintype.card (Fin n)) ≤ degree n := by
    rw [Fintype.card_fin, degree]
    exact Nat.le_add_left _ _
  have bound := torus_count φ faithful det (fun i : U => i.val) hit deg S p c pc wall B C
    diag same out
  rw [Fintype.card_fin, Fintype.card_coe, mul_right_comm] at bound
  exact bound.trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)).trans (Nat.le_add_left _ _)))

include faithful det size words hit in
private theorem wall_estimate (one : 1 ∈ A) (S : Frame) (p c : Fin n) :
    (onWall φ S (A ^ 2) p c).card ^ (n + 2) ≤ countCost n * (A ^ powerLength n).card := by
  classical
  by_cases pc : p = c
  · simp [onWall, pc]
  let B := onWall φ S (A ^ 2) p c
  refine diagonal_estimate φ faithful det size hit S p c pc true B _
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ _ h => (mem_filter.mp h).2.2) ?_
  intro x hx b
  have h (j) : x j ∈ A ^ 2 := by
    rcases hx j with m | e
    · exact (mem_filter.mp (mem_filter.mp m).1).1
    · rw [e]; exact one_mem_pow one
  apply pow_subset_pow_right one _ (ordered_mem A univ.toList (fun j => (b j).val) x
    (fun j => words (b j).property) h)
  simp only [length_toList, card_univ, Fintype.card_option, Fintype.card_fin, powerLength]
  exact Nat.le_add_left _ _

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- For `n ≥ 2` and a finite field of size greater than `degree n`, a
symmetric generating set in the special linear group containing one
satisfies one of two cardinality bounds, both using the same power.
The first compares consecutive exponents. The second also involves
the order of the group. -/
theorem power_bound (hn : 2 ≤ n) (large : degree n < Fintype.card k)
    (A : Finset (SpecialLinearGroup (Fin n) k)) (symm : A⁻¹ = A) (one : 1 ∈ A)
    (gen : Subgroup.closure (A : Set (SpecialLinearGroup (Fin n) k)) = ⊤) :
    A.card ^ (wallPower n + 1) ≤ wallCost n (countCost n) * (A ^ powerLength n).card ^
        wallPower n ∨
      Fintype.card (SpecialLinearGroup (Fin n) k) ^ n * A.card ^ (n + 1) ≤
        orbitCost n (countCost n) * (A ^ powerLength n).card ^ (n + (n + 1)) := by
  classical
  let ι := algebraMap k (AlgebraicClosure k)
  let ψ := liftGL (I := Fin n) ι
  have inj : Function.Injective ψ := by
    intro a b e
    exact Subtype.ext (Matrix.map_injective ι.injective (congrArg Units.val e))
  have unit (a) : (ψ a).val.det = 1 := (SpecialLinearGroup.map ι a).property
  obtain ⟨U,size,words,hit⟩ := escape ι large symm one gen
  rw [Fintype.card_fin] at size words
  have pos : 0 < n := by omega
  obtain ⟨a,S,reg⟩ := regular_element pos (by unfold degree; omega) hit
  have seed : (regulars ψ S (A ^ radius n)).Nonempty := by
    refine ⟨a.val, mem_filter.mpr ⟨?_, reg⟩⟩
    exact pow_subset_pow_right one (Nat.le_add_left _ _) (words a.property)
  have four : A ^ 4 ⊆ A ^ radius n := pow_subset_pow_right one (Nat.le_add_right _ _)
  have sqle := card_le_card (pow_subset_pow_right one
    (show 2 ≤ powerLength n by unfold powerLength; omega))
  refine propagate ψ pos symm gen four seed sqle
    (class_estimate ψ inj size words hit pos symm one)
    (wall_estimate ψ inj unit size words hit one) ?_
  let p : Fin n := ⟨0, pos⟩
  let c : Fin n := ⟨1, hn⟩
  have pc : p ≠ c := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [← card_univ]
  exact diagonal_estimate ψ inj unit size hit S p c pc false _ _
    (fun _ h => (mem_filter.mp h).2) (by simp) (fun _ _ _ => mem_univ _)

/-- The common word length is at least three. -/
theorem powerLength_ge (n : ℕ) : 3 ≤ powerLength n := by
  unfold powerLength
  omega

end MetaMathlibExt.SpecialLinearGrowth
