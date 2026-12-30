/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Products

/-!
# Linear tests for products in a diagonal subgroup

In the two systems of effective frames, sum the diagonal variations and
a separate scalar matrix. Also read one pivot in every block. On a wall,
read a second entry in each row block. Off the wall, read the entire
extra block instead. With distinct pivot and second index, the shear
frames give an injective test at the anchor. Over an algebraically closed
field the same holds for suitable connectors from a family detecting
nonvanishing on determinant-one matrices through the stated degree.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups

variable {E I : Type*} [Field E] [Fintype I] [DecidableEq I]

local notation "J" => Option (Option I)
local notation "V" => Option (J × I)
local notation "R" => (I × I) ⊕ J ⊕ I

/-- Coordinates read in addition to the matrix equation. Every block
has a pivot, and the other readings depend on whether the row blocks
are constrained by a wall. -/
def reading (p c : I) (wall : Bool) : J ⊕ I → J × I
  | .inl j => (j, p)
  | .inr i => if wall then (some (some i), c) else (none, i)

/-- The matrix equation between the right frames `F` and left frames `T`,
together with the pivot and additional coordinate readings. -/
def torusTest (p c : I) (wall : Bool) (F T : J → GL I E) :
    (V → E) →ₗ[E] (R → E) where
  toFun w := Sum.elim (fun q =>
    (w none • (1 : Matrix I I E) + ∑ j, (T j).val *
      diagonal (fun i => w (some (j,i))) * ((F j)⁻¹).val) q.1 q.2)
    (fun q => w (some (reading p c wall q)))
  map_add' a b := by
    ext (q | q)
    · simp only [Sum.elim_inl, Pi.add_apply, add_smul, ← diagonal_add, mul_add,
        add_mul, sum_add_distrib]
      rw [add_add_add_comm]
      rfl
    · rfl
  map_smul' t a := by
    ext (q | q)
    · have e (j : J) : (fun i => (t • a) (some (j,i))) =
          t • fun i => a (some (j,i)) := rfl
      dsimp only [Sum.elim_inl, RingHom.id_apply]
      simp only [e, diagonal_smul,
        Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_add]
      rfl
    · rfl

/-- Vanishing of the test amounts to the matrix equation and zero
values at all the chosen coordinates. -/
theorem torusTest_eq_zero (p c : I) (wall : Bool) (F T : J → GL I E) (w : V → E) :
    torusTest p c wall F T w = 0 ↔
      (w none • (1 : Matrix I I E) + ∑ j, (T j).val *
        diagonal (fun i => w (some (j,i))) * ((F j)⁻¹).val = 0) ∧
      ∀ q, w (some (reading p c wall q)) = 0 := by
  constructor
  · exact fun h => ⟨Matrix.ext fun i j => congrFun h (.inl (i,j)), fun q => congrFun h (.inr q)⟩
  rintro ⟨h,k⟩
  ext (q | q)
  · exact congrArg (fun m : Matrix I I E => m q.1 q.2) h
  · exact k q

private theorem good_frames (p c : I) (pc : p ≠ c) (wall : Bool)
    (F : J → GL I E) (h : ∀ j (Z : Matrix I I E), (F j).val * Z * ((F j)⁻¹).val =
      (blockFrame c j).val * Z * ((blockFrame c j)⁻¹).val) :
    Function.Injective (torusTest p c wall F F) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  obtain ⟨mat, read⟩ := (torusTest_eq_zero ..).mp hw
  simp only [h] at mat
  let u (j : J) (i : I) := w (some (j,i))
  have extra : u none = 0 ∨ ∀ i, u (some (some i)) c = 0 := by
    cases wall
    · exact Or.inl (funext fun i => read (.inr i))
    · exact Or.inr fun i => read (.inr i)
  obtain ⟨z,all⟩ := block_test p c pc u (w none) (fun j => read (.inl j)) extra mat
  funext v
  cases v with
  | none => exact z
  | some v => exact congrFun (congrFun all v.1) v.2

/-- For fixed right frames, every evaluated test coordinate has degree
at most one in the entries of the left frames. -/
theorem torus_left_low (p c : I) (wall : Bool) (F : J → GL I E) {X : Type*}
    (T : X → J → GL I E) (w : V → E) (q : R) :
    Low (fun b (r : J × I × I) => (T b r.1).val r.2.1 r.2.2) 1
      (fun b => torusTest p c wall F (T b) w q) := by
  cases q with
  | inr q => exact .const (w (some (reading p c wall q)))
  | inl q =>
    simp only [torusTest, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
      Matrix.add_apply, Matrix.sum_apply]
    refine Low.add (.const _) (Low.sum _ ?_)
    intro j _
    have h : MatLow (fun b (r : J × I × I) => (T b r.1).val r.2.1 r.2.2) 1
        (fun b => (T b j).val) := fun i k => .coord (j,i,k)
    exact ((h.right (diagonal fun i => w (some (j,i)))).right ((F j)⁻¹).val) q.1 q.2

private theorem test_degree (p c : I) (wall : Bool) (l : List J) (x : J → GL I E)
    (S : GL I E) (w : V → E) (q : R) :
    Low (entries paired) (l.length + 1 + (l.length + 1))
      (fun g => torusTest p c wall (effective l g x S) (effective l g x S) w q) := by
  cases q with
  | inr q => exact .const (w (some (reading p c wall q)))
  | inl q =>
    simp only [torusTest, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
      Matrix.add_apply, Matrix.sum_apply]
    refine Low.add (.const _) (Low.sum _ ?_)
    intro j _
    obtain ⟨f,b⟩ := paired_iff.mp (effective_degree l x S j)
    exact ((f.right (diagonal fun i => w (some (j,i)))).mul b) q.1 q.2

/-- Degree sufficient to choose the connectors of the diagonal test in
dimension `n`, including its independent scalar variable. -/
def torusDegree (n : ℕ) := ((n + 2) * n + 1) * (n + 3 + (n + 3))

/-- With distinct indices, a family detecting determinant-one matrices
through `torusDegree` over an algebraically closed field supplies
connectors making the test injective for the given tuple. -/
theorem torus_connectors [IsAlgClosed E] {d : ℕ} {U : Type*} {u : U → GL I E}
    (hit : Detects paired d (fun g : GL I E => g.val.det = 1) u)
    (deg : torusDegree (Fintype.card I) ≤ d)
    (p c : I) (pc : p ≠ c) (wall : Bool) (x : J → GL I E) (S : GL I E) :
    ∃ b : J → U, let F := effective univ.toList (u ∘ b) x S
      Function.Injective (torusTest p c wall F F) := by
  let : Nonempty I := ⟨p⟩
  let l := (univ : Finset J).toList
  obtain ⟨g,det,h⟩ := prescribe x (blockFrame c) S 1 l (nodup_toList _)
  simp only [one_mul, l, mem_toList, mem_univ, forall_const] at h
  exact hit.injective g det
    (fun a => torusTest p c wall (effective l a x S) (effective l a x S))
    (test_degree p c wall l x S) (by simpa [torusDegree, l] using deg)
    (good_frames p c pc wall _ h)

end MetaMathlibExt.SpecialLinearGrowth
