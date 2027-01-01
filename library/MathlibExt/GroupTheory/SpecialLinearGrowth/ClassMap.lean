/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Shears
import Mathlib.Tactic.Group

/-!
# Linear tests on tuples with a common ordered spectrum

The base slot and each other slot are joined by a connector. At fixed
connectors and outputs, the displacement of the base matrix determines those
of the remaining matrices. Express each difference using the two eigenbases
with the same ordered spectrum. All diagonal entries vanish. In positive
dimension over an algebraically closed field, one can make this linear test
injective at the anchor by choosing the other effective frames to be row
shears of the base frame, up to scalar. A family detecting nonvanishing on the
special linear group through the degree in `class_connectors` supplies a tuple
of connectors with an injective test.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix
open scoped MatrixGroups

variable {E I : Type*} [Field E] [Fintype I] [DecidableEq I]

/-- The connector in the base slot is the identity. -/
def link (g : I → GL I E) : Option I → GL I E
  | none => 1
  | some i => g i

/-- The test takes the diagonal after multiplying a matrix of variations
on the two sides by the indicated factors. The left frame can come from a
second tuple in a fiber. -/
def classTest (x S T : Option I → GL I E) (g : I → GL I E) :
    (I × I → E) →ₗ[E] (Option I × I → E) where
  toFun w p :=
    let W := Matrix.of fun i j => w (i, j)
    let L := (T p.1)⁻¹ * x p.1 * (link g p.1)⁻¹
    let R := link g p.1 * S p.1
    (L.val * W * R.val) p.2 p.2
  map_add' a b := by
    have e : Matrix.of (fun i j => (a+b) (i,j)) =
        Matrix.of (fun i j => a (i,j)) + Matrix.of (fun i j => b (i,j)) := rfl
    ext p
    dsimp only
    rw [e, mul_add, add_mul]
    rfl
  map_smul' c a := by
    have e : Matrix.of (fun i j => (c • a) (i,j)) = c • Matrix.of (fun i j => a (i,j)) := rfl
    ext p
    dsimp only
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private theorem class_low (x S : Option I → GL I E) (w : I × I → E)
    (p : Option I × I) :
    Low (entries paired) 2 (fun g => classTest x S S g w p) := by
  have h : ∀ a, Low (entries paired) 1
      (fun g : I → GL I E => paired (link g p.1) a) := by
    intro a
    rcases p with ⟨_ | i, j⟩
    · exact Low.const (paired (1 : GL I E) a)
    · exact Low.coord (i, a)
  obtain ⟨f, b⟩ := paired_iff.mp h
  let W := Matrix.of fun i j => w (i, j)
  have t := (((b.left (((S p.1)⁻¹ * x p.1).val)).right W).mul (f.right (S p.1).val))
  exact t p.2 p.2

private theorem diagonal_of_test {x S : Option I → GL I E} {v : I → E}
    (frame : ∀ i, Framed (S i) (x i) v) {g : I → GL I E} {w : I × I → E}
    (h : classTest x S S g w = 0) (i : Option I) (j : I) :
    let F := link g i * S i
    let W := Matrix.of fun a b => w (a,b)
    ((F⁻¹).val * W * F.val) j j = 0 := by
  let F := link g i * S i
  let W := Matrix.of fun a b => w (a,b)
  have e : (((S i)⁻¹ * x i * (link g i)⁻¹).val * W * F.val) j j = 0 := congrFun h (i,j)
  have fact : (S i)⁻¹ * x i * (link g i)⁻¹ =
      ((S i)⁻¹ * x i * S i) * F⁻¹ := by unfold F; group
  rw [fact, Units.val_mul, framed_iff.mp (frame i), Matrix.mul_assoc,
    Matrix.mul_assoc, diagonal_mul] at e
  rw [← Matrix.mul_assoc (F⁻¹).val] at e
  exact (mul_eq_zero.mp e).resolve_left ((frame i).ne j)

private theorem class_injective {x S : Option I → GL I E} {v : I → E}
    (frame : ∀ i, Framed (S i) (x i) v) (g : I → GL I E)
    (aligns : ∀ i (W : Matrix I I E), (g i * S (some i)).val * W *
      ((g i * S (some i))⁻¹).val = (S none * shear i).val * W *
        ((S none * shear i)⁻¹).val) :
    Function.Injective (classTest x S S g) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w h
  let W := Matrix.of fun a b => w (a, b)
  let Z := ((S none)⁻¹).val * W * (S none).val
  have zero : Z = 0 := by
    apply shear_test
    · intro i
      simpa only [link, one_mul] using diagonal_of_test frame h none i
    intro i j
    let A := g i * S (some i)
    let B := S none * shear i
    have eq : (A⁻¹).val * W * A.val = (B⁻¹).val * W * B.val := by
      have t : A.val * ((A⁻¹).val * W * A.val) * (A⁻¹).val =
          B.val * ((A⁻¹).val * W * A.val) * (B⁻¹).val := aligns i _
      apply B.isUnit.mul_left_cancel
      apply (B⁻¹).isUnit.mul_right_cancel
      have cancel (U : GL I E) : U.val * ((U⁻¹).val * W * U.val) * (U⁻¹).val = W := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, one_mul,
          Matrix.mul_assoc, Units.mul_inv, mul_one]
      rw [← t, cancel, cancel]
    have diag : ((A⁻¹).val * W * A.val) j j = 0 := diagonal_of_test frame h (some i) j
    rw [eq] at diag
    simpa only [B, Z, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] using diag
  have e : W = 0 := by
    apply (S none).isUnit.mul_right_cancel
    apply ((S none)⁻¹).isUnit.mul_left_cancel
    simpa only [Z, mul_zero, zero_mul, Matrix.mul_assoc] using zero
  exact funext fun ⟨i,j⟩ => congrArg (fun M : Matrix I I E => M i j) e

/-- For a tuple with eigenframes and one ordered spectrum over an algebraically
closed field of positive dimension, a family detecting nonvanishing on
determinant-one matrices in paired entries through twice the number of matrix
entries supplies connectors for which the test at this tuple is injective. -/
theorem class_connectors [IsAlgClosed E] [Nonempty I] {d : ℕ} {U : Type*} {u : U → GL I E}
    (hit : Detects paired d (fun g : GL I E => g.val.det = 1) u)
    (deg : (Fintype.card I * Fintype.card I) * 2 ≤ d)
    {x S : Option I → GL I E} {v : I → E} (frame : ∀ i, Framed (S i) (x i) v) :
    ∃ b : I → U, Function.Injective (classTest x S S (u ∘ b)) := by
  choose g det hg using fun i => align 1 (S (some i)) (S none * shear i)
  simp only [one_mul] at hg
  exact hit.injective g det (classTest x S S) (class_low x S)
    (by rwa [Fintype.card_prod]) (class_injective frame g hg)

end MetaMathlibExt.SpecialLinearGrowth
