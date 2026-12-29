/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The double cover of the four-point permutation group over the field of three elements

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter V, p. 222.
-/

namespace Matrix.GeneralLinearGroup
open Matrix Equiv
open scoped MatrixGroups
private abbrev k := ZMod 3
private abbrev V := Fin 2 → k
private abbrev M := Matrix (Fin 2) (Fin 2) k
private abbrev G := GL (Fin 2) k
private def v : Fin 4 → V := ![![1,0],![1,1],![1,2],![0,1]]
private def index (x : V) : Fin 4 :=
  if x 0 = 0 then 3 else if x 1 = 0 then 0 else if x 1 = x 0 then 1 else 2
private def move (A : M) (i : Fin 4) := index (A *ᵥ v i)
private lemma scaleIndex : ∀ (a : k) (x : V), a ≠ 0 → index (a • x) = index x := by decide +kernel
private lemma represents : ∀ (A : M) (i : Fin 4), A.det ≠ 0 →
    ∃ c : k, c ≠ 0 ∧ A *ᵥ v i = c • v (move A i) := by decide +kernel
private lemma mulMove (A B : G) (i : Fin 4) : move (A*B).val i = move A.val (move B.val i) := by
  obtain ⟨c,hc,h⟩ := represents B.val i B.det_ne_zero
  change index ((A.val * B.val) *ᵥ v i) = _
  rw [←mulVec_mulVec,h,mulVec_smul,scaleIndex c _ hc]; rfl
private lemma oneMove : ∀ i, move (1 : M) i = i := by decide +kernel
private def act : G →* Perm (Fin 4) where
  toFun A := {
    toFun := move A.val
    invFun := move A⁻¹.val
    left_inv := fun i => by rw [←mulMove,inv_mul_cancel]; exact oneMove i
    right_inv := fun i => by rw [←mulMove,mul_inv_cancel]; exact oneMove i }
  map_one' := Perm.ext oneMove
  map_mul' A B := Perm.ext (mulMove A B)

private lemma lifting : ∀ τ : Perm (Fin 4), ∃ A : M, A.det ≠ 0 ∧ ∀ i, move A i = τ i := by
  decide +kernel
private lemma scalarTest : ∀ A : M, A.det ≠ 0 → ((∀ i, move A i = i) ↔ A = 1 ∨ A = -1) := by
  decide +kernel
private lemma liftSquare : ∀ A : M, A.det ≠ 0 → (∀ i, move A i ≠ i) →
    (∀ i, move A (move A i) = i) → A*A = -1 := by decide +kernel

/-- **The action on the four lines over the field of three elements is a nonsplit double cover.**
The kernel is the two scalar matrices. Every lift of a fixed-point-free involution squares
to minus the identity and has order four.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, Chapter V, after Theorem 8.6, p. 222. The lift-order test and nonsplitting are
derived from the stated projective action. -/
public theorem gl_two_three_projective_double_cover_nonsplit :
    let k := ZMod 3; let G := GL (Fin 2) k
    ∃ (v : Fin 4 → Fin 2 → k) (π : G →* Perm (Fin 4)),
      (∀ x : Fin 2 → k, x ≠ 0 → ∃! i, ∃ c : k, c ≠ 0 ∧ x = c • v i) ∧
      (∀ A i, ∃ c : k, c ≠ 0 ∧ A.val *ᵥ v i = c • v (π A i)) ∧
      Function.Surjective π ∧ (∀ A, π A = 1 ↔ A = 1 ∨ A = -1) ∧
      Nonempty ((G ⧸ π.ker) ≃* Perm (Fin 4)) ∧
      (∀ A, (∀ i, π A i ≠ i) → π A ^ 2 = 1 → A ^ 2 = -1 ∧ orderOf A = 4) ∧
      ¬ ∃ s : Perm (Fin 4) →* G, π.comp s = MonoidHom.id _ := by
  intro k G
  have sur : Function.Surjective act := by
    intro τ; obtain ⟨A,h,hA⟩ := lifting τ
    exact ⟨mkOfDetNeZero A h,Perm.ext hA⟩
  have sq (A : G) (hf : ∀ i, act A i ≠ i) (hi : act A ^ 2 = 1) : A ^ 2 = -1 := by
    apply Units.ext
    rw [pow_two]; exact liftSquare A.val A.det_ne_zero hf (fun i => DFunLike.congr_fun hi i)
  have negId : (-1 : G) ≠ 1 := by
    intro e; have := congrArg (fun A : G => A.val 0 0) e
    exact (by decide : (-1 : M) 0 0 ≠ (1 : M) 0 0) this
  refine ⟨v,act,by unfold ExistsUnique; decide +kernel,fun A i => represents A.val i A.det_ne_zero,
    sur,?_,
    ⟨QuotientGroup.quotientKerEquivOfSurjective act sur⟩,?_,?_⟩
  · intro A; rw [Perm.ext_iff]
    change (∀ i, move A.val i = i) ↔ _
    rw [scalarTest A.val A.det_ne_zero]
    exact or_congr ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
      ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
  · intro A h j; have H := sq A h j; refine ⟨H,?_⟩
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · simpa only [pow_one,H] using negId
    · change A^(2*2)=1; rw [pow_mul,H]; simp
  · rintro ⟨s,hs⟩; let t : Perm (Fin 4) := swap 0 1 * swap 2 3
    have e : act (s t) = t := DFunLike.congr_fun hs t
    have h : t^2=1 := by dsimp [t]; decide +kernel
    have H := sq (s t) (by rw [e]; dsimp [t]; decide +kernel) (by rw [e,h])
    rw [←map_pow,h,map_one] at H; exact negId H.symm

end Matrix.GeneralLinearGroup
