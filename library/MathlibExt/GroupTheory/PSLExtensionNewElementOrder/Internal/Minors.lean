/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PrincipalMinorCube
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Interpolation

/-!
# Trailing principal minors

Trailing principal minors of right translates are polynomial functions on the unitriangular group,
and a simple root changes at most one of them, affinely (`tail_step`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

open Polynomial Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Finite products of polynomial functions of the matrix entries are polynomial. -/
lemma Regular.prod {α : Type} (s : Finset α) (f : α → upper n K → K)
    (h : ∀ i ∈ s, Regular (f i)) : Regular (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .const 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Powers of polynomial functions of the matrix entries are polynomial. -/
lemma Regular.pow {f : upper n K → K} (hf : Regular f) (m : ℕ) : Regular (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact .const 1
  | succ m ih => rw [pow_succ]; exact ih.mul hf

/-- The principal minor on the interval from `i` to the last coordinate. -/
noncomputable abbrev tailDet (i : Fin n) (A : Matrix (Fin n) (Fin n) K) :=
  PrincipalMinorCube.minor A (Finset.Ici i)

/-- Compute the trailing minor at `i` using the subtype of indices at least `i`. -/
lemma tailDet_eq (i : Fin n) (A : Matrix (Fin n) (Fin n) K) :
    tailDet i A = (A.submatrix (fun j : Set.Ici i => j.val) (fun j : Set.Ici i => j.val)).det := by
  let e : Set.Ici i ≃ ↥(Finset.Ici i) := Equiv.subtypeEquivRight fun _ => by simp
  rw [tailDet, PrincipalMinorCube.minor, ← det_submatrix_equiv_self e]
  rfl

/-- Trailing minors of `A * g` are polynomial in the unitriangular matrix `g`. -/
lemma regular_tail (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    Regular (fun g : upper n K => tailDet i (A * g.val)) := by
  have hentry (a b : Fin n) : Regular (fun g : upper n K => (A * g.val) a b) := by
    have he : (fun g : upper n K => (A * g.val) a b) =
        ∑ k : Fin n, (fun _ => A a k) * (fun g : upper n K => g.val k b) := by
      funext g; simp [Matrix.mul_apply]
    rw [he]; exact Regular.sum _ _ fun _ _ => .mul (.const _) (.entry _ _)
  let f (σ : Equiv.Perm (Set.Ici i)) (k : Set.Ici i) (g : upper n K) := (A * g.val) (σ k) k
  have hprod (σ : Equiv.Perm (Set.Ici i)) : Regular (∏ k, f σ k) :=
    Regular.prod _ _ fun k _ => hentry _ _
  let c (σ : Equiv.Perm (Set.Ici i)) : K := ((Equiv.Perm.sign σ : ℤ) : K)
  have he : (fun g : upper n K => tailDet i (A * g.val)) =
      ∑ σ : Equiv.Perm (Set.Ici i), (fun _ => c σ) * (∏ k, f σ k) := by
    funext g; simp only [tailDet_eq, det_apply', Pi.mul_apply, Finset.sum_apply, Finset.prod_apply,
      submatrix_apply, f, c]
  rw [he]
  exact Regular.sum _ _ fun σ _ => .mul (.const _) (hprod σ)

/-- A simple root affects at most one trailing minor and there only affinely. -/
lemma tail_step (A : Matrix (Fin n) (Fin n) K) (r : Root n) (hr : adjacent r) :
    ∃ b : K, ∀ t i, tailDet i (A * (elt r t).val) =
      tailDet i A + t * (if i = r.1.2 then b else 0) := by
  let x := r.1.1
  let y := r.1.2
  let B (i : Fin n) := A.submatrix (fun j : Set.Ici i => j.val) (fun j : Set.Ici i => j.val)
  let w (i : Fin n) (j : Set.Ici i) := A j.val x
  have hcol (i : Fin n) (h : i ≤ y) (t : K) :
      tailDet i (A * (elt r t).val) = tailDet i A +
        t * ((B i).updateCol ⟨y,h⟩ (w i)).det := by
    let j : Set.Ici i := ⟨y,h⟩
    have he : (A * (elt r t).val).submatrix (fun k : Set.Ici i => k.val)
        (fun k : Set.Ici i => k.val) = (B i).updateCol j ((fun k => B i k j) + t • w i) := by
      ext k l
      change (A * transvection x y t) k.val l.val = _
      by_cases hl : l = j
      · subst l; rw [Matrix.updateCol_self]
        change (A * transvection x y t) k.val y = A k.val y + t * A k.val x
        exact Matrix.mul_transvection_apply_same _ _ _ _ _
      rw [Matrix.updateCol_ne hl, Matrix.mul_transvection_apply_of_ne x y k.val l.val
        (fun he => hl (Subtype.ext he))]
      rfl
    simp only [tailDet_eq]
    rw [he, det_updateCol_add, det_updateCol_smul, Matrix.updateCol_eq_self]
  refine ⟨((B y).updateCol ⟨y,Set.mem_Ici.mpr le_rfl⟩ (w y)).det, ?_⟩
  intro t i
  change _ = _ + t * (if i = y then _ else _)
  rcases lt_trichotomy i y with h | h | h
  · have hi : i ≤ x := by change y.val = x.val + 1 at hr; omega
    have hxy : x < y := r.2
    have hz : ((B i).updateCol ⟨y,h.le⟩ (w i)).det = 0 := by
      exact Matrix.det_updateCol_eq_zero (M := B i) (i := (⟨x,hi⟩ : Set.Ici i))
        (j := (⟨y,h.le⟩ : Set.Ici i)) (fun he => hxy.ne (congrArg Subtype.val he))
    rw [hcol i h.le, hz, ite_eq_right h.ne]
  · subst i; rw [hcol y le_rfl, ite_eq_left rfl]
  rw [ite_eq_right h.ne', mul_zero, add_zero]
  simp only [tailDet_eq]
  apply congrArg Matrix.det
  ext k l
  exact Matrix.mul_transvection_apply_of_ne x y k.val l.val
    (ne_of_gt (h.trans_le l.property)) t A

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet
