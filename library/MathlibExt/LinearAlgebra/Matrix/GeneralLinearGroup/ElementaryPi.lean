/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Elementary subgroups over finite families of rings

Entrywise evaluation identifies the general linear group over a dependent product with
families of invertible matrices. When the coefficient family is finite, the elementary
subgroup corresponds to the pointwise elementary subgroup: each coordinate word can be
lifted with coefficients supported at that coordinate, and the lifts can be multiplied.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

variable {ι n : Type*} [DecidableEq n] [Fintype n]

section Ambient

variable (R : ι → Type*) [∀ k, Semiring (R k)]

/-- Evaluation of the entries of an invertible matrix over a family of semirings.
The inverse construction assembles both the given matrices and their inverse matrices
entrywise. No finiteness assumption on the coefficient index is needed. -/
def piMulEquiv : GL n (∀ k, R k) ≃* ∀ k, GL n (R k) :=
  (Units.mapEquiv (Matrix.piRingEquiv (n := n) (β := R)).toMulEquiv).trans MulEquiv.piUnits

/-- The `k`-th coordinate of `piMulEquiv R g` is `mapRingHom (Pi.evalRingHom R k) g`,
obtained by evaluating the matrix entries at `k`. -/
@[simp]
lemma piMulEquiv_apply (g : GL n (∀ k, R k)) (k : ι) :
    piMulEquiv R g k = mapRingHom (Pi.evalRingHom R k) g := by
  apply Units.ext
  rfl

/-- The `(i, j)` entry of the value matrix of `(piMulEquiv R).symm g`, evaluated at `k`,
is `(g k).val i j`. -/
@[simp]
lemma piMulEquiv_symm_val_apply (g : ∀ k, GL n (R k)) (i j : n) (k : ι) :
    ((piMulEquiv R).symm g).val i j k = (g k).val i j := rfl

/-- The `(i, j)` entry of the stored inverse matrix of `(piMulEquiv R).symm g`, evaluated
at `k`, is `(g k).inv i j`. -/
@[simp]
lemma piMulEquiv_symm_inv_apply (g : ∀ k, GL n (R k)) (i j : n) (k : ι) :
    ((piMulEquiv R).symm g).inv i j k = (g k).inv i j := rfl

end Ambient

variable {R : ι → Type*} [∀ k, Ring (R k)]

/-- A transvection with a coefficient supported at `k` evaluates to the given
transvection at `k` and to the identity everywhere else. -/
lemma piMulEquiv_elementary_single [DecidableEq ι] (k : ι) (i j : n) (hij : i ≠ j)
    (a : R k) :
    piMulEquiv R (elementary i j hij (Pi.single k a)) =
      Pi.mulSingle k (elementary i j hij a) := by
  funext l
  rw [piMulEquiv_apply, mapRingHom_elementary]
  change elementary i j hij (Pi.single k a l) = _
  by_cases h : l = k
  · subst l
    rw [Pi.single_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h, elementary_zero]

/-- A single-coordinate lift of an elementary matrix family member is elementary
in the product ring. -/
lemma piMulEquiv_symm_mulSingle_mem_elementarySubgroup [DecidableEq ι] (k : ι)
    {g : GL n (R k)} (hg : g ∈ elementarySubgroup n (R k)) :
    (piMulEquiv R).symm (Pi.mulSingle k g) ∈ elementarySubgroup n (∀ l, R l) := by
  let lift := (piMulEquiv (n := n) R).symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun l => GL n (R l)) k)
  have hle : elementarySubgroup n (R k) ≤ (elementarySubgroup n (∀ l, R l)).comap lift := by
    rw [elementarySubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    change (piMulEquiv R).symm (Pi.mulSingle k (elementary i j hij a)) ∈
      elementarySubgroup n (∀ l, R l)
    rw [← piMulEquiv_elementary_single, MulEquiv.symm_apply_apply]
    exact elementary_mem_elementarySubgroup i j hij (Pi.single k a)
  exact hle hg

/-- For a finite coefficient family, the image of the elementary subgroup under
entrywise evaluation is the pointwise family of elementary subgroups. -/
theorem map_piMulEquiv_elementarySubgroup [Finite ι] :
    (elementarySubgroup n (∀ k, R k)).map (piMulEquiv R).toMonoidHom =
      Subgroup.pi Set.univ (fun k => elementarySubgroup n (R k)) := by
  classical
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_pi]
    intro k _
    change piMulEquiv R x k ∈ _
    rw [piMulEquiv_apply]
    exact ElementarySubgroup.mapRingHom_mem (Pi.evalRingHom R k) hx
  · intro hg
    rw [Subgroup.mem_pi] at hg
    let := Fintype.ofFinite ι
    refine ⟨(piMulEquiv R).symm g, ?_, (piMulEquiv R).apply_symm_apply g⟩
    change (piMulEquiv R).symm.toMonoidHom g ∈ elementarySubgroup n (∀ k, R k)
    let f (k : ι) : ∀ l, GL n (R l) := Pi.mulSingle k (g k)
    have hcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute f) :=
      fun i _ j _ _ => Pi.mulSingle_apply_commute g i j
    rw [← (Finset.noncommProd_mulSingle g : Finset.univ.noncommProd f hcomm = g)]
    rw [Finset.map_noncommProd Finset.univ f hcomm (piMulEquiv R).symm.toMonoidHom]
    exact Subgroup.noncommProd_mem _ _ fun k _ =>
      piMulEquiv_symm_mulSingle_mem_elementarySubgroup k (hg k (Set.mem_univ k))

/-- Membership in the elementary subgroup over a finite dependent family of rings
can be checked by evaluating each coordinate. -/
theorem mem_elementarySubgroup_pi_iff [Finite ι] {g : GL n (∀ k, R k)} :
    g ∈ elementarySubgroup n (∀ k, R k) ↔
      ∀ k, mapRingHom (Pi.evalRingHom R k) g ∈ elementarySubgroup n (R k) := by
  constructor
  · intro hg k
    exact ElementarySubgroup.mapRingHom_mem (Pi.evalRingHom R k) hg
  · intro hg
    have h : piMulEquiv R g ∈ Subgroup.pi Set.univ (fun k => elementarySubgroup n (R k)) := by
      rw [Subgroup.mem_pi]
      intro k _
      simpa only [piMulEquiv_apply] using hg k
    rw [← map_piMulEquiv_elementarySubgroup] at h
    obtain ⟨x, hx, he⟩ := h
    exact (piMulEquiv R).injective he ▸ hx

end Matrix.GeneralLinearGroup
