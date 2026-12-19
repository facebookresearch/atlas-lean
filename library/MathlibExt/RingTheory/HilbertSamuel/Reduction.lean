/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HilbertSamuel.Function
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import MathlibExt.RingTheory.Length.FiniteColength

/-!
# Colength growth and reductions of the maximal ideal

We count generators by interpolating on finite grids in the residue field. If none of the
linear changes of generators allows us to drop a generator, products of linear forms separate
the grid points in each sufficiently high power. This gives a lower bound on colengths which
contradicts the upper bound obtained from a system of parameters.
-/

open Order IsLocalRing

namespace Ideal

variable {R : Type*} [CommRing R]

/-- The Hilbert–Samuel sum counts the length of the quotient by the corresponding power. -/
public theorem hilbertSamuelFunction_cast_eq_coheight [IsNoetherianRing R] (I : Ideal R)
    [IsArtinianRing (R ⧸ I)] (n : ℕ) :
    (I.hilbertSamuelFunction R n : ℕ∞) = coheight (I ^ n) := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    rw [hilbertSamuelFunction_succ, Nat.cast_add, ih, associatedGradedModuleLengthFunction_cast,
      ← Module.length_eq_of_surjective (S := R) (R := R ⧸ I) Ideal.Quotient.mk_surjective,
      ← Module.length_quotient, ← Module.length_quotient,
      Submodule.length_quotient_eq_add_of_le (I ^ (n + 1)) (I ^ n)
        (Ideal.pow_le_pow_right (Nat.le_succ n)), add_comm]
    let L (J : Ideal R) := Module.length R (J ⧸ I • (⊤ : Submodule R J))
    change L (I ^ n • (⊤ : Ideal R)) + _ = _
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    apply congrArg (· + Module.length R (R ⧸ I ^ n))
    apply LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ ?_)
    ext x
    rw [Submodule.mem_smul_top_iff, Submodule.mem_comap, Submodule.subtype_apply,
      Ideal.smul_eq_mul, pow_succ']

private lemma coheight_le_add {A B : Ideal R} (x : R) (hx : ∀ y ∈ B, y * x ∈ A) :
    coheight A ≤ coheight B + coheight (A ⊔ span {x}) := by
  let C := A ⊔ span {x}
  let f : R →ₗ[R] C := (LinearMap.mulRight R x).codRestrict C fun y =>
    show y * x ∈ C from (le_sup_right : span {x} ≤ C) (mem_span_singleton'.mpr ⟨y, rfl⟩)
  let g := B.mapQ (Submodule.comap C.subtype A) f (show B ≤ _ from fun y hy => hx y hy)
  rw [← Module.length_quotient, ← Module.length_quotient, ← Module.length_quotient,
    Submodule.length_quotient_eq_add_of_le A C le_sup_left]
  refine add_le_add ?_ le_rfl
  apply Module.length_le_of_surjective g
  intro z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.2
  obtain ⟨y, rfl⟩ := mem_span_singleton'.mp hb
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  change Submodule.Quotient.mk (f y) = Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  change y * x - z.val ∈ A
  rw [← hab, sub_add_cancel_right]
  exact A.neg_mem ha

private lemma pow_le_span_sup (A B : Ideal R) (n : ℕ) : (A ⊔ B) ^ (n + 1) ≤ A ⊔ B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ (a := B) (n := n + 1)]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup (B ^ (n + 1))]
    exact sup_le (Ideal.mul_le_left.trans le_sup_left)
      (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)

/-- Pascal's recurrence bounds the colength of a power of an `r`-generated ideal `I`,
including after adding a fixed ideal `B`. -/
public theorem coheight_sup_pow_le_choose {r : ℕ} (x : Fin r → R) (B : Ideal R) (n : ℕ) :
    coheight (B ⊔ span (Set.range x) ^ (n + 1)) ≤
      ((n + r).choose r : ℕ∞) * coheight (B ⊔ span (Set.range x)) := by
  induction r generalizing B n with
  | zero => simp
  | succ r ih =>
    let A := span {x 0}
    let D := span (Set.range (Fin.tail x))
    have he : span (Set.range x) = A ⊔ D := by
      conv => lhs; rw [← Fin.cons_self_tail x, Fin.range_cons, Ideal.span_insert]
    rw [he]
    induction n with
    | zero => simp
    | succ n hn =>
      have hx : ∀ y ∈ B ⊔ (A ⊔ D) ^ (n + 1), y * x 0 ∈ B ⊔ (A ⊔ D) ^ (n + 1 + 1) := by
        intro y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        rw [add_mul, pow_succ]
        exact Submodule.add_mem_sup (B.mul_mem_right _ ha)
          (Ideal.mul_mem_mul hb ((le_sup_left : A ≤ A ⊔ D) (mem_span_singleton_self _)))
      refine (coheight_le_add _ hx).trans ?_
      rw [show n + 1 + (r + 1) = (n + (r + 1)).succ by omega, Nat.choose_succ_succ,
        Nat.cast_add, add_mul, add_comm (↑(_ : ℕ) * _ : ℕ∞)]
      refine add_le_add hn ?_
      have h := ih (Fin.tail x) (B ⊔ A) (n + 1)
      rw [sup_assoc (a := B) (b := A) (c := D), show n + 1 + r = n + (r + 1) by omega] at h
      refine le_trans (coheight_anti ?_) h
      rw [sup_right_comm B _ (span {x 0})]
      exact sup_le_sup_left (pow_le_pow_left' le_sup_right _) _

end Ideal
