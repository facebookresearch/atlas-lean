/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Crossings
public import Mathlib.Algebra.Polynomial.Roots
import MathlibExt.RingTheory.MvPolynomial.HomogeneousLineRestriction
import Mathlib.Algebra.CharZero.Infinite

/-!
# Restriction to the affine chart of a line

A line meeting the chart admits a single real parameter there. If a
homogeneous form vanishes throughout the chart on the line, scaling
and a univariate polynomial identity give vanishing on the whole two-space.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {F : Poly} {d : ℕ} {L : Line} {u : V}

/-- On a parametrized line over a field, if a homogeneous form of degree
`d` in four variables is nonzero at one parameter, its zero parameters
lie in a finite set of size at most `d`. This applies
`MvPolynomial.IsHomogeneous.exists_polynomial_eval_line`. -/
public theorem affine_roots {K : Type} [Field K] {G : MvPolynomial (Fin 4) K}
    (hG : G.IsHomogeneous d) (a b : Fin 4 → K)
    (hn : ¬∀ t : K, MvPolynomial.eval (a + t • b) G = 0) :
    ∃ R : Finset K, R.card ≤ d ∧ ∀ t : K, MvPolynomial.eval (a + t • b) G = 0 → t ∈ R := by
  classical
  obtain ⟨P, hd, he, _⟩ := hG.exists_polynomial_eval_line G d a b
  have hp (t : K) : P.eval t = MvPolynomial.eval (a + t • b) G := by
    rw [he, show (fun i => a i + b i * t) = a + t • b by
      funext i; simp [mul_comm]]
  have hp' : P ≠ 0 := fun h => hn fun t => (hp t).symm.trans (by rw [h, Polynomial.eval_zero])
  exact ⟨P.roots.toFinset, P.roots.toFinset_card_le.trans (P.card_roots'.trans hd),
    fun t ht => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp').mpr ((hp t).trans ht))⟩

/-- For an affine vector `u` on `L`, there exists a vector `v` on `L`
with last coordinate zero such that every affine vector on `L` has
the form `u + t • v` for some real `t`. -/
public theorem chart (hu : u ∈ L.val) (hu₃ : u 3 = 1) :
    ∃ v ∈ L.val, v 3 = 0 ∧ ∀ x ∈ L.val, x 3 = 1 → ∃ t : ℝ, u + t • v = x := by
  let W := L.val ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
  have hw : Module.finrank ℝ W ≤ 1 := by
    by_contra! h
    have e : W = L.val := Submodule.eq_of_le_of_finrank_le inf_le_left
      (by rw [L.property]; omega)
    have hz : u 3 = 0 := (show u ∈ W from e.symm ▸ hu).2
    exact one_ne_zero (hu₃.symm.trans hz)
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hw
  refine ⟨v, v.property.1, v.property.2, ?_⟩
  intro x hx hx₃
  have hx' : x - u ∈ W := ⟨L.val.sub_mem hx hu, show (x - u) 3 = 0 by simp [hu₃, hx₃]⟩
  obtain ⟨t, ht⟩ := hv ⟨x - u, hx'⟩
  exact ⟨t, by rw [show t • v.val = x - u from congrArg Subtype.val ht, add_sub_cancel]⟩

/-- On any subspace containing an affine vector, vanishing of a homogeneous
form at every affine vector implies vanishing on the whole subspace. -/
public theorem contains_of_chart {W : Submodule ℝ V} (hF : F.IsHomogeneous d)
    (hu : u ∈ W) (hu₃ : u 3 = 1)
    (h : ∀ x ∈ W, x 3 = 1 → MvPolynomial.eval x F = 0) :
    ∀ x ∈ W, MvPolynomial.eval x F = 0 := by
  intro x hx
  obtain ⟨P, _, hp, _⟩ := hF.exists_polynomial_eval_line F d x u
  have he : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (-x 3))).mono
    intro t ht
    have h₃ : (x + t • u) 3 ≠ 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu₃, mul_one]
      exact fun e => ht.2 (eq_neg_of_add_eq_zero_right e)
    have hz := h _ (W.smul_mem ((x + t • u) 3)⁻¹
      (W.add_mem hx (W.smul_mem t hu))) (by
        rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h₃])
    rw [hF.eval_smul] at hz
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [hp, Polynomial.eval_zero, show (fun i => x i + u i * t) = x + t • u by
      funext i; simp [mul_comm]]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (inv_ne_zero h₃))
  have h0 := hp 0
  rw [he, Polynomial.eval_zero] at h0
  simpa using h0.symm

end MathlibExt.Geometry.MotionIncidences
