/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.ProjectiveLines
public import MathlibExt.Geometry.MotionIncidences.RestrictionRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Common projective lines of two forms

Each line in a family of size `k` contributes at least `r+1` dimensions to
the simultaneous restriction of forms of degree `r+k-1`. Compare this with
the upper bound coming from the two equations at a sufficiently large degree.
-/

namespace MathlibExt.Geometry.MotionIncidences

attribute [local instance] finite_forms

local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "Binary" => MvPolynomial (Fin 2) ℝ

private noncomputable def restrictAll (S : Finset Line) (m : ℕ) :
    Forms 4 m →ₗ[ℝ] (S → Binary) :=
  LinearMap.pi fun i =>
    (pull (parametrization i.val)).toLinearMap.comp
      (MvPolynomial.homogeneousSubmodule (Fin 4) ℝ m).subtype

private theorem extension (L : Line) :
    ∃ g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ∀ Q : Binary, pull (parametrization L) (pull g Q) = Q := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (coordinates L).symm.toLinearMap
  refine ⟨g, fun Q => MvPolynomial.funext fun x => ?_⟩
  have h : g (parametrization L x) = x :=
    (LinearMap.congr_fun hg (coordinates L x)).trans ((coordinates L).symm_apply_apply x)
  rw [eval_pull, eval_pull, h]

private theorem interpolate (S : Finset Line) (r : ℕ) (F : S → Poly)
    (hf : ∀ i, (F i).IsHomogeneous (S.card - 1))
    (hz : ∀ i j : S, j ≠ i → Contains (F i) j.val) (P : S → Forms 2 r) :
    (fun i : S => pull (parametrization i.val) (F i) * (P i).val) ∈
      LinearMap.range (restrictAll S (S.card - 1 + r)) := by
  classical
  choose g hg using extension
  let Q (i : S) := F i * pull (g i.val) (P i).val
  have hQ : (∑ i : S, Q i).IsHomogeneous (S.card - 1 + r) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      (hf i).mul (homogeneous_pull _ (P i).property)
  refine ⟨⟨_, hQ⟩, ?_⟩
  funext i
  change pull (parametrization i.val) (∑ j : S, Q j) = _
  rw [map_sum, Finset.sum_eq_single i]
  · simp only [Q, map_mul, hg]
  · intro j _ hji
    rw [show Q j = _ from rfl, map_mul, (contains_iff _ _).mp (hz j i hji.symm), zero_mul]
  · simp

private theorem rank_lower (S : Finset Line) (r : ℕ) :
    S.card * (r + 1) ≤ Module.finrank ℝ (LinearMap.range (restrictAll S (S.card - 1 + r))) := by
  choose F hf hn hz using separate_family S
  let T : (S → Forms 2 r) →ₗ[ℝ] LinearMap.range (restrictAll S (S.card - 1 + r)) :=
    { toFun := fun P => ⟨_, interpolate S r F hf hz P⟩
      map_add' := fun P Q => Subtype.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun t P => Subtype.ext (funext fun i => mul_smul_comm _ _ _) }
  have hi : Function.Injective T := by
    intro P Q h
    funext i
    have hne := mt (contains_iff _ _).mpr (hn i)
    exact Subtype.ext (mul_left_cancel₀ hne (congrFun (congrArg Subtype.val h) i))
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at h
  simpa [finrank_forms 1 r] using h

private theorem compare_ranks {a b k : ℕ}
    (h : ∀ r : ℕ, a + b ≤ k - 1 + r → k * (r + 1) ≤ a * b * (k - 1 + r + 2)) :
    k ≤ a * b := by
  by_contra! hn
  let r := a + b + k * k
  have h₁ := h r (by unfold r; omega)
  have h₂ := Nat.mul_le_mul_right (k - 1 + r + 2) (show a * b + 1 ≤ k from hn)
  have he : k * (k - 1 + r + 2) = k * k + k * (r + 1) := by
    rw [show k - 1 + r + 2 = k + (r + 1) by omega, mul_add]
  rw [add_mul, one_mul, he] at h₂
  unfold r at *
  omega

/-- Two relatively prime nonzero real homogeneous forms in four variables of
degrees `a` and `b` vanish together on at most `ab` distinct projective lines. -/
public theorem common_lines {a b : ℕ} {F G : Poly} (hF : F.IsHomogeneous a)
    (hG : G.IsHomogeneous b) (hf : F ≠ 0) (hg : G ≠ 0) (h : IsRelPrime F G)
    (S : Finset Line) (hs : ∀ L ∈ S, Contains F L ∧ Contains G L) : S.card ≤ a * b := by
  apply compare_ranks
  intro r hr
  refine (rank_lower S r).trans (rank_le_of_two_forms _ hF hG hf hg h hr ?_)
  intro P hp
  funext i
  change pull (parametrization i.val) P.val = 0
  obtain ⟨h₁, h₂⟩ := hs i.val i.property
  rcases hp with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · rw [hQ, map_mul, (contains_iff _ _).mp h₁, zero_mul]
  · rw [hQ, map_mul, (contains_iff _ _).mp h₂, zero_mul]

end MathlibExt.Geometry.MotionIncidences
