/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Boundary
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryEmbedding
public import MathlibExt.Topology.Category.TopCat.NeighborhoodDeformation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.Lattice

/-!
# A neighborhood deformation of the boundary of a simplex

The realization of the boundary inclusion `∂Δ[n] ⟶ Δ[n]` has a neighborhood deformation. Its height
function is a multiple of the smallest barycentric coordinate, and its deformation moves the points
near the boundary away from the barycenter, along straight lines, until they reach the boundary.
-/

public noncomputable section

universe u

open CategoryTheory Simplicial Topology Convexity
open scoped unitInterval

namespace SSet

namespace BoundaryDeformation

variable {n : ℕ}

private abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- The smallest barycentric coordinate. -/
private def low (x : Simplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => x.weights i

private theorem low_le (x : Simplex n) (i : Fin (n + 1)) : low x ≤ x.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem exists_eq_low (x : Simplex n) : ∃ i, x.weights i = low x := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (Finset.univ_nonempty (α := Fin (n + 1))) fun i => x.weights i
  exact ⟨i, h.symm⟩

private theorem low_nonneg (x : Simplex n) : 0 ≤ low x := by
  obtain ⟨i, h⟩ := exists_eq_low x
  exact h ▸ x.weights_nonneg i

private theorem mul_low_le_one (x : Simplex n) : (n + 1 : ℝ) * low x ≤ 1 := by
  have h := Finset.card_nsmul_le_sum Finset.univ (fun i => x.weights i) (low x)
    fun i _ => low_le x i
  rw [StdSimplex.total_of_fintype, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact_mod_cast h

private theorem continuous_low : Continuous (low (n := n)) :=
  Continuous.finset_inf'_apply _ fun i _ => StdSimplex.continuous_weights_apply ℝ i

/-- The factor by which the deformation divides the vector from the barycenter to `x`. -/
private def scale (x : Simplex n) (t : I) : ℝ := max (1 - t / 2) (1 - (n + 1) * low x)

private theorem scale_pos (x : Simplex n) (t : I) : 0 < scale x t :=
  lt_max_of_lt_left (by linarith [t.2.2])

private theorem scale_le_one (x : Simplex n) (t : I) : scale x t ≤ 1 :=
  max_le (by linarith [t.2.1]) (by nlinarith [low_nonneg x, (n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- The barycentric coordinates of the deformation of `x` at time `t`. -/
private def value (x : Simplex n) (t : I) (i : Fin (n + 1)) : ℝ :=
  1 / (n + 1) + (x.weights i - 1 / (n + 1)) / scale x t

private theorem value_nonneg (x : Simplex n) (t : I) (i : Fin (n + 1)) : 0 ≤ value x t i := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := scale_pos x t
  have h₁ : 1 - (n + 1) * low x ≤ scale x t := le_max_right _ _
  have h₂ := low_le x i
  have hc : 1 / (n + 1 : ℝ) * (n + 1) = 1 := one_div_mul_cancel hn.ne'
  have h₃ : -(1 / (n + 1 : ℝ)) ≤ (x.weights i - 1 / (n + 1)) / scale x t := by
    rw [le_div_iff₀ h]
    have := mul_le_mul_of_nonneg_left h₁ (one_div_pos.2 hn).le
    rw [mul_sub, ← mul_assoc, hc, one_mul, mul_one] at this
    linarith
  unfold value; linarith

private theorem sum_value (x : Simplex n) (t : I) : ∑ i, value x t i = 1 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  unfold value
  have h : ∑ _i : Fin (n + 1), 1 / (n + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel hn
  have h' : ∑ i, (x.weights i - 1 / (n + 1 : ℝ)) / scale x t = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, StdSimplex.total_of_fintype, h, sub_self,
      zero_div]
  rw [Finset.sum_add_distrib, h, h', add_zero]

/-- The deformation of `x` at time `t`. -/
private def push (x : Simplex n) (t : I) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm (value x t)
  nonneg i := by simpa using value_nonneg x t i
  total := by simpa [Finsupp.sum_fintype] using sum_value x t

private theorem push_weights (x : Simplex n) (t : I) (i : Fin (n + 1)) :
    (push x t).weights i = value x t i := rfl

private theorem continuous_push : Continuous fun p : Simplex n × I => push p.1 p.2 := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff, continuous_pi_iff]
  intro i
  change Continuous fun p : Simplex n × I => value p.1 p.2 i
  unfold value scale
  have h₁ : Continuous fun p : Simplex n × I => p.1.weights i :=
    (StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst
  have h₂ : Continuous fun p : Simplex n × I => low p.1 := continuous_low.comp continuous_fst
  refine continuous_const.add ((h₁.sub continuous_const).div (by fun_prop) fun p => ?_)
  exact (scale_pos p.1 p.2).ne'

private theorem push_zero (x : Simplex n) : push x 0 = x := by
  refine StdSimplex.ext (Finsupp.ext fun i => ?_)
  rw [push_weights]
  have : scale x 0 = 1 := by
    refine le_antisymm (scale_le_one x 0) ((le_of_eq ?_).trans (le_max_left _ _))
    simp
  rw [value, this, div_one, add_sub_cancel]

private theorem push_of_low_eq_zero (x : Simplex n) (hx : low x = 0) (t : I) : push x t = x := by
  refine StdSimplex.ext (Finsupp.ext fun i => ?_)
  rw [push_weights]
  have : scale x t = 1 := by
    refine le_antisymm (scale_le_one x t) ((le_of_eq ?_).trans (le_max_right _ _))
    rw [hx, mul_zero, sub_zero]
  rw [value, this, div_one, add_sub_cancel]

private theorem low_push_le (x : Simplex n) (t : I) : low (push x t) ≤ low x := by
  obtain ⟨i, hi⟩ := exists_eq_low x
  refine (low_le _ i).trans ?_
  rw [push_weights, value, hi]
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h₁ : low x - 1 / (n + 1) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hn, mul_comm]; exact mul_low_le_one x
  have h₂ : (low x - 1 / (n + 1)) / scale x t ≤ low x - 1 / (n + 1) := by
    rw [div_le_iff₀ (scale_pos x t)]
    nlinarith [scale_le_one x t]
  linarith

private theorem low_push_one (x : Simplex n) (hx : 2 * ((n + 1) * low x) < 1) :
    low (push x 1) = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_low x
  refine le_antisymm ((low_le _ i).trans (le_of_eq ?_)) (low_nonneg _)
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h : scale x 1 = 1 - (n + 1) * low x := by
    refine max_eq_right ?_
    have : ((1 : I) : ℝ) = 1 := rfl
    rw [this]; linarith
  have h' : 1 - (n + 1) * low x ≠ 0 := by linarith
  rw [push_weights, value, hi, h]
  field_simp
  ring

/-- The points of the realization in barycentric coordinates. -/
private def e (n : ℕ) : |(Δ[n] : SSet.{u})| ≃ₜ Simplex n := ⦋n⦌.toTopHomeo

private theorem continuous_height :
    Continuous fun x : |(Δ[n] : SSet.{u})| => 2 * ((n + 1 : ℝ) * low (e n x)) :=
  ((continuous_low.comp (e n).continuous).const_mul (n + 1 : ℝ)).const_mul 2

private theorem continuous_path {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ Simplex n) :
    Continuous fun p : X × I => φ.symm (push (φ p.1) p.2) := by
  have h : Continuous fun p : X × I => (φ p.1, p.2) :=
    (φ.continuous.comp continuous_fst).prodMk continuous_snd
  exact φ.symm.continuous.comp (Continuous.comp (g := fun p : Simplex n × I => push p.1 p.2)
    (f := fun p : X × I => (φ p.1, p.2)) continuous_push h)

private theorem low_eq_zero_iff (x : |(Δ[n] : SSet.{u})|) :
    low (e n x) = 0 ↔ x ∈ Set.range (SSet.toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_low (e n x)
    have := mem_realizedBoundary_of_zeroCoord.{u} n (e n x) i (hi.trans h)
    rwa [show (⦋n⦌.toTopHomeo).symm (e n x) = x from ⦋n⦌.toTopHomeo.symm_apply_apply x] at this
  · rintro ⟨y, rfl⟩
    cases n with
    | zero => exact isEmptyElim y
    | succ n =>
      obtain ⟨i, y, rfl⟩ := exists_toTop_map_boundaryι_eq y
      refine le_antisymm ((low_le _ i).trans (le_of_eq ?_)) (low_nonneg _)
      have : SSet.toTop.map ∂Δ[n + 1].ι (SSet.toTop.map (boundary.ι i) y) =
          SSet.toTop.map (stdSimplex.δ i) y := by
        rw [← boundary.ι_ι, Functor.map_comp]; rfl
      rw [this]
      exact (barycentricCoord_apply _ i).symm.trans (barycentricCoord_δ_self i y)

end BoundaryDeformation

open BoundaryDeformation in
/-- **A neighborhood deformation of the boundary of a simplex.** The height is a multiple of the
smallest barycentric coordinate and the deformation is radial from the barycenter. -/
def boundaryDeformation (n : ℕ) :
    TopCat.NeighborhoodDeformation (SSet.toTop.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) where
  height := ⟨fun x => 2 * ((n + 1 : ℝ) * low (e n x)), continuous_height⟩
  path := ContinuousMap.curry ⟨fun p => (e n).symm (push (e n p.1) p.2), continuous_path (e n)⟩
  height_eq_zero_iff x := by
    rw [← low_eq_zero_iff]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    change 2 * ((n + 1) * low (e n x)) = 0 ↔ _
    simp [hn]
  path_zero x := by
    change (e n).symm (push (e n x) 0) = x
    rw [push_zero, Homeomorph.symm_apply_apply]
  path_base y t := by
    change (e n).symm (push (e n _) t) = _
    rw [push_of_low_eq_zero _ ((low_eq_zero_iff _).2 ⟨y, rfl⟩), Homeomorph.symm_apply_apply]
  height_path x t h := by
    change 2 * ((n + 1) * low (e n ((e n).symm (push (e n x) t)))) < 1
    rw [Homeomorph.apply_symm_apply]
    refine lt_of_le_of_lt ?_ h
    have hn : (0 : ℝ) < n + 1 := by positivity
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (low_push_le _ t) hn.le) two_pos.le
  path_one x h := by
    rw [← low_eq_zero_iff]
    change low (e n ((e n).symm (push (e n x) 1))) = 0
    rw [Homeomorph.apply_symm_apply]
    exact low_push_one _ h

end SSet
