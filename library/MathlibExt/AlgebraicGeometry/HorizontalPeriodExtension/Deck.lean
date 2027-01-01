/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.NilpotentSeries
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Gram

/-!
# The deck transformation in flat coordinates

Comparison passes nilpotence of the deck difference and preservation of the
polarization to the complexification. When the difference has zero `b`th power, the
prescribed series truncated at `b` give a one-parameter group whose time-one map is the
deck transformation.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {b : ℕ} {z : ℂ} {p : ℤ}
local notation "N₀" => truncatedComplexLog C e H b

/-- The same power that kills the rational deck difference kills its complexification. -/
theorem deck_nilpotent (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    (H.complexDeck.toLinearMap - 1) ^ b = 0 := by
  have h (n : ℕ) (v : V) : ((H.complexDeck.toLinearMap - 1) ^ n) (C.comparisonMap v) =
      C.comparisonMap (((H.rationalDeck.toLinearMap - 1) ^ n) v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
      let a := ((H.rationalDeck.toLinearMap - 1) ^ n) v
      exact congrArg (fun u => u - C.comparisonMap a) (H.deck_comparison a)
  ext x
  induction x using C.baseChange.inductionOn with
  | tmul v => simp [h, hT]
  | smul c v ih => rw [map_smul, map_smul, ih]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Under the nilpotence hypothesis the truncated logarithm is killed by
the same power and its truncated exponential at one is the complex deck operator. -/
theorem deck_log (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) :
    N₀ ^ b = 0 ∧ truncatedExp C N₀ b 1 = H.complexDeck.toLinearMap := by
  have h := nilpotent_exp_log (deck_nilpotent H hT)
  dsimp only at h
  rw [add_sub_cancel] at h
  exact h

/-- For a complex endomorphism with zero `b`th power, the exponential truncated at `b` agrees
with `IsNilpotent.exp` by `IsNilpotent.exp_eq_sum`. -/
theorem truncated_exp_eq {N : Module.End ℂ C.complexSpace} (hN : N ^ b = 0) (z : ℂ) :
    truncatedExp C N b z = IsNilpotent.exp (z • N) := by
  have hn : (z • N) ^ b = 0 := by rw [smul_pow, hN, smul_zero]
  rw [IsNilpotent.exp_eq_sum hn, truncatedExp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_pow, ← smul_assoc, Rat.smul_def]
  simp [div_eq_mul_inv, mul_comm]

/-- The truncated exponential of a complex endomorphism killed by its
`b`th power sends addition to multiplication. -/
theorem truncated_exp_add {N : Module.End ℂ C.complexSpace} (hN : N ^ b = 0) (u v : ℂ) :
    truncatedExp C N b (u + v) = truncatedExp C N b u * truncatedExp C N b v := by
  have h (t : ℂ) : IsNilpotent (t • N) := ⟨b, by rw [smul_pow, hN, smul_zero]⟩
  rw [truncated_exp_eq hN, truncated_exp_eq hN, truncated_exp_eq hN, add_smul,
    IsNilpotent.exp_add_of_commute (((Commute.refl N).smul_left u).smul_right v) (h u) (h v)]

private theorem deck_conj (x : C.complexSpace) :
    C.conjugation (H.complexDeck x) = H.complexDeck (C.conjugation x) := by
  induction x using C.baseChange.inductionOn with
  | tmul v => rw [H.deck_comparison, C.rational_fixed, C.rational_fixed, H.deck_comparison]
  | smul c v ih => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, ih]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem deck_pair (x y : C.complexSpace) :
    H.polarization.complexForm (H.complexDeck x) (H.complexDeck y) =
      H.polarization.complexForm x y := by
  induction x using C.baseChange.inductionOn with
  | tmul u =>
    induction y using C.baseChange.inductionOn with
    | tmul v =>
      rw [H.deck_comparison, H.deck_comparison, H.polarization.comparison,
        H.polarization.comparison, H.polarized_deck]
    | smul c v ih => rw [map_smul, map_smul, map_smul, ih]
    | add x y hx hy => simp only [map_add, hx, hy]
  | smul c v ih => simp only [map_smul, LinearMap.smul_apply, ih]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Time `z` of the finite exponential of the prescribed logarithm in the
fixed Euclidean coordinates. -/
def flow (b : ℕ) (z : ℂ) : E →L[ℂ] E :=
  (e.toLinearMap.comp
    ((truncatedExp C (truncatedComplexLog C e H b) b z).comp
      e.symm.toLinearMap)).toContinuousLinearMap

/-- When the deck difference has zero `b`th power, the flow at order `b` is the identity at
time zero. -/
theorem flow_zero (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (x : E) :
    flow H b 0 x = x := by
  change e (truncatedExp C N₀ b 0 (e.symm x)) = x
  rw [truncated_exp_eq (deck_log H hT).1, zero_smul, IsNilpotent.exp_zero]
  exact e.apply_symm_apply x

/-- When the deck difference has zero `b`th power, time addition gives composition for the
flow at order `b`. -/
theorem flow_add (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (u v : ℂ) (x : E) :
    flow H b (u + v) x = flow H b u (flow H b v x) := by
  change e (truncatedExp C N₀ b (u + v) (e.symm x)) =
    e (truncatedExp C N₀ b u (e.symm (e (truncatedExp C N₀ b v (e.symm x)))))
  rw [truncated_exp_add (deck_log H hT).1, e.symm_apply_apply]
  rfl

/-- When the deck difference has zero `b`th power, time one of the flow at order `b`
preserves the flat form. -/
theorem flow_flat (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (x y : E) :
    flatForm H (flow H b 1 x) (flow H b 1 y) = flatForm H x y := by
  have h (x : E) : e.symm (flow H b 1 x) = H.complexDeck (e.symm x) := by
    change e.symm (e (truncatedExp C N₀ b 1 (e.symm x))) = _
    rw [e.symm_apply_apply, (deck_log H hT).2]
    rfl
  change phase w * H.polarization.complexForm (e.symm (flow H b 1 y))
    (C.conjugation (e.symm (flow H b 1 x))) = _
  rw [h, h, deck_conj H, deck_pair H]
  rfl

/-- When the deck difference has zero `b`th power, each time map at order `b` is injective.
-/
theorem flow_injective (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (u : ℂ) :
    Function.Injective (flow H b u) := by
  apply Function.LeftInverse.injective (g := flow H b (-u))
  intro x
  rw [← flow_add H hT, neg_add_cancel, flow_zero H hT]

/-- When the deck difference has zero `b`th power, the time-one map at order `b` takes each
level at positive height onto the corresponding level at the point translated by one. -/
theorem flow_level (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (hz : 0 < z.im) (p : ℤ) :
    level H p (z + 1) = (level H p z).map (flow H b 1).toLinearMap := by
  rw [level, level, H.deck_filtration z hz, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext1 x
  change e (H.complexDeck x) = e (truncatedExp C N₀ b 1 (e.symm (e x)))
  rw [e.symm_apply_apply, (deck_log H hT).2]
  rfl

/-- An injective continuous linear map takes a frame to a frame of the
image space. -/
theorem IsFrame.image {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {k : ℕ} {L : Submodule ℂ F} {s : Fin k → F}
    (hs : IsFrame L s) {f : F →L[ℂ] G} (hf : Function.Injective f) :
    IsFrame (L.map f.toLinearMap) (fun i => f (s i)) := by
  refine ⟨hs.independent.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr hf), ?_⟩
  rw [hs.span, Submodule.map_span, ← Set.range_comp]
  rfl

/-- When the deck difference has zero `b`th power, time one of the flow at order `b`
preserves the flat Gram matrix of every family of vectors. -/
theorem flow_gram (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) {k : ℕ} (s : Fin k → E) :
    gram H (fun i => flow H b 1 (s i)) = gram H s := by
  ext i j
  exact flow_flat H hT _ _

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
