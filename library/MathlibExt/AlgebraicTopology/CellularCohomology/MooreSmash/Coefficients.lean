/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Complex
public import MathlibExt.AlgebraicGeometry.MotivicBocksteinModels
import Mathlib.Tactic

/-!
# The square-modulus coefficient sequence on the Moore cells
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularCohomology.MooreSmash
variable (p n k : ℕ)

abbrev red := (ZMod.castHom (dvd_mul_right p p) (ZMod p)).toAddMonoidHom

open MathlibExt.AlgebraicGeometry.MotivicBocksteinModels (modInjectionAdd)

lemma inc_cast (z : ℤ) : modInjectionAdd p (z : ZMod p) = p • (z : ZMod (p * p)) := by
  rw [modInjectionAdd, ZMod.lift_coe]; exact natCast_zsmul ..

lemma inc_red (z : ZMod (p * p)) : modInjectionAdd p (red p z) = p • z := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  change modInjectionAdd p ((ZMod.castHom (dvd_mul_right p p) (ZMod p)) (a : ZMod (p * p))) = _
  rw [map_intCast, inc_cast]

private lemma inc_injective (hp : 0 < p) : Function.Injective (modInjectionAdd p) := by
  apply (injective_iff_map_eq_zero _).mpr; intro x h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x; rw [inc_cast] at h
  rw [nsmul_eq_mul, ← Int.cast_natCast p, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
  obtain ⟨b, hb⟩ := h; refine ⟨b, mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0) ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using hb

private lemma coeff_exact (z : ZMod (p * p)) : red p z = 0 ↔ ∃ a, modInjectionAdd p a = z := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective z
  change (ZMod.castHom (dvd_mul_right p p) (ZMod p)) (b : ZMod (p * p)) = 0 ↔ _
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨a, rfl⟩; exact ⟨(a : ZMod p), by rw [inc_cast, nsmul_eq_mul, Int.cast_mul]; simp⟩
  · rintro ⟨x, h⟩; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [inc_cast, nsmul_eq_mul, ← Int.cast_natCast p, ← Int.cast_mul] at h
    have e := congrArg (ZMod.castHom (dvd_mul_right p p) (ZMod p)) h
    rw [map_intCast, map_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e.symm

abbrev row : ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) := ShortComplex.mk
  (map p n k (modInjectionAdd p)) (map p n k (red p)) (by
    ext j x t; exact (coeff_exact p _).mpr ⟨x t, rfl⟩)

/-- **The Moore cellular cochains form a short exact square-modulus coefficient sequence.**
For $p>0$, multiplication by $p$ and reduction modulo $p$ give a short exact sequence of
reduced cellular cochain complexes with coefficient groups $\mathbb Z/p$, $\mathbb Z/p^2$
and $\mathbb Z/p$, respectively, in every excess degree and for any number of factors.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310; the coefficient sequence is given on printed p. 303. The
statement for nonprime positive moduli is derived here. -/
theorem row_exact (hp : 0 < p) : (row p n k).ShortExact := by
  apply shortExact_of_degreewise_shortExact; intro j
  refine { exact := ?_, mono_f := (ModuleCat.mono_iff_injective _).mpr ?_,
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr; intro z hz
    have h (t : Face k j) := (coeff_exact p (z t)).mp (congrFun hz t)
    exact ⟨fun t => (h t).choose, funext fun t => (h t).choose_spec⟩
  · intro x y h; exact funext fun t => inc_injective p hp (congrFun h t)
  · intro z; exact ⟨fun t => ((ZMod.castHom_surjective (dvd_mul_right p p)) (z t)).choose,
      funext fun t => ((ZMod.castHom_surjective (dvd_mul_right p p)) (z t)).choose_spec⟩

end CellularCohomology.MooreSmash
