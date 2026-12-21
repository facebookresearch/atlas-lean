/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BinaryReedSolomonImage
import Mathlib.Tactic

open Cslib.CodingTheory Cslib.CodingTheory.BinaryReedSolomon Module Finset Polynomial

namespace CSLibExtTest.Coding.BinaryReedSolomonImage

private abbrev B := ZMod 2
private abbrev K := GaloisField 2 2

private lemma bits (b : Basis (Fin 2) B K) (u : Fin 4 → K) :
    hammingNorm (expandWord b.equivFun u) = ∑ i, hammingNorm (b.equivFun (u i)) := by
  have hz : expandWord b.equivFun (0 : Fin 4 → K) = 0 := by funext x; simp [expandWord]
  simpa only [hz, hammingDist_zero_right, Pi.zero_apply, map_zero] using
    distance_sum b.equivFun u (0 : Fin 4 → K)

/-- **The binary image of the four-point affine evaluation code.** Over the four-element
field, evaluate all polynomials of degree below two at all four symbols, in any order, and
use any binary basis of size two. The binary image has length eight, dimension four and
minimum distance four, strictly larger than the symbol distance three.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.1, p. 195; the exercise asks for a binary RS distance lower bound. Here the
four-point affine code over the field of order four gives a binary [8,4,4] example for every
basis, strictly exceeding its symbol distance three. -/
public theorem binary_affine_four (b : Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
    (α : Fin 4 ≃ GaloisField 2 2) :
    let C := imageCode b (ReedSolomon.code α 2)
    finrank (ZMod 2) C = 4 ∧ C.minDist = 4 := by
  classical
  intro C
  have hdim := (image_parameters b (ReedSolomon.code α 2)).1
  rw [ReedSolomon.finrank_code α.injective (by decide)] at hdim
  refine ⟨hdim, ?_⟩
  rw [LinearCode.minDist_eq_minWeight]
  apply le_antisymm
  · let c := b.equivFun.symm (![1, 0] : Fin 2 → B)
    let u := fun _ : Fin 4 ↦ c
    let w := expandWord b.equivFun u
    have hu : u ∈ ReedSolomon.code α 2 := ReedSolomon.mem_code.mpr
      ⟨Polynomial.C c, degree_C_le.trans_lt (by decide), funext fun i ↦ eval_C⟩
    have hw : w ∈ C := (BinaryReedSolomon.mem_image b (ReedSolomon.code α 2) w).mpr ⟨u, hu, rfl⟩
    have hwt : hammingNorm w = 4 := by
      rw [show w = expandWord b.equivFun u from rfl, bits]
      simp only [u, c, LinearEquiv.apply_symm_apply, sum_const, card_univ, Fintype.card_fin]
      decide +kernel
    have hn : w ≠ 0 := hammingNorm_pos_iff.mp (by omega)
    simpa only [hwt, Nat.cast_ofNat] using LinearCode.minWeight_le hw hn
  · apply LinearCode.le_minWeight_iff.mpr
    intro w hw hn
    obtain ⟨u, hu, rfl⟩ := (BinaryReedSolomon.mem_image b (ReedSolomon.code α 2) w).mp hw
    obtain ⟨f, hf, rfl⟩ := ReedSolomon.mem_code.mp hu
    have hf0 : f ≠ 0 := by rintro rfl; apply hn; funext i; simp [expandWord, ReedSolomon.encode]
    have he : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * X := by
      simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one] using
        f.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt hf0).mpr hf)
    have hv (i : Fin 4) : ReedSolomon.encode α f i = f.coeff 0 + f.coeff 1 * α i := by
      change f.eval (α i) = _
      simpa only [eval_add, eval_C, eval_mul, eval_X] using congrArg (Polynomial.eval (α i)) he
    rw [bits]
    by_cases hc : f.coeff 1 = 0
    · have ha : f.coeff 0 ≠ 0 := fun h ↦ hf0 (by
        simpa only [h, hc, C_0, zero_mul, add_zero] using he)
      have hbit := hammingNorm_pos_iff.mpr (b.equivFun.map_ne_zero_iff.mpr ha)
      simp only [hv, hc, zero_mul, add_zero, sum_const, card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul]
      exact_mod_cast (by omega : 4 ≤ 4 * hammingNorm (b.equivFun (f.coeff 0)))
    · let e := α.trans ((Equiv.mulLeft₀ (f.coeff 1) hc).trans
        ((Equiv.addLeft (f.coeff 0)).trans b.equivFun.toEquiv))
      simp only [hv]
      change (4 : ℕ∞) ≤ ↑(∑ i : Fin 4, hammingNorm (e i))
      rw [e.sum_comp hammingNorm, show (∑ v : Fin 2 → B, hammingNorm v) = 4 by decide +kernel]
      exact le_rfl

end CSLibExtTest.Coding.BinaryReedSolomonImage
