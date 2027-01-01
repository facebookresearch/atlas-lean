/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartEhrhartRootClassicalBounds

/-!
# Tests for classical Ehrhart root bounds

The lattice interval with endpoints zero and two has counting polynomial `2X + 1`.
We apply both bounds to its root `-1/2` and derive a bound on the imaginary part
of an arbitrary Ehrhart root.
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartEhrhartRootClassicalBounds

open MetaMathlibExt Polynomial Set

private def intervalVertices : Finset (Fin 1 → ℤ) := {0, fun _ => 2}

private theorem intervalHull :
    latticePolytope intervalVertices = {x | x 0 ∈ Icc (0 : ℝ) 2} := by
  let q : Fin 1 → ℝ := fun _ => 2
  have himage : latticePointToReal '' (intervalVertices : Set (Fin 1 → ℤ)) = {0, q} := by
    have hzero : latticePointToReal (0 : Fin 1 → ℤ) = 0 := by ext i; simp [latticePointToReal]
    have htwo : latticePointToReal (fun _ : Fin 1 => 2) = q := by
      ext i
      simp [latticePointToReal, q]
    simp [intervalVertices, hzero, htwo]
  rw [latticePolytope, himage, convexHull_pair]
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, hab, hx⟩
    have hx0 : a * 0 + b * 2 = x 0 := congrFun hx 0
    exact ⟨by linarith, by linarith⟩
  · intro hx
    change 0 ≤ x 0 ∧ x 0 ≤ 2 at hx
    refine ⟨1 - x 0 / 2, x 0 / 2, by linarith [hx.2], by linarith [hx.1], by ring, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [q, smul_eq_mul]

private theorem intervalFull : IsFullDimensional (latticePolytope intervalVertices) := by
  let q : Fin 1 → ℝ := fun _ => 2
  have h0 : (0 : Fin 1 → ℝ) ∈ latticePolytope intervalVertices := by
    rw [intervalHull]
    change (0 : ℝ) ∈ Icc 0 2
    norm_num
  have hq : q ∈ latticePolytope intervalVertices := by
    rw [intervalHull]
    change (2 : ℝ) ∈ Icc 0 2
    norm_num
  refine ⟨⟨0, h0⟩, top_unique fun x _ => ?_⟩
  have hdir := (affineSpan ℝ (latticePolytope intervalVertices)).vsub_mem_direction
    (subset_affineSpan ℝ _ hq) (subset_affineSpan ℝ _ h0)
  have hvec : x = (x 0 / 2) • (q -ᵥ (0 : Fin 1 → ℝ)) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [q, vsub_eq_sub, smul_eq_mul]
  rw [hvec]
  exact Submodule.smul_mem _ _ hdir

private theorem intervalCount : EhrhartCounts intervalVertices (2 * X + 1) := by
  intro k
  let f (z : ℤ) : Fin 1 → ℚ := fun _ => z
  let P : Set (Fin 1 → ℚ) := {x | (fun i => (x i : ℝ)) ∈ latticePolytope intervalVertices}
  let S := ((fun x : Fin 1 → ℚ => (k : ℚ) • x) '' P) ∩
    Set.range (fun z : Fin 1 → ℤ => fun i => (z i : ℚ))
  have hp (x : Fin 1 → ℚ) : x ∈ P ↔ (x 0 : ℚ) ∈ Icc 0 2 := by
    change ((fun i => (x i : ℝ)) ∈ latticePolytope intervalVertices) ↔ _
    rw [intervalHull]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    norm_cast
  have hS : S = f '' Icc (0 : ℤ) (2 * k) := by
    ext x
    constructor
    · rintro ⟨⟨p, hp', hpx⟩, ⟨z, rfl⟩⟩
      have hp'' := (hp p).mp hp'
      have hz : (k : ℚ) * p 0 = (z 0 : ℚ) := congrFun hpx 0
      have h1 : (0 : ℚ) ≤ (z 0 : ℚ) := by
        rw [← hz]
        exact mul_nonneg (Nat.cast_nonneg _) hp''.1
      have h2 : (z 0 : ℚ) ≤ 2 * (k : ℚ) := by
        rw [← hz, mul_comm (2 : ℚ)]
        exact mul_le_mul_of_nonneg_left hp''.2 (Nat.cast_nonneg _)
      refine ⟨z 0, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
      funext i
      change (z 0 : ℚ) = z i
      rw [Subsingleton.elim i 0]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ⟨fun _ => z, rfl⟩⟩
      by_cases hk : k = 0
      · have hz0 : z = 0 := le_antisymm (by simpa [hk] using hz.2) hz.1
        exact ⟨0, (hp 0).mpr (by norm_num), by ext i; simp [hz0, f]⟩
      · have hkpos : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        let p : Fin 1 → ℚ := fun _ => (z : ℚ) / k
        have hz0 : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz.1
        have hz2 : (z : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hz.2
        refine ⟨p, (hp p).mpr ⟨div_nonneg hz0 hkpos.le, (div_le_iff₀ hkpos).mpr hz2⟩, ?_⟩
        ext i
        simp [p, f, smul_eq_mul, hkpos.ne', mul_div_cancel₀]
  have hf : Function.Injective f := by
    intro x y h
    exact Int.cast_injective (α := ℚ) (congrFun h 0)
  change (2 * X + 1 : ℂ[X]).eval (k : ℂ) = (S.ncard : ℂ)
  rw [hS, Set.ncard_image_of_injective _ hf, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]
  have hcard : (2 * (k : ℤ) + 1 - 0).toNat = 2 * k + 1 := by omega
  rw [hcard]
  simp

example : ‖(-(1 / 2) : ℂ)‖ ≤ 3 ∧ (-1 : ℝ) ≤ (-(1 / 2) : ℂ).re ∧
    (-(1 / 2) : ℂ).re < 0 := by
  have h := ehrhart_root_classical_bounds intervalVertices (2 * X + 1) intervalFull intervalCount
  have hroot : IsRoot (2 * X + 1 : ℂ[X]) (-(1 / 2)) := by norm_num [IsRoot]
  have him : (-(1 / 2) : ℂ).im = 0 := by norm_num [Complex.div_im]
  constructor
  · have hnum : (1 : ℝ) + ((1 + 1).factorial : ℝ) = 3 := by norm_num [Nat.factorial]
    rw [← hnum]
    exact h.1 _ hroot
  · simpa only [Nat.cast_one, show 1 / 2 = (0 : ℕ) by rfl, Nat.cast_zero] using h.2 _ hroot him

example {d : ℕ} {vertices : Finset (Fin d → ℤ)} {E : Polynomial ℂ}
    (hfull : IsFullDimensional (latticePolytope vertices)) (hcount : EhrhartCounts vertices E)
    {z : ℂ} (hz : E.IsRoot z) : |z.im| ≤ 1 + (d + 1).factorial :=
  (Complex.abs_im_le_norm z).trans
    ((ehrhart_root_classical_bounds vertices E hfull hcount).1 _ hz)

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartEhrhartRootClassicalBounds
