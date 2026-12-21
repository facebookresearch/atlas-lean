/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FrameErasureEnergy

open Matrix MathlibExt.Analysis.InnerProductSpace.FiniteFrame
open scoped InnerProductSpace

namespace MathlibExtTest.LinearAlgebra.Matrix.FrameErasureEnergy

-- Recover the finite-frame case of Arambašić–Bakić, *Dual frames compensating for erasures*,
-- Proposition 2.4(a),(d), pp. 134–135, together with Remark 2.2 (DOI: 10.3336/gm.52.1.10).
-- Their invertibility criterion does not give the sharp surviving coefficient-energy fraction.
example {K E ι : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    [CompleteSpace E] [Nontrivial E] [Fintype ι] [DecidableEq ι] {f : ι → E} {A B : ℝ}
    (hf : IsFrame (𝕜 := K) f A B) (J : Finset ι) [Nonempty J] :
    let G : Matrix J J K := of fun i j ↦ inner K (f i) (dualFrame hf j)
    (∃ a b, IsFrame (𝕜 := K) (fun i : ↥(Jᶜ) ↦ f i) a b) ↔ IsUnit (1 - G) := by
  classical
  let G : Matrix J J K := of fun i j ↦ inner K (f i) (dualFrame hf j)
  obtain ⟨hG, hmin⟩ := isLeast_surviving_frame_energy_ratio hf J
  let en (x : E) := ∑ i, ‖inner K (f i) x‖ ^ 2
  let rem (x : E) := ∑ i ∈ Jᶜ, ‖inner K (f i) x‖ ^ 2
  have hp {x : E} (hx : x ≠ 0) : 0 < en x :=
    (mul_pos hf.pos_left (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hf.lower x)
  obtain ⟨u, hu, he⟩ := hmin.1
  change 1 - hG.lambdaMax = rem u / en u at he
  have hle : hG.lambdaMax ≤ 1 := by
    have hu' : 0 ≤ rem u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [div_nonneg hu' (hp hu).le]
  have hi : IsUnit (1 - G) ↔ hG.lambdaMax < 1 := by
    have hmem : (1 : ℝ) ∈ spectrum ℝ G ↔ ¬IsUnit (1 - G) := by simp [spectrum.mem_iff]
    constructor
    · intro h
      refine hle.lt_of_ne fun heq ↦ ?_
      exact (hmem.mp (heq ▸ hG.isGreatest_spectrum_lambdaMax.1)) h
    · intro h; by_contra hn
      exact (not_le_of_gt h) (hG.isGreatest_spectrum_lambdaMax.2 (hmem.mpr hn))
  change (∃ a b, IsFrame (𝕜 := K) (fun i : ↥(Jᶜ) ↦ f i) a b) ↔ IsUnit (1 - G)
  rw [hi]
  have hr (x) : (∑ i : ↥(Jᶜ), ‖inner K (f i) x‖ ^ 2) = rem x :=
    Finset.sum_coe_sort Jᶜ (fun i ↦ ‖inner K (f i) x‖ ^ 2)
  constructor
  · rintro ⟨a, b, h⟩
    have H := h.lower u
    rw [hr] at H
    have hpos := (mul_pos h.pos_left (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le H
    linarith [div_pos hpos (hp hu)]
  · intro h
    refine ⟨(1 - hG.lambdaMax) * A, B, mul_pos (sub_pos.mpr h) hf.pos_left, hf.pos_right, ?_⟩
    intro x
    rw [hr]
    by_cases hx : x = 0
    · simp [hx, rem]
    have H := hmin.2 (show rem x / en x ∈ _ from ⟨x, hx, rfl⟩)
    rw [le_div_iff₀ (hp hx)] at H
    refine ⟨?_, le_trans ?_ (hf.upper x)⟩
    · have := mul_le_mul_of_nonneg_left (hf.lower x) (sub_nonneg.mpr hle)
      change _ ≤ (1 - hG.lambdaMax) * en x at this
      linarith only [this, H]
    · exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

-- A non-Parseval frame on the complex line: erasing two of the three identical vectors leaves
-- one third of the original coefficient energy, even though the surviving energy is ‖x‖².
example : let f : Fin 3 → ℂ := fun _ ↦ 1
    let J : Finset (Fin 3) := {0, 1}
    letI : Nonempty J := ⟨⟨0, by decide⟩⟩
    ∃ (hf : IsFrame (𝕜 := ℂ) f 3 3)
      (hG : IsHermitian (of fun i j : J ↦ inner ℂ (f i) (dualFrame hf j))),
      hG.lambdaMax = 2 / 3 := by
  dsimp only
  let f : Fin 3 → ℂ := fun _ ↦ 1
  let J : Finset (Fin 3) := {0, 1}
  have total (x : ℂ) : (∑ i, ‖inner ℂ (f i) x‖ ^ 2) = 3 * ‖x‖ ^ 2 := by simp [f, RCLike.inner_apply]
  have hf : IsFrame (𝕜 := ℂ) f 3 3 := by
    refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [total]
    exact ⟨le_rfl, le_rfl⟩
  let _ : Nonempty J := ⟨⟨0, by decide⟩⟩
  obtain ⟨hG, hmin⟩ := isLeast_surviving_frame_energy_ratio hf J
  refine ⟨hf, hG, ?_⟩
  obtain ⟨x, hx, he⟩ := hmin.1
  have hJ : Jᶜ = {2} := by decide
  have frac : (∑ i ∈ Jᶜ, ‖inner ℂ (f i) x‖ ^ 2) / (∑ i, ‖inner ℂ (f i) x‖ ^ 2) = 1 / 3 := by
    rw [total, hJ]
    simp only [Finset.sum_singleton, f, RCLike.inner_apply, map_one, mul_one]
    field_simp [norm_ne_zero_iff.mpr hx]
  have hratio : 1 - hG.lambdaMax = 1 / 3 := he.trans frac
  change hG.lambdaMax = 2 / 3
  linarith only [hratio]

end MathlibExtTest.LinearAlgebra.Matrix.FrameErasureEnergy
