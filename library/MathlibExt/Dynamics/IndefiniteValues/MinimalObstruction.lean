/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.IsolatedFrames
import Mathlib.Tactic.Linarith

/-!
# Obstruction to a minimal shear family without null columns

Fix a neighborhood supplied by the local pencil theorem at one frame.
At a nearby return in the minimal family, nonisolation gives a second
form whose pullback lies in that same fixed neighborhood. The difference
forces preservation of the last-coordinate plane, contrary to the
transverse return theorem.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem flag_of_two {k : M3} {a b c : ℝ} (ha : gram k = pencil a) (hc : c ≠ 0)
    (he : pull (pencil c) k = pencil b) : Flag k := by
  have h (v : V3) : c * (k.mulVec v 2) ^ 2 = (b - a) * v 2 ^ 2 := by
    have h1 : quadForm (pull J k) v = quadForm (pencil a) v :=
      congrArg (fun m => quadForm m v) ha
    have h2 := congrArg (fun m => quadForm m v) he
    change quadForm (pull (pencil c) k) v = quadForm (pencil b) v at h2
    rw [quadForm_congr, standard_value, pencil_value] at h1
    rw [quadForm_congr, pencil_value, pencil_value] at h2
    linarith
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  exact ⟨by simpa [hc] using h0, by simpa [hc] using h1⟩

private theorem second_pencil {A y : M3} (hd : y.det ≠ 0)
    (hi : ¬ ∀ᶠ X in nhds (gram y), X ∈ hull A → X = gram y)
    (hp : ∀ᶠ B in nhds J, pull B y ∈ hull A → B = pencil (B 2 2))
    {U : Set M3} (hu : U ∈ nhds J) :
    ∃ c : ℝ, c ≠ 0 ∧ pull (pencil c) y ∈ hull A ∧ pencil c ∈ U := by
  by_contra hn
  apply hi
  have ht : Filter.Tendsto (fun X => pull X y⁻¹) (nhds (gram y)) (nhds J) := by
    have h := (show Continuous (fun X => pull X y⁻¹) by unfold pull; fun_prop).tendsto (gram y)
    rwa [gram, pull_cancel _ hd] at h
  filter_upwards [ht.eventually hp, ht hu] with X hx hx' hX
  have he : pull (pull X y⁻¹) y = X := by
    rw [← pull_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), pull_one]
  let c := pull X y⁻¹ 2 2
  have hc : pull X y⁻¹ = pencil c := hx (he.symm ▸ hX)
  rw [hc] at he
  have h0 : c = 0 := by
    by_contra hne
    exact hn ⟨c, hne, by rwa [he], hc ▸ (show pull X y⁻¹ ∈ U from hx')⟩
  rw [h0] at he
  exact he.symm

/-- If a symmetric matrix has an independent image and its integer values
scaled by a nonzero real avoid `(0,1)`, its orbit closure cannot contain
all Gram matrices of a minimal shear family with compact representatives
whose frames are invertible and have no nonzero integer null columns. -/
theorem no_minimal_family {A : M3} {τ : ℝ} (hs : A.IsSymm) (hi : IndependentImage A)
    (hτ : τ ≠ 0) (ho : Omits τ A) {Y : Set M3} (hm : MinimalFamily Flow Y)
    (hr : Represented Y) (hY : ∀ y ∈ Y, gram y ∈ hull A)
    (hd : ∀ y ∈ Y, y.det ≠ 0) (hn : ∀ y ∈ Y, NoNull y) : False := by
  obtain ⟨y, hy⟩ := hm.nonempty
  let U := {B : M3 | pull B y ∈ hull A → B = pencil (B 2 2)}
  have hu : U ∈ nhds J := local_pencil hs hτ ho hm hr hy (hd y hy) (hY y hy)
  obtain ⟨V, hv, hvop, hj⟩ := mem_nhds_iff.mp hu
  have hv' : ∀ᶠ k in nhds (1 : M3), gram k ∈ V := by
    have hc : Continuous gram := by unfold gram pull; fun_prop
    exact hc.continuousAt (hvop.mem_nhds (by rw [gram, pull_one]; exact hj))
  have hp : ∀ᶠ k in nhds (1 : M3), k * y ∈ Y → ∃ b, gram k = pencil b := by
    filter_upwards [hv'] with k hk hky
    refine ⟨_, hv hk ?_⟩
    rw [gram, ← pull_mul]
    exact hY _ hky
  obtain ⟨k, γ, t, hk, hγ, -, he, hnf⟩ :=
    transverse_return hm hr hy (hd y hy) (hn y hy) hp hv' 1
  have hky : k * y ∈ Y := he.symm ▸ hm.right (hm.left ⟨t, rfl⟩ hy) hγ
  have h0 : pull (gram k) y ∈ hull A := by
    rw [gram, ← pull_mul]
    exact hY _ hky
  have hh : {B : M3 | pull B k ∈ V} ∈ nhds J := by
    have hc : Continuous (fun B => pull B k) := by unfold pull; fun_prop
    exact hc.continuousAt (hvop.mem_nhds hk)
  obtain ⟨c, hc, hm', hv''⟩ := second_pencil (hd _ hky)
    (not_isolated hm hr hky (hd _ hky) (hn _ hky) hi hY)
    (local_pencil hs hτ ho hm hr hky (hd _ hky) (hY _ hky)) hh
  rw [pull_mul] at hm'
  exact hnf (flag_of_two (hv hk h0) hc (hv hv'' hm'))

end MathlibExt.Dynamics.IndefiniteValues
