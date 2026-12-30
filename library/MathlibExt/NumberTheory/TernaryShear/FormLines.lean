/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.RecurrentSet
import MathlibExt.NumberTheory.TernaryShear.DriftGap

/-!
# Nearby forms at a minimal set

At a point of a minimal set of frames with fixed positive absolute
determinant and a common positive gap, the forms of nearby frames satisfying
those constraints lie on a single affine line. The compactness argument
may select a different limiting frame for each polynomial parameter.
Density in the minimal set transfers every resulting gap to the same frame.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology Polynomial
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

private local instance instFirstCountableTopologyMat : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- The form of `x` lies on the pencil obtained in the frame `y` by
varying the coefficient of the last coordinate square. -/
def OnLine (y x : Mat) : Prop := ∃ a, form x = pull (J + E a) y

variable {Δ ε : ℝ} {K Z : Set Mat} {x y : Mat}

/-- For invertible `y`, the form in `x` lies on the pencil through `y` if and only if the form
in `x * y⁻¹` agrees with `J` outside the lower right entry. -/
theorem onLine_iff (hy : IsUnit y.det) :
    OnLine y x ↔ ∃ a, form (x * y⁻¹) = J + E a := by
  simp only [OnLine, form_mul]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, ← pull_mul, mul_nonsing_inv y hy, pull_one]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha, ← pull_mul, nonsing_inv_mul y hy, pull_one]⟩

private theorem same_det (hΔ : 0 < Δ) (hx : |x.det| = Δ) (hy : |y.det| = Δ) :
    (form (x * y⁻¹)).det = J.det := by
  have hd : |(x * y⁻¹).det| = 1 := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv, abs_mul, abs_inv, hx, hy,
      mul_inv_cancel₀ hΔ.ne']
  rw [form, pull_det, ← sq_abs, hd, one_pow, mul_one]

private theorem shift (hy : IsUnit y.det) (D : Mat) (t : ℝ) (γ : Change)
    (hx : J + D = form (x * y⁻¹)) :
    pull (J + pull D (U (-t))) (move t γ y) = form (move t γ x) := by
  have he : J + pull D (U (-t)) = pull (J + D) (U (-t)) := by
    rw [pull_add, show pull J (U (-t)) = J from form_U _]
  rw [he, hx, ← pull_mul, ← form_mul, move, ← mul_assoc (U (-t)),
    ← mul_assoc (U (-t)), U_mul, neg_add_cancel, U_zero, one_mul, ← mul_assoc,
    mul_assoc x y⁻¹, nonsing_inv_mul y hy, mul_one, form_move, form_mul]

private theorem gap_limit (hm : MinimalSet Z) (hy : y ∈ Z) (hu : IsUnit y.det)
    (hk : IsCompact K) (hr : Represents K Z)
    {D x : ℕ → Mat} (hx : ∀ i, x i ∈ frames Δ ε)
    (hd : ∀ i, J + D i = form (x i * y⁻¹))
    (t : ℕ → ℝ) {a : ℝ} (ht : Tendsto (fun i => pull (D i) (U (-t i))) atTop (𝓝 (E a))) :
    Gap ε (pull (J + E a) y) := by
  obtain ⟨γ, z, hz, φ, hφ, hlim⟩ := hm.subseq hy hk hr t
  have hgap : Gap ε (pull (J + E a) z) := by
    apply (gap_closed ε).mem_of_tendsto
      (tendsto_pull (tendsto_const_nhds.add (ht.comp hφ.tendsto_atTop)) hlim)
    refine .of_forall fun i => ?_
    change Gap ε (pull (J + pull (D (φ i)) (U (-t (φ i)))) (move (t (φ i)) (γ (φ i)) y))
    rw [shift hu _ _ _ (hd _)]
    exact (frames_stable Δ ε (hx _) _ _).2
  exact (stable_pencil ε a).orbit_closure
    ((gap_closed ε).preimage (continuous_pull continuous_const continuous_id)) hgap
    (hm.dense hz hy)

/-- Near any member of a minimal set in `frames Δ ε` with both bounds
positive, all frames in `frames Δ ε` have their forms on its pencil. -/
theorem MinimalSet.near_line (hm : MinimalSet Z) (hy : y ∈ Z) (hz : Z ⊆ frames Δ ε)
    (hΔ : 0 < Δ) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 y, x ∈ frames Δ ε → OnLine y x := by
  have hu := unit_of_det hΔ (hz hy).1
  obtain ⟨K, hk, hr⟩ := compact_frames hΔ he
  by_contra hn
  have hbad : y ∈ closure {x | x ∈ frames Δ ε ∧ ¬ OnLine y x} := by
    rw [mem_closure_iff_frequently, Filter.Frequently]
    simpa only [mem_ofPred_eq, not_and, not_not] using hn
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hbad
  let D := fun i => form (x i * y⁻¹) - J
  have hid (i) : J + D i = form (x i * y⁻¹) := add_sub_cancel _ _
  have ht : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => x i * y⁻¹) atTop (𝓝 1) := by
      simpa only [mul_nonsing_inv y hu] using hlim.mul (tendsto_const_nhds (x := y⁻¹))
    simpa only [D, form, id_eq, pull_one, sub_self, Function.comp_def] using
      (((continuous_form continuous_id).tendsto 1).comp h1).sub (tendsto_const_nhds (x := J))
  have hs (i) : (D i).IsSymm := by
    have hj : J.IsSymm := by simpa only [form, pull_one] using form_symm 1
    exact (form_symm _).sub hj
  have hd (i) : (J + D i).det = J.det := by
    rw [hid, same_det hΔ (hx i).1.1 (hz hy).1]
  have hn' (i) : D i ≠ E (D i 2 2) := by
    intro h
    exact (hx i).2 ((onLine_iff hu).mpr ⟨_, (hid i).symm.trans (congrArg (J + ·) h)⟩)
  obtain ⟨φ, _, l, hl, _, p, hp, hp0, hpoly⟩ := extract ht hs hd hn'
  apply no_polynomial_gap he hu hp hp0
  intro s
  let t := fun i => s / l i
  have hlt : Tendsto (fun i => l i * t i) atTop (𝓝 s) := by
    simp only [t, mul_div_cancel₀ _ (hl _).ne']
    exact tendsto_const_nhds
  exact gap_limit hm hy hu hk (fun _ h => hr (hz h)) (fun i => (hx (φ i)).1)
    (fun i => hid (φ i)) t (hpoly s t hlt)

end MathlibExt.NumberTheory.TernaryShear
