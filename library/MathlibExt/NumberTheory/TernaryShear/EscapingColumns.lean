/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.IntegralBases

/-!
# Sheared columns and coordinate planes

Under shears with time tending to positive infinity a fixed column can
converge only on the first axis. For columns of growing norm with convergent
sheared images, the same restriction holds on limiting directions. We
apply this when the preimage of the axis misses all coordinate planes
away from zero.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology Metric

namespace MathlibExt.NumberTheory.TernaryShear

/-- Every coordinate is nonzero. -/
def Full {R : Type*} [Zero R] (v : Fin 3 → R) : Prop := ∀ i, v i ≠ 0

/-- No nonzero real column in a coordinate plane is mapped into the
first axis by `A`. -/
def Transverse (A : Mat) : Prop :=
  ∀ v : Vec, v ≠ 0 → (A *ᵥ v) 1 = 0 → (A *ᵥ v) 2 = 0 → Full v

variable {t : ℕ → ℝ} {x z : Vec} {A : Mat}

/-- If shearing a fixed column at times tending to positive infinity
gives a convergent sequence, the column lies on the first axis. -/
theorem axis_of_convergence (ht : Tendsto t atTop atTop)
    (h : Tendsto (fun i => U (t i) *ᵥ x) atTop (𝓝 z)) : x 1 = 0 ∧ x 2 = 0 := by
  have hlin (b c : ℝ) {a : ℝ} (ha : Tendsto (fun i => b + t i * c) atTop (𝓝 a)) :
      c = 0 := by
    have h0 := (ha.sub (tendsto_const_nhds (x := b))).div_atTop ht
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h0
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    simp [mul_div_cancel_left₀ _ hi.ne']
  have h2 : x 2 = 0 := hlin (x 1) _ (a := z 1) (by
    simpa [U_vec] using tendsto_pi_nhds.mp h 1)
  exact ⟨hlin (x 0) _ (a := z 0) (by simpa [U_vec, h2] using tendsto_pi_nhds.mp h 0), h2⟩

private theorem axis_limit {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x))
    (h : Tendsto (fun i => U (t i) *ᵥ v i) atTop (𝓝 0)) : x 1 = 0 ∧ x 2 = 0 := by
  have h2 : x 2 = 0 := by
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hv 2)
    simpa [U_vec] using tendsto_pi_nhds.mp h 2
  have hc : Continuous (value J) := continuous_value continuous_const continuous_id
  have he : value J x = value J 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp hv) ((hc.tendsto _).comp h)
    exact .of_forall fun i => by
      simp only [Function.comp_apply, ← value_pull, show pull J (U (t i)) = J from form_U _]
  rw [value_J, value_J, h2] at he
  exact ⟨by simpa using he, h2⟩

private theorem fixed_column {n : ℕ → IVec}
    (hn : ¬ Tendsto (fun i => ‖embed (n i)‖) atTop atTop) :
    ∃ m, ∃ᶠ i in atTop, n i = m := by
  rw [Filter.tendsto_atTop] at hn
  obtain ⟨r, hr⟩ := not_forall.mp hn
  have hc : IsClosedEmbedding embed := IsClosedEmbedding.piMap
    (f := fun _ : Fin 3 => ((↑) : ℤ → ℝ)) fun _ => Int.isClosedEmbedding_coe_real
  let S := embed ⁻¹' closedBall 0 r
  have hf : S.Finite := (hc.isCompact_preimage (isCompact_closedBall _ _)).finite_of_discrete
  let := hf.to_subtype
  have h : ∃ᶠ i in atTop, ∃ m : S, n i = m.val := by
    apply (not_eventually.mp hr).mono
    intro i hi
    exact ⟨⟨n i, by simpa [S, mem_closedBall] using (lt_of_not_ge hi).le⟩, rfl⟩
  obtain ⟨m, hm⟩ := frequently_exists.mp h
  exact ⟨m, hm⟩

private theorem off_plane (ha : Transverse A) (ht : Tendsto t atTop atTop)
    {n : ℕ → IVec} (hn : ∀ i, n i ≠ 0)
    (h : Tendsto (fun i => U (t i) *ᵥ A *ᵥ embed (n i)) atTop (𝓝 z))
    (k : Fin 3) (hk : ∀ i, n i k = 0) : False := by
  by_cases hb : Tendsto (fun i => ‖embed (n i)‖) atTop atTop
  · let v := fun i => ‖embed (n i)‖⁻¹ • embed (n i)
    have hv (i) : v i ∈ sphere 0 1 := by
      have hne : embed (n i) ≠ 0 := mt embed_eq_zero.mp (hn i)
      unfold v
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Vec) 1).tendsto_subseq hv
    have hw' : w ≠ 0 := fun h0 => by simp [h0] at hw
    have h0 : Tendsto (fun i => U (t i) *ᵥ A *ᵥ v i) atTop (𝓝 0) := by
      simpa only [v, mulVec_smul, Function.comp_def, zero_smul] using
        (tendsto_inv_atTop_zero.comp hb).smul h
    have hax := axis_limit (t := t ∘ φ)
      (tendsto_vec (tendsto_const_nhds (x := A)) hlim) (h0.comp hφ.tendsto_atTop)
    apply ha w hw' hax.1 hax.2 k
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hlim k)
    simp [v, embed, hk]
  · obtain ⟨m, hm⟩ := fixed_column hb
    obtain ⟨φ, hφ, heq⟩ := frequently_iff_seq_forall.mp hm
    have hx : Tendsto (fun i => U (t (φ i)) *ᵥ A *ᵥ embed m) atTop (𝓝 z) := by
      simpa only [Function.comp_def, heq] using h.comp hφ
    obtain ⟨h1, h2⟩ := axis_of_convergence (ht.comp hφ) hx
    have hm' : m ≠ 0 := heq 0 ▸ hn (φ 0)
    exact ha (embed m) (mt embed_eq_zero.mp hm') h1 h2 k (by simp [embed, ← heq 0, hk])

/-- Under transversality, if shearing nonzero lattice columns at times
tending to positive infinity gives a convergent sequence, all three
integral coordinates are eventually nonzero. -/
theorem Transverse.eventually_full (ha : Transverse A) (ht : Tendsto t atTop atTop)
    {n : ℕ → IVec} (hn : ∀ i, n i ≠ 0)
    (h : Tendsto (fun i => U (t i) *ᵥ A *ᵥ embed (n i)) atTop (𝓝 z)) :
    ∀ᶠ i in atTop, Full (n i) := by
  unfold Full
  rw [eventually_all]
  intro k
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨φ, hφ, hk⟩ := frequently_iff_seq_forall.mp hbad
  exact off_plane ha (ht.comp hφ) (fun i => hn (φ i)) (h.comp hφ) k
    (fun i => not_not.mp (hk i))

end MathlibExt.NumberTheory.TernaryShear
