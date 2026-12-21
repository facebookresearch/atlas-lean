/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.FlowParameterMap

/-!
# Tests for the flow parameters from a coordinate hyperplane

* The constant field `e₁` on all of `ℝ^{m+1}`: its integral curves are the lines `s ↦ p + s e₁`,
  so the parameter domain is all of `ℝ × ℝ^m` and `Ψ(t, z) = (t, z)`; for `m = 0` (`n = 1`) the
  hyperplane is the single point `0`.
* A starting point outside the open set: for the half-plane `U` of points of `ℝ²` whose second
  coordinate is below `1`, and `z = 2`, the point `(0, z)` is not in `U`, so no `(t, z)` is a
  parameter and `Ψ(t, z) = (0, z)`.
* The flow stops at the boundary of the open set: for `n = 1`, the half-line `U` of points below
  `1` and the field `e₁`, the parameters are exactly the `(t, z)` with `t < 1`.
* The two theorems for a general `C¹` field.
-/

@[expose] public section

open Set TopologicalSpace MathlibExt.Dynamics
open scoped Manifold Topology

namespace MathlibExtTest.Dynamics.FlowParameterMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve in an open subset `U` of `E` whose values in `E` have derivative `w` at `t` has
manifold derivative `s ↦ s • w` at `t`. -/
private theorem hasMFDerivAt_opens {U : Opens E} {γ : ℝ → U} {t : ℝ} {w : E}
    (hc : ContinuousAt γ t) (h : HasDerivAt (fun s ↦ (γ s : E)) w t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γ = fun s ↦ (γ s : E) := by
    ext s
    simp [writtenInExtChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  refine ⟨hc, ?_⟩
  rw [hw]
  simp only [mfld_simps]
  exact h.hasFDerivAt.hasFDerivWithinAt

/-- The constant vector field `e₁ = (1, 0, …, 0)` on `ℝ^{m+1}`. -/
noncomputable def e₁ (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- The line through `p` in direction `e₁`, as a curve in the open set `⊤`. -/
noncomputable def line {m : ℕ} (p : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) :
    ℝ → (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :=
  fun s ↦ ⟨(p : EuclideanSpace ℝ (Fin (m + 1))) + s • EuclideanSpace.single 0 1, trivial⟩

/-- The line through `p` in direction `e₁` is an integral curve of the constant field `e₁`. -/
theorem line_isMIntegralCurve {m : ℕ} (p : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) :
    IsMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (line p)
      (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ↦
        (e₁ m x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x)) := by
  intro s
  have hc : Continuous (line p) :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  refine hasMFDerivAt_opens hc.continuousAt ?_
  simpa [line, e₁] using ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add
    (p : EuclideanSpace ℝ (Fin (m + 1)))

/-- The point `(0, z)` moved by `t e₁` is `(t, z)`. -/
theorem cons_zero_add_smul {m : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (WithLp.toLp 2 (Fin.cons 0 z.ofLp) : EuclideanSpace ℝ (Fin (m + 1))) +
        t • EuclideanSpace.single 0 1 = WithLp.toLp 2 (Fin.cons t z.ofLp) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-! The constant field `e₁` on all of `ℝ^{m+1}` -/

/-- For the constant field `e₁` on `ℝ^{m+1}`, every `(t, z)` is a parameter. -/
theorem flowParameterDomain_e₁ (m : ℕ) : flowParameterDomain ⊤ (e₁ m) = univ := by
  refine eq_univ_of_forall fun ⟨t, z⟩ ↦ ⟨trivial, ?_⟩
  exact subset_maximalMIntegralCurveDomain (γ := line ⟨WithLp.toLp 2 (Fin.cons 0 z.ofLp), trivial⟩)
    isOpen_univ ordConnected_univ (mem_univ 0) (by simp [line])
    ((isMIntegralCurve_iff_isMIntegralCurveOn.1 (line_isMIntegralCurve _))) (mem_univ t)

/-- For the constant field `e₁` on `ℝ^{m+1}`, `Ψ(t, z) = (t, z)`. -/
theorem flowParameterMap_e₁ (m : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    flowParameterMap ⊤ (e₁ m) (t, z) = WithLp.toLp 2 (Fin.cons t z.ofLp) := by
  have h := eqOn_maximalMIntegralCurve
    (contMDiff_vectorField_opens (U := ⊤) (f := e₁ m) contDiffOn_const)
    (p := ⟨WithLp.toLp 2 (Fin.cons 0 z.ofLp), trivial⟩)
    (γ := line ⟨WithLp.toLp 2 (Fin.cons 0 z.ofLp), trivial⟩) isOpen_univ ordConnected_univ
    (mem_univ 0) (by simp [line]) (isMIntegralCurve_iff_isMIntegralCurveOn.1
      (line_isMIntegralCurve _)) (mem_univ t)
  simp only [flowParameterMap, Opens.mem_top, dite_true]
  change ((maximalMIntegralCurve _ _ t : (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1))))) :
    EuclideanSpace ℝ (Fin (m + 1))) = _
  rw [h]
  exact cons_zero_add_smul t z

/-- For `n = 1` the hyperplane is the point `0` and `Ψ(t, z) = t e₁`. -/
example (t : ℝ) (z : EuclideanSpace ℝ (Fin 0)) :
    (t, z) ∈ flowParameterDomain ⊤ (e₁ 0) ∧
      flowParameterMap ⊤ (e₁ 0) (t, z) = EuclideanSpace.single 0 t := by
  refine ⟨flowParameterDomain_e₁ 0 ▸ mem_univ _, ?_⟩
  rw [flowParameterMap_e₁]
  ext i
  fin_cases i
  simp

/-- The theorems for the constant field: the domain is open and contains `(0, 0)`. -/
example (m : ℕ) : IsOpen (flowParameterDomain ⊤ (e₁ m)) ∧
    ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ flowParameterDomain ⊤ (e₁ m) :=
  ⟨isOpen_flowParameterDomain contDiffOn_const,
    zero_mem_flowParameterDomain contDiffOn_const trivial⟩

/-! A starting point outside the open set -/

/-- The open half-plane of points of `ℝ²` whose second coordinate is below `1`. -/
noncomputable def halfPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x.ofLp 1 < 1}, isOpen_lt ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
    continuous_const⟩

/-- The point `(0, 2)` is outside the half-plane, so no `(t, 2)` is a parameter and the map takes
the junk value `(0, 2)` there, for any field `f`. -/
example (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (t, !₂[2]) ∉ flowParameterDomain halfPlane f ∧
      flowParameterMap halfPlane f (t, !₂[2]) = WithLp.toLp 2 (Fin.cons 0 (!₂[2] :
        EuclideanSpace ℝ (Fin 1)).ofLp) := by
  have hout : (WithLp.toLp 2 (Fin.cons 0 (!₂[2] : EuclideanSpace ℝ (Fin 1)).ofLp) :
      EuclideanSpace ℝ (Fin 2)) ∉ halfPlane := by
    show ¬ (_ < _)
    norm_num
  exact ⟨fun ⟨h, _⟩ ↦ hout h, by simp only [flowParameterMap, hout, dite_false]⟩

/-! The flow stops at the boundary of the open set

For `n = 1`, the half-line `U` of points below `1` and the constant field `e₁`, the curve from `0`
is `s ↦ s e₁` and leaves `U` at time `1`: the parameters `(t, z)` (with `z` the point of `ℝ⁰`)
are exactly those with `t < 1`. -/

/-- The open half-line of points of `ℝ¹` below `1`. -/
noncomputable def halfLine : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x.ofLp 0 < 1}, isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    continuous_const⟩

/-- On an open interval, an integral curve in an open subset of `E` has, as a curve in `E`, the
field as its derivative. -/
private theorem hasDerivAt_of_isMIntegralCurveOn {U : Opens E}
    {v : (x : U) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → U} {a b s : ℝ}
    (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (hs : s ∈ Ioo a b) :
    HasDerivAt (fun r ↦ (γ r : E)) (v (γ s)) s := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) s γ = fun r ↦ (γ r : E) := by
    ext r
    simp [writtenInExtChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  have h := (hγ s hs).2
  rw [hw] at h
  simp only [mfld_simps] at h
  refine ((h.hasDerivWithinAt).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)).congr_deriv ?_
  change (1 : ℝ) • v (γ s) = v (γ s)
  exact one_smul ℝ _

/-- On the half-line below `1`, the curve of `e₁` from `0` has left `U` by time `1`, so `(1, z)` is
not a parameter. -/
theorem one_notMem_flowParameterDomain_halfLine (z : EuclideanSpace ℝ (Fin 0)) :
    ((1 : ℝ), z) ∉ flowParameterDomain halfLine (e₁ 0) := by
  rintro ⟨hU, γ, hγ0, a, b, h0, h1, hγ⟩
  set g : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ (γ r : EuclideanSpace ℝ (Fin 1))
  have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ g r - r • EuclideanSpace.single 0 1) 0 s := by
    intro s hs
    have h := (hasDerivAt_of_isMIntegralCurveOn hγ hs).sub
      ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 (1 : ℝ)))
    convert h using 1
    · rfl
    · simp [e₁]
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo a b := Icc_subset_Ioo h0.1 h1.2
  have hc := constant_of_has_deriv_right_zero
    (f := fun r ↦ g r - r • EuclideanSpace.single 0 1)
    (fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by
    simp only [g, hγ0]
    ext i
    fin_cases i
    simp
  have hg1 : g 1 = EuclideanSpace.single 0 1 := by
    simpa [hg0, sub_eq_zero] using hc
  have hmem : (g 1).ofLp 0 < 1 := (γ 1).2
  simp [hg1] at hmem

/-- On the half-line below `1`, every `(t, z)` with `t < 1` is a parameter. -/
theorem mem_flowParameterDomain_halfLine {t : ℝ} (ht : t < 1) (z : EuclideanSpace ℝ (Fin 0)) :
    (t, z) ∈ flowParameterDomain halfLine (e₁ 0) := by
  set c : ℝ := max ((t + 1) / 2) (1 / 2)
  have hc1 : c < 1 := max_lt (by linarith) (by norm_num)
  have htc : t < c := lt_max_of_lt_left (by linarith)
  have h0c : (0 : ℝ) < c := lt_max_of_lt_right (by norm_num)
  have hz : (WithLp.toLp 2 (Fin.cons 0 z.ofLp) : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i
    fin_cases i
    simp
  have hU : (WithLp.toLp 2 (Fin.cons 0 z.ofLp) : EuclideanSpace ℝ (Fin 1)) ∈ halfLine := by
    rw [hz]
    show (0 : ℝ) < 1
    norm_num
  let γ : ℝ → halfLine := fun s ↦ ⟨min s c • EuclideanSpace.single 0 1, by
    show (min s c • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 < 1
    simpa using (min_le_right s c).trans_lt hc1⟩
  have hγc : Continuous γ :=
    Continuous.subtype_mk ((continuous_id.min continuous_const).smul continuous_const) _
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) γ
      (fun x : halfLine ↦ (e₁ 0 x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x)) (Iio c) := by
    intro s hs
    refine (hasMFDerivAt_opens hγc.continuousAt ?_).hasMFDerivWithinAt
    have heq : (fun r ↦ (γ r : EuclideanSpace ℝ (Fin 1))) =ᶠ[𝓝 s]
        fun r ↦ r • EuclideanSpace.single 0 1 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [γ, min_eq_left hr.le]
    simpa [e₁] using ((hasDerivAt_id s).smul_const
      (EuclideanSpace.single 0 (1 : ℝ))).congr_of_eventuallyEq heq
  refine ⟨hU, subset_maximalMIntegralCurveDomain isOpen_Iio ordConnected_Iio h0c ?_ hγ htc⟩
  ext i
  fin_cases i
  simp [γ, min_eq_left h0c.le]

/-! The theorems for a general `C¹` field -/

example {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f U) (h0 : 0 ∈ U) :
    IsOpen (flowParameterDomain U f) ∧
      ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ flowParameterDomain U f :=
  ⟨isOpen_flowParameterDomain (hf.of_le hk), zero_mem_flowParameterDomain (hf.of_le hk) h0⟩

end MathlibExtTest.Dynamics.FlowParameterMap
