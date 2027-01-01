/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs

/-!
# `C¹` isotopies of closed space curves

The constant isotopy of a closed curve, and the reversal and concatenation of isotopies:
`FaryMilnor.C1Isotopic` is an equivalence relation on the `C¹` regular curves that are
`2π`-periodic and injective on `[0, 2π)`. A circle run through twice in `[0, 2π)` is not among
them: it is not isotopic to itself in this sense.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

/-- A map on `ℝ × [0, 1]` that agrees with `G₀ (t, 2s)` for `s ≤ 1/2` and with
`G₁ (t, 2s - 1)` for `s ≥ 1/2`, where `G₀` and `G₁` are continuous on `ℝ × [0, 1]`, is continuous
on `ℝ × [0, 1]`. -/
private theorem continuousOn_concat {X : Type*} [TopologicalSpace X] {F G₀ G₁ : ℝ × ℝ → X}
    (h₀ : ContinuousOn G₀ (univ ×ˢ Icc 0 1)) (h₁ : ContinuousOn G₁ (univ ×ˢ Icc 0 1))
    (hF₀ : ∀ p : ℝ × ℝ, p.2 ≤ 1 / 2 → F p = G₀ (p.1, 2 * p.2))
    (hF₁ : ∀ p : ℝ × ℝ, 1 / 2 ≤ p.2 → F p = G₁ (p.1, 2 * p.2 - 1)) :
    ContinuousOn F (univ ×ˢ Icc 0 1) := by
  have hU : (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =
      univ ×ˢ Icc 0 (1 / 2) ∪ univ ×ˢ Icc (1 / 2) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hU]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  · refine (h₀.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 2 * p.2)).continuousOn
      ?_).congr fun p hp => hF₀ p hp.2.2
    rintro ⟨t, s⟩ ⟨-, hs0, hs1⟩
    exact ⟨mem_univ _, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine (h₁.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)).continuousOn
      ?_).congr fun p hp => hF₁ p hp.2.1
    rintro ⟨t, s⟩ ⟨-, hs0, hs1⟩
    exact ⟨mem_univ _, by dsimp only; linarith, by dsimp only; linarith⟩

/-- **Constant isotopy.** If $r \colon \mathbb{R} \to \mathbb{R}^3$ is continuously differentiable,
$2\pi$-periodic, regular and injective on $[0, 2\pi)$, then the constant family
$(t, s) \mapsto r(t)$ is an isotopy of closed curves of class $C^1$. -/
theorem IsC1KnotIsotopy.const {r : ℝ → Space} (hr : ContDiff ℝ 1 r)
    (hp : Function.Periodic r period) (hreg : ∀ t, deriv r t ≠ 0)
    (hinj : InjOn r (Ico 0 period)) : IsC1KnotIsotopy (fun t _ => r t) where
  contDiff _ _ := hr
  continuousOn := (hr.continuous.comp continuous_fst).continuousOn
  continuousOn_deriv := ((hr.continuous_deriv le_rfl).comp continuous_fst).continuousOn
  periodic _ _ := hp
  regular _ _ := hreg
  injOn _ _ := hinj

/-- **Reflexivity of isotopy.** A continuously differentiable, $2\pi$-periodic, regular curve
$r \colon \mathbb{R} \to \mathbb{R}^3$ that is injective on $[0, 2\pi)$ is isotopic to itself
through closed curves of class $C^1$. -/
theorem C1Isotopic.refl {r : ℝ → Space} (hr : ContDiff ℝ 1 r)
    (hp : Function.Periodic r period) (hreg : ∀ t, deriv r t ≠ 0)
    (hinj : InjOn r (Ico 0 period)) : C1Isotopic r r :=
  ⟨fun t _ => r t, IsC1KnotIsotopy.const hr hp hreg hinj, fun _ => rfl, fun _ => rfl⟩

/-- **Symmetry of isotopy.** If $r_0$ is isotopic to $r_1$ through closed curves of class $C^1$,
then $r_1$ is isotopic to $r_0$ through closed curves of class $C^1$. -/
theorem C1Isotopic.symm {r₀ r₁ : ℝ → Space} (h : C1Isotopic r₀ r₁) : C1Isotopic r₁ r₀ := by
  obtain ⟨H, hH, h0, h1⟩ := h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
    fun p hp => ⟨mem_univ _, hmem _ hp.2⟩
  have hc : Continuous fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  refine ⟨fun t s => H t (1 - s), ⟨fun s hs => hH.contDiff _ (hmem s hs), ?_, ?_,
    fun s hs => hH.periodic _ (hmem s hs), fun s hs => hH.regular _ (hmem s hs),
    fun s hs => hH.injOn _ (hmem s hs)⟩, fun t => by simpa using h1 t,
    fun t => by simpa using h0 t⟩
  · exact hH.continuousOn.comp hc.continuousOn hmaps
  · exact hH.continuousOn_deriv.comp hc.continuousOn hmaps

/-- **Transitivity of isotopy.** If $r_0$ is isotopic to $r_1$ and $r_1$ is isotopic to $r_2$
through closed curves of class $C^1$, then $r_0$ is isotopic to $r_2$ through such closed
curves. -/
theorem C1Isotopic.trans {r₀ r₁ r₂ : ℝ → Space} (h₀₁ : C1Isotopic r₀ r₁)
    (h₁₂ : C1Isotopic r₁ r₂) : C1Isotopic r₀ r₂ := by
  classical
  obtain ⟨H₀, hH₀, h₀0, h₀1⟩ := h₀₁
  obtain ⟨H₁, hH₁, h₁0, h₁1⟩ := h₁₂
  set H : ℝ → ℝ → Space := fun t s => if s ≤ 1 / 2 then H₀ t (2 * s) else H₁ t (2 * s - 1)
    with hHdef
  -- The curve at a time `s ≤ 1/2` is a stage of `H₀`, and at a time `s ≥ 1/2` one of `H₁`.
  have hlo : ∀ s : ℝ, s ≤ 1 / 2 → (fun t => H t s) = fun t => H₀ t (2 * s) := by
    intro s hs
    funext t
    simp only [hHdef, ite_eq_left hs]
  have hhi : ∀ s : ℝ, 1 / 2 ≤ s → (fun t => H t s) = fun t => H₁ t (2 * s - 1) := by
    intro s hs
    funext t
    rcases hs.lt_or_eq with hs | rfl
    · simp only [hHdef, ite_eq_right (not_le.2 hs)]
    · norm_num [hHdef, h₀1, h₁0]
  have hmem₀ : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have hmem₁ : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  -- Every property of a single stage follows from the corresponding stage of `H₀` or `H₁`.
  have stage : ∀ (P : (ℝ → Space) → Prop), (∀ s ∈ Icc (0 : ℝ) 1, P fun t => H₀ t s) →
      (∀ s ∈ Icc (0 : ℝ) 1, P fun t => H₁ t s) → ∀ s ∈ Icc (0 : ℝ) 1, P fun t => H t s := by
    intro P hP₀ hP₁ s hs
    rcases le_total s (1 / 2) with h | h
    · rw [hlo s h]; exact hP₀ _ (hmem₀ s hs h)
    · rw [hhi s h]; exact hP₁ _ (hmem₁ s hs h)
  refine ⟨H, ⟨stage (ContDiff ℝ 1) hH₀.contDiff hH₁.contDiff, ?_, ?_,
    stage (Function.Periodic · period) hH₀.periodic hH₁.periodic,
    stage (fun c => ∀ t, deriv c t ≠ 0) hH₀.regular hH₁.regular,
    stage (InjOn · (Ico 0 period)) hH₀.injOn hH₁.injOn⟩, fun t => ?_, fun t => ?_⟩
  · exact continuousOn_concat hH₀.continuousOn hH₁.continuousOn
      (fun p hp => congrFun (hlo p.2 hp) p.1) (fun p hp => congrFun (hhi p.2 hp) p.1)
  · refine continuousOn_concat hH₀.continuousOn_deriv hH₁.continuousOn_deriv
      (fun p hp => ?_) (fun p hp => ?_)
    · simp only [hlo p.2 hp]
    · simp only [hhi p.2 hp]
  · have := congrFun (hlo 0 (by norm_num)) t
    norm_num at this
    rw [this, h₀0]
  · have := congrFun (hhi 1 (by norm_num)) t
    norm_num at this
    rw [this, h₁1]

end MathlibExt.Geometry.FaryMilnor
