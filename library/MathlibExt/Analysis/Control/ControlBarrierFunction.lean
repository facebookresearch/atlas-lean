/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Control barrier functions and the minimal safety filter

For an admissible feedback, the barrier along an integral curve cannot cross any strictly negative
level downward: its derivative at such a level is strictly positive. We use the strict comparison
lemma that also underlies Mathlib's Grönwall bound. When the admissible set is nonempty, the
safety filter is the projection of the nominal input onto the admissible half-space, obtained by
correcting only in the direction of its normal.

## References

* Aaron D. Ames, Samuel Coogan, Magnus Egerstedt, Gennaro Notomista, Koushil Sreenath and
  Paulo Tabuada, *Control Barrier Functions: Theory and Applications*, 2019 18th European Control
  Conference (ECC), pp. 3420–3431, §II, Definitions 1–2, (10), Theorem 2 (the safety conclusion),
  and (CBF-QP). https://doi.org/10.23919/ECC.2019.8796030

The scalar comparison here does not require the nonvanishing boundary gradient in Theorem 2.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace MathlibExt.Analysis.Control

-- Compare against a constant strictly between the putative negative endpoint and zero.
private theorem nonneg_of_barrier_on_Icc {η η' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hη : ∀ s ∈ Icc 0 t, HasDerivWithinAt η (η' s) (Icc 0 t) s)
    (h₀ : 0 ≤ η 0) (hpos : ∀ s ∈ Ico 0 t, η s < 0 → 0 < η' s) : 0 ≤ η t := by
  by_contra! hneg
  let c := -η t / 2
  have hc : 0 < c := half_pos (neg_pos.mpr hneg)
  have hright (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt (fun r ↦ -η r) (-η' s) (Ici s) s := by
    refine ((hη s (Ico_subset_Icc_self hs)).neg.mono
      (Icc_subset_Icc_left hs.1)).congr_set ?_
    filter_upwards [Iic_mem_nhds hs.2] with r hr
    exact ⟨And.left, fun h ↦ ⟨h, hr⟩⟩
  have hle : -η t ≤ c :=
    image_le_of_deriv_right_lt_deriv_boundary
      (fun s hs ↦ (hη s hs).neg.continuousWithinAt) hright
      ((neg_nonpos.mpr h₀).trans hc.le) (fun s ↦ hasDerivAt_const s c)
      (fun s hs heq ↦ by
        change -η s = c at heq
        exact neg_lt_zero.mpr (hpos s hs (by linarith))) ⟨ht, le_rfl⟩
  linarith [show c = -η t / 2 from rfl]

-- A feasible point with a nonnegative cross term gives a strict minimum off that point.
private theorem minimizes_halfSpace {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a u₀ : U) (b : ℝ) :
    let K := {u : U | b ≤ ⟪a, u⟫_ℝ}
    let p := u₀ + (max 0 (b - ⟪a, u₀⟫_ℝ) / ‖a‖ ^ 2) • a
    ∀ u : U, (u ∈ K ∧ IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2 / 2) K u) ↔
      (a ≠ 0 ∨ u₀ ∈ K) ∧ u = p := by
  dsimp only
  let K := {u : U | b ≤ ⟪a, u⟫_ℝ}
  let c := max 0 (b - ⟪a, u₀⟫_ℝ) / ‖a‖ ^ 2
  let p := u₀ + c • a
  have hp (ha : a ≠ 0 ∨ u₀ ∈ K) : p ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪p - u₀, v - p⟫_ℝ := by
    by_cases h₀ : u₀ ∈ K
    · have h : b ≤ ⟪a, u₀⟫_ℝ := h₀
      have hp₀ : p = u₀ := by simp [p, c, max_eq_left (sub_nonpos.mpr h)]
      simp [hp₀, h₀]
    · have ha' := ha.resolve_right h₀
      have hd : 0 < b - ⟪a, u₀⟫_ℝ := sub_pos.mpr (lt_of_not_ge h₀)
      have hc : 0 ≤ c := div_nonneg (le_max_left _ _) (sq_nonneg _)
      have hmul : c * ‖a‖ ^ 2 = b - ⟪a, u₀⟫_ℝ := by
        dsimp [c]
        rw [max_eq_right hd.le, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha'))]
      have hpa : ⟪a, p⟫_ℝ = b := by
        change ⟪a, u₀ + c • a⟫_ℝ = b
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hmul]
        exact add_sub_cancel _ _
      refine ⟨hpa.ge, fun v hv ↦ ?_⟩
      have hv' : b ≤ ⟪a, v⟫_ℝ := hv
      rw [show p - u₀ = c • a from add_sub_cancel_left _ _, real_inner_smul_left,
        inner_sub_right, hpa]
      exact mul_nonneg hc (sub_nonneg.mpr hv')
  have hgap (ha : a ≠ 0 ∨ u₀ ∈ K) (v : U) (hv : v ∈ K) :
      ‖p - u₀‖ ^ 2 + ‖v - p‖ ^ 2 ≤ ‖v - u₀‖ ^ 2 := by
    conv_rhs => rw [← sub_add_sub_cancel v p u₀, add_comm, norm_add_sq_real]
    linarith [(hp ha).2 v hv]
  intro u
  change (u ∈ K ∧ IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2 / 2) K u) ↔
    (a ≠ 0 ∨ u₀ ∈ K) ∧ u = p
  constructor
  · rintro ⟨hu, hmin⟩
    have ha : a ≠ 0 ∨ u₀ ∈ K := by
      by_cases h : a = 0
      · right
        simpa [K, h] using hu
      · exact Or.inl h
    have hmin' : ‖u - u₀‖ ^ 2 / 2 ≤ ‖p - u₀‖ ^ 2 / 2 := isMinOn_iff.mp hmin p (hp ha).1
    have hzero : ‖u - p‖ ^ 2 = 0 := le_antisymm (by linarith [hgap ha u hu]) (sq_nonneg _)
    exact ⟨ha, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨(hp ha).1, isMinOn_iff.mpr fun v hv ↦ by
      linarith [hgap ha v hv, sq_nonneg ‖v - p‖]⟩

/-- **Control barrier functions keep the safe set forward invariant and give a minimal safety
filter.** Let `E` and `U` be finite-dimensional real inner product spaces, `D ⊆ E` be open, and
`f : E → E` and `g : E → (U →L[ℝ] E)` be locally Lipschitz on `D`. Let `h : E → ℝ` be `C¹` on `D`
and `α : ℝ → ℝ` be strictly increasing with `α(0) = 0`. An input `u` is admissible at `x` if
$Dh(x)(f(x)+g(x)u) \ge -\alpha(h(x))$. Write $C = \{x \in D : h(x) \ge 0\}$.

1. If `k : E → U` is locally Lipschitz on `D` and admissible at every `x ∈ D`, every integral
   curve of $\dot x = f(x)+g(x)k(x)$ in `D` on an interval containing time zero and starting in
   `C` stays in `C` for all nonnegative times of that interval.
2. At each `x ∈ D`, let `a` be the Riesz vector of $L_g h(x)=Dh(x)\circ g(x)$ and
   $b=-\alpha(h(x))-Dh(x)f(x)$. For nominal input $u_0$, a point is an admissible minimizer
   of $\|u-u_0\|^2/2$ exactly when $a\ne 0$ or $u_0$ is admissible, and the point equals
   $u_0 + (\max(0,b-\langle a,u_0\rangle)/\|a\|^2)a$. If `a = 0`, division by zero is
   totalized as zero: the filter returns $u_0$ if admissible, and otherwise there is no admissible
   minimizer.

See Ames, Coogan, Egerstedt, Notomista, Sreenath and Tabuada, *Control Barrier Functions: Theory
and Applications*, ECC 2019, §II, Definitions 1–2, (10), Theorem 2 (safety only), and (CBF-QP).
The comparison needs neither Lipschitz continuity of `α` nor a nonvanishing boundary gradient,
and does not address regularity of the pointwise filter. -/
theorem control_barrier_forward_invariant_and_filter
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {D : Set E} (hD : IsOpen D) {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ}
    {α : ℝ → ℝ} (_hf : LocallyLipschitzOn D f) (_hg : LocallyLipschitzOn D g)
    (hh : ContDiffOn ℝ 1 h D) (hα : StrictMono α) (hα₀ : α 0 = 0) :
    let C := {x ∈ D | 0 ≤ h x}
    let K := fun x ↦ {u : U | -α (h x) ≤ fderiv ℝ h x (f x + g x u)}
    (∀ k : E → U, LocallyLipschitzOn D k → (∀ x ∈ D, k x ∈ K x) →
      ∀ (I : Set ℝ), OrdConnected I → 0 ∈ I → ∀ γ : ℝ → E,
        IsIntegralCurveOn γ (fun _ x ↦ f x + g x (k x)) I → MapsTo γ I D →
        γ 0 ∈ C → MapsTo γ (I ∩ Ici 0) C) ∧
    (∀ x ∈ D, ∀ u₀ : U,
      let a := (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ h x).comp (g x))
      let b := -α (h x) - fderiv ℝ h x (f x)
      let p := u₀ + (max 0 (b - ⟪a, u₀⟫_ℝ) / ‖a‖ ^ 2) • a
      ∀ u : U, (u ∈ K x ∧ IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2 / 2) (K x) u) ↔
        (a ≠ 0 ∨ u₀ ∈ K x) ∧ u = p) := by
  dsimp only
  constructor
  · intro k _ hk I hI hI₀ γ hγ hγD h₀ t ht
    have hsub : Icc 0 t ⊆ I := hI.out hI₀ ht.1
    have hbar (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivWithinAt (fun r ↦ h (γ r))
          (fderiv ℝ h (γ s) (f (γ s) + g (γ s) (k (γ s)))) (Icc 0 t) s :=
      ((hh.differentiableOn_one _ (hγD (hsub hs))).differentiableAt
        (hD.mem_nhds (hγD (hsub hs)))).hasFDerivAt.comp_hasDerivWithinAt s (hγ.mono hsub s hs)
    refine ⟨hγD ht.1, nonneg_of_barrier_on_Icc ht.2 hbar h₀.2 ?_⟩
    intro s hs hsneg
    have hsD := hγD (hsub (Ico_subset_Icc_self hs))
    have hαneg : α (h (γ s)) < 0 := hα₀ ▸ hα hsneg
    exact (neg_pos.mpr hαneg).trans_le (hk _ hsD)
  · intro x _ u₀
    let L := (fderiv ℝ h x).comp (g x)
    let a := (InnerProductSpace.toDual ℝ U).symm L
    let b := -α (h x) - fderiv ℝ h x (f x)
    have hK : {u : U | -α (h x) ≤ fderiv ℝ h x (f x + g x u)} =
        {u : U | b ≤ ⟪a, u⟫_ℝ} := by
      ext u
      change (-α (h x) ≤ fderiv ℝ h x (f x + g x u)) ↔ b ≤ ⟪a, u⟫_ℝ
      rw [map_add, InnerProductSpace.toDual_symm_apply]
      change _ ↔ -α (h x) - fderiv ℝ h x (f x) ≤ fderiv ℝ h x (g x u)
      exact sub_le_iff_le_add'.symm
    rw [hK]
    exact minimizes_halfSpace a u₀ b

end MathlibExt.Analysis.Control
