/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The branch of scalar loads

Use the two source amplitudes as factors in the unknown loads. The equation for the
remaining factors has the identity as its state derivative at zero parameters. The factors
are solved for without dividing, so the second amplitude may vanish on a whole interval.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section
namespace MathlibExt.Analysis.Calculus.CoupledLoadBranch

variable {V : Type} [NormedCommRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
  {f g i : ℝ → ℝ} {r : ℝ}

private abbrev Parameters := ℝ × ℝ × ℝ

private def residual (T R J K : V →L[ℝ] V) (A : V) (k : ℝ) (w : Parameters × V × V) :=
  let p := w.1
  let x := w.2.1
  let y := w.2.2
  (x - (p.1 • J x - p.2.2 • (A * T x + k • (T x * R y))),
    y - (p.1 • K y + p.2.1 • (A * T x)))

private lemma factors (T R J K : V →L[ℝ] V) (A S Z : V) (k : ℝ) :
    ∃ z : Parameters → V × V, z 0 = (S, Z) ∧ ContDiffAt ℝ 1 z 0 ∧
      ∀ᶠ p in 𝓝 (0 : Parameters), residual T R J K A k (p, z p) = (S, Z) := by
  let F := residual T R J K A k
  let x : Parameters × V × V := (0, S, Z)
  let I := ContinuousLinearMap.inr ℝ Parameters (V × V)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F residual
    fun_prop
  have he : F ∘ I = id := by
    funext w
    simp [F, I, residual]
  have hd : (fderiv ℝ F x).comp I = ContinuousLinearMap.id ℝ (V × V) := by
    have h := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp (S, Z)
      (show HasFDerivAt I I (S, Z) from I.hasFDerivAt)
    change HasFDerivAt (F ∘ I) ((fderiv ℝ F x).comp I) (S, Z) at h
    rw [he] at h
    exact h.unique (hasFDerivAt_id _)
  have hi : ((fderiv ℝ F x).comp I).IsInvertible := by
    rw [hd]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  refine ⟨hF.implicitFunction one_ne_zero hi, hF.implicitFunction_apply_self one_ne_zero hi,
    hF.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  have h0 : F x = (S, Z) := congrFun he (S, Z)
  exact (hF.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ h => h.trans h0

omit [CompleteSpace V] in
private lemma unscale (T R J K : V →L[ℝ] V) (A S Z : V) (k : ℝ) (p : Parameters) (w : V × V)
    (h : residual T R J K A k (p, w) = (S, Z)) :
    let P := p.2.1 • w.1
    let Q := p.2.2 • w.2
    P = p.2.1 • S + p.1 • J P - p.2.2 • (A * T P) - k • (T P * R Q) ∧
    Q = p.2.2 • (Z + A * T P) + p.1 • K Q := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  subst S Z
  simp only [map_smul, mul_smul_comm, smul_mul_assoc]
  constructor <;> module

/-- In a real commutative Banach algebra let `T,R` return the scalar values and `J,K` the
transport terms, all continuous linear functions of the two loads. For `C¹` amplitudes
`f,g,i` on `[0,r]`, zero at zero with `r > 0`, the coupled load equations have a `C¹` branch
on a smaller closed right interval. Both loads start at zero and the first has right derivative
`g'(0) S`. Here `A` is the interaction weight, `S,Z` the sources and `k` a scalar. -/
public theorem loads (T R J K : V →L[ℝ] V) (A S Z : V) (k : ℝ)
    (hr : 0 < r) (hf : ContDiffOn ℝ 1 f (Icc 0 r)) (hg : ContDiffOn ℝ 1 g (Icc 0 r))
    (hi : ContDiffOn ℝ 1 i (Icc 0 r)) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hi0 : i 0 = 0) :
    ∃ s ∈ Ioc 0 r, ∃ P Q : ℝ → V, ContDiffOn ℝ 1 P (Icc 0 s) ∧ ContDiffOn ℝ 1 Q (Icc 0 s) ∧
      P 0 = 0 ∧ Q 0 = 0 ∧ HasDerivWithinAt P (derivWithin g (Ici 0) 0 • S) (Ici 0) 0 ∧
      ∀ μ ∈ Icc 0 s,
        P μ = g μ • S + f μ • J (P μ) - i μ • (A * T (P μ)) - k • (T (P μ) * R (Q μ)) ∧
        Q μ = i μ • (Z + A * T (P μ)) + f μ • K (Q μ) := by
  obtain ⟨w, hw, hc, he⟩ := factors T R J K A S Z k
  let p := fun μ => (f μ, g μ, i μ)
  have hp : ContDiffOn ℝ 1 p (Icc 0 r) := hf.prodMk (hg.prodMk hi)
  have hp0 : p 0 = 0 := by simp [p, hf0, hg0, hi0]
  have h0 := left_mem_Icc.mpr hr.le
  have ht : Tendsto p (𝓝[≥] 0) (𝓝 0) := by
    rw [← hp0]
    exact (hp.continuousOn 0 h0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr)
  have hm : ∀ᶠ μ in 𝓝[≥] (0 : ℝ), μ ∈ Icc 0 r ∧ ContDiffAt ℝ 1 w (p μ) ∧
      residual T R J K A k (p μ, w (p μ)) = (S, Z) :=
    (eventually_mem_set.mpr (Icc_mem_nhdsGE hr)).and
      (ht.eventually ((hc.eventually (by simp)).and he))
  obtain ⟨s, hs, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hm
  have hsr : s ≤ r := (h (right_mem_Icc.mpr hs.le)).1.2
  let z := w ∘ p
  have hz : ContDiffOn ℝ 1 z (Icc 0 s) := fun μ hμ =>
    (h hμ).2.1.comp_contDiffWithinAt μ ((hp.mono (Icc_subset_Icc_right hsr)) μ hμ)
  let P := fun μ => g μ • (z μ).1
  let Q := fun μ => i μ • (z μ).2
  refine ⟨s, ⟨hs, hsr⟩, P, Q, (hg.mono (Icc_subset_Icc_right hsr)).smul hz.fst,
    (hi.mono (Icc_subset_Icc_right hsr)).smul hz.snd, by simp [P, hg0], by simp [Q, hi0],
    ?_, fun μ hμ => unscale T R J K A S Z k (p μ) (z μ) (h hμ).2.2⟩
  have hgd := ((hg 0 h0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr)).differentiableWithinAt
    one_ne_zero
  have hzd := ((hz.fst 0 (left_mem_Icc.mpr hs.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE hs)).differentiableWithinAt one_ne_zero
  simpa only [P, z, Function.comp_apply, hp0, hw, hg0, zero_smul, add_zero, zero_add]
    using! hgd.hasDerivWithinAt.smul hzd.hasDerivWithinAt

/-- A `C¹` function on `[0,r]`, `r > 0`, with positive right derivative at zero is strictly
increasing on a smaller closed interval of positive length. -/
public lemma increasing (hr : 0 < r) (hf : ContDiffOn ℝ 1 f (Icc 0 r))
    (hd : 0 < derivWithin f (Ici 0) 0) : ∃ s ∈ Ioc 0 r, StrictMonoOn f (Icc 0 s) := by
  have h0 := left_mem_Icc.mpr hr.le
  have hh := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hr) le_rfl 0 h0)
    |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr)
  have he : derivWithin f (Icc 0 r) 0 = derivWithin f (Ici 0) 0 := by
    have hg := ((hf 0 h0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hr)).differentiableWithinAt
      one_ne_zero
    exact (hg.hasDerivWithinAt.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hr _ h0)
  have hmem : ∀ᶠ x in 𝓝[≥] (0 : ℝ), x ∈ Icc 0 r ∧ 0 < derivWithin f (Icc 0 r) x :=
    (eventually_mem_set.mpr (Icc_mem_nhdsGE hr)).and (hh (lt_mem_nhds (he.symm ▸ hd)))
  obtain ⟨s, hs, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem
  have hsr := (h (right_mem_Icc.mpr hs.le)).1.2
  have hsub : Icc 0 s ⊆ Icc 0 r := Icc_subset_Icc_right hsr
  refine ⟨s, ⟨hs, hsr⟩, strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.continuousOn.mono hsub) ?_⟩
  intro x hx
  have hn := mem_of_superset (mem_interior_iff_mem_nhds.mp hx) hsub
  rw [← derivWithin_of_mem_nhds hn]
  exact (h (interior_subset hx)).2

/-- For `r > 0`, a strictly increasing continuous response starting at zero on `[0,r]` has
`f r > 0` and a strictly increasing right inverse on `(0, f r)` with values in `(0,r)`. -/
public lemma inverse (hr : 0 < r) (h0 : f 0 = 0) (hc : ContinuousOn f (Icc 0 r))
    (hm : StrictMonoOn f (Icc 0 r)) : 0 < f r ∧ ∃ b : ℝ → ℝ, StrictMonoOn b (Ioo 0 (f r)) ∧
      ∀ y ∈ Ioo 0 (f r), b y ∈ Ioo 0 r ∧ f (b y) = y := by
  have hl := left_mem_Icc.mpr hr.le
  have hu := right_mem_Icc.mpr hr.le
  have hp := hm hl hu hr
  rw [h0] at hp
  have h (y : ℝ) (hy : y ∈ Ioo 0 (f r)) : ∃ x ∈ Ioo 0 r, f x = y := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hr.le hc
      (show y ∈ Icc (f 0) (f r) by rw [h0]; exact Ioo_subset_Icc_self hy)
    refine ⟨x, ⟨(hm.lt_iff_lt hl hx).mp ?_, (hm.lt_iff_lt hx hu).mp ?_⟩, he⟩
    · rw [h0, he]; exact hy.1
    · rw [he]; exact hy.2
  choose! b hb he using h
  refine ⟨hp, b, ?_, fun y hy => ⟨hb y hy, he y hy⟩⟩
  intro x hx y hy hxy
  apply (hm.lt_iff_lt (Ioo_subset_Icc_self (hb x hx)) (Ioo_subset_Icc_self (hb y hy))).mp
  rwa [he x hx, he y hy]

end MathlibExt.Analysis.Calculus.CoupledLoadBranch
