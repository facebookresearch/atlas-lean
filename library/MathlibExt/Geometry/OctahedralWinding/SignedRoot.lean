/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.BoxWinding
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
# Extending the sign of a defining function

On an open subset of real three-space, add a smooth imaginary cutoff to
the smooth local defining function. Choose the cutoff nonzero at every
zero of that function in the open set and zero off a closed subset of
the open set. The squared phase is one outside that closed subset within
the domain, so it extends by one to the whole space. A continuous square
root agrees locally with one of the two smooth branches. Its real part
vanishes exactly at the zeros of the local defining function in the
open set.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

private lemma branch_sign {x : Coord 3} {g w : Coord 3 → ℂ} (hg : ContinuousAt g x)
    (hw : ContinuousAt w x) (hn : w x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, g y ^ 2 = w y ^ 2) :
    g =ᶠ[𝓝 x] w ∨ g =ᶠ[𝓝 x] (fun y => -w y) := by
  by_cases h : g x = w x
  · left
    have hd : g x ≠ -w x := by rw [h]; exact neg_ne_self.mpr hn |>.symm
    filter_upwards [he, (hg.ne_iff_eventually_ne hw.neg).mp hd] with y hy hne
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_right hne
  · right
    filter_upwards [he, (hg.ne_iff_eventually_ne hw).mp h] with y hy hne
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_left hne

private lemma real_phase {r : ℝ} (hr : r ≠ 0) :
    NormedSpace.normalize (r : ℂ) ^ 2 = 1 := by
  rw [NormedSpace.normalize, Complex.real_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, inv_pow, sq_abs,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr), Complex.ofReal_one]

variable {U K : Set (Coord 3)} {d b : Coord 3 → ℝ}

private lemma phase_root (ho : IsOpen U) (hc : IsClosed K) (hK : K ⊆ U)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ d x) (hb : ContDiff ℝ ∞ b)
    (h0 : ∀ x ∈ U, d x = 0 → b x ≠ 0) (hout : ∀ x ∉ K, b x = 0) :
    ∃ g : Coord 3 → ℂ, Continuous g ∧
      (∀ x ∈ U, g x ^ 2 = NormedSpace.normalize (↑(d x) + ↑(b x) * Complex.I : ℂ) ^ 2) ∧
      ∀ x ∉ K, g x ^ 2 = 1 := by
  classical
  let w (x) : ℂ := ↑(d x) + ↑(b x) * Complex.I
  let z (x) := if x ∈ U then NormedSpace.normalize (w x) ^ 2 else 1
  have hn (x) (hx : x ∈ U) : w x ≠ 0 := by
    intro h
    exact h0 x hx (by simpa [w] using congrArg Complex.re h)
      (by simpa [w] using congrArg Complex.im h)
  have he (x) (hx : x ∉ K) : z x = 1 := by
    by_cases hu : x ∈ U
    · have h : d x ≠ 0 := fun e => h0 x hu e (hout x hx)
      simpa [z, hu, w, hout x hx] using real_phase h
    simp [z, hu]
  have hz : Continuous z := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hu : x ∈ U
    · have hw : ContinuousAt w x :=
        (Complex.continuous_ofReal.continuousAt.comp (hd x hu).continuousAt).add
          ((Complex.continuous_ofReal.continuousAt.comp hb.continuous.continuousAt).mul
            continuousAt_const)
      have hp : ContinuousAt (fun y => NormedSpace.normalize (w y) ^ 2) x :=
        ((hw.norm.inv₀ (norm_ne_zero_iff.mpr (hn x hu))).smul hw).pow 2
      apply hp.congr
      filter_upwards [ho.mem_nhds hu] with y hy
      simp [z, hy]
    · apply (continuousAt_const (y := (1 : ℂ))).congr
      filter_upwards [hc.isOpen_compl.mem_nhds (mt (@hK x) hu)] with y hy
      exact (he y hy).symm
  have hne : 0 ∉ z '' univ := by
    rintro ⟨x, _, hx⟩
    by_cases hu : x ∈ U
    · exact (pow_ne_zero 2 (mt (NormedSpace.normalize_eq_zero_iff _).mp (hn x hu)))
        (by simpa only [z, hu, ite_true] using hx)
    simp [z, hu] at hx
  have hsc : IsSimplyConnected (univ : Set (Coord 3)) := by
    unfold IsSimplyConnected
    let : ContractibleSpace (univ : Set (Coord 3)) :=
      (convex_univ (𝕜 := ℝ)).contractibleSpace univ_nonempty
    infer_instance
  obtain ⟨g, hg, hg'⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    hz.continuousOn hne (by norm_num : 2 ≠ 0)
  exact ⟨g, continuousOn_univ.mp hg, fun x hx => by simp [hg', z, hx, w],
    fun x hx => (hg' x).trans (he x hx)⟩

/-- Suppose `d` is smooth on an open set `U` containing a closed set `K`.
If a smooth cutoff `b` vanishes off `K` and is nonzero at all zeros of
`d` in `U`, there is a global smooth real function with square one off
`K`. Near each point of `U` it equals `d` times a factor smooth and
nonzero at that point. We use `Complex.exists_continuousOn_pow_eq` to
choose the signs. -/
public theorem signed_root (ho : IsOpen U) (hc : IsClosed K) (hK : K ⊆ U)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ d x) (hb : ContDiff ℝ ∞ b)
    (h0 : ∀ x ∈ U, d x = 0 → b x ≠ 0) (hout : ∀ x ∉ K, b x = 0) :
    ∃ t : Coord 3 → ℝ, ContDiff ℝ ∞ t ∧
      (∀ x ∈ U, ∃ a : Coord 3 → ℝ, ContDiffAt ℝ ∞ a x ∧ a x ≠ 0 ∧
        t =ᶠ[𝓝 x] (fun y => a y * d y)) ∧ ∀ x ∉ K, t x ^ 2 = 1 := by
  obtain ⟨g, hg, hu, hk⟩ := phase_root ho hc hK hd hb h0 hout
  let t := fun x => (g x).re
  have H (x) (hx : x ∈ U) : ∃ a : Coord 3 → ℝ, ContDiffAt ℝ ∞ a x ∧ a x ≠ 0 ∧
      t =ᶠ[𝓝 x] (fun y => a y * d y) := by
    let w (y) : ℂ := ↑(d y) + ↑(b y) * Complex.I
    have hw : ContDiffAt ℝ ∞ w x :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hd x hx)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hb.contDiffAt).mul contDiffAt_const)
    have hn : w x ≠ 0 := by
      intro h
      exact h0 x hx (by simpa [w] using congrArg Complex.re h)
        (by simpa [w] using congrArg Complex.im h)
    let a (y) := ‖w y‖⁻¹
    have ha : ContDiffAt ℝ ∞ a x := (hw.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
    have ha' : a x ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hn)
    have H := branch_sign (w := fun y => NormedSpace.normalize (w y)) hg.continuousAt
      (ha.continuousAt.smul hw.continuousAt) (mt (NormedSpace.normalize_eq_zero_iff _).mp hn)
      (by filter_upwards [ho.mem_nhds hx] with y hy using hu y hy)
    rcases H with h | h
    · refine ⟨a, ha, ha', ?_⟩
      filter_upwards [h] with y hy
      simp [t, hy, NormedSpace.normalize, a, w]
    · refine ⟨-a, ha.neg, neg_ne_zero.mpr ha', ?_⟩
      filter_upwards [h] with y hy
      simp [t, hy, NormedSpace.normalize, a, w]
  refine ⟨t, contDiff_iff_contDiffAt.mpr ?_, H, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · obtain ⟨a, ha, _, he⟩ := H x hx
      exact (ha.mul (hd x hx)).congr_of_eventuallyEq he
    have h := branch_sign (w := fun _ => 1) (x := x) hg.continuousAt continuousAt_const
      one_ne_zero (by
        filter_upwards [hc.isOpen_compl.mem_nhds (mt (@hK x) hx)] with y hy
        simp [hk y hy])
    rcases h with h | h
    · exact (contDiffAt_const (c := Complex.re 1)).congr_of_eventuallyEq
        (h.fun_comp Complex.re)
    · exact (contDiffAt_const (c := Complex.re (-1))).congr_of_eventuallyEq
        (h.fun_comp Complex.re)
  · intro x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hk x hx).trans (one_pow 2).symm) with h | h <;>
      simp [t, h]

end MathlibExt.Geometry.OctahedralWinding
