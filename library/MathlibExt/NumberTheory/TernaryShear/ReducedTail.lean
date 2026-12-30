/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.EscapingColumns
public import MathlibExt.NumberTheory.TernaryShear.ClosedGap
import Mathlib.Tactic.Linarith

/-!
# Compact reduction along a transverse shear

For an invertible transverse frame assume a positive gap on integral
columns with all coordinates nonzero. Transversality excludes short
nonzero columns in the coordinate planes at late times. Reduce the
resulting separated frames into a compact set. Every limit along a
subsequence has the gap on all nonzero integral columns.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

/-- A gap on columns with no zero coordinate, in the original frame. -/
def RestrictedGap (ε : ℝ) (A : Mat) : Prop :=
  ∀ n : IVec, Full n → ε ≤ |value (form A) (embed n)|

/-- Frames obtained by reducing a forward sequence of shears with
unit time steps into a compact set at fixed absolute determinant. -/
structure ReducedTail (A : Mat) (Δ : ℝ) where
  time : ℕ → ℝ
  unbounded : Tendsto time atTop atTop
  step : ∀ i, time (i + 1) = 1 + time i
  change : ℕ → Change
  box : Set Mat
  compact : IsCompact box
  det : ∀ x ∈ box, |x.det| = Δ
  mem : ∀ i, move (time i) (change i) A ∈ box

variable {A x : Mat} {Δ ε δ : ℝ}

private theorem late_separated (ha : Transverse A) (hg : RestrictedGap ε A)
    (he : 3 * δ ^ 2 < ε) :
    ∀ᶠ i : ℕ in atTop, Separated δ (U i * A) := by
  by_contra h
  obtain ⟨φ, hφ, hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  simp only [Separated, not_forall, not_le, exists_prop, ← mulVec_mulVec] at hb
  choose n hn hs using hb
  have hmem (i) : U (φ i) *ᵥ A *ᵥ embed (n i) ∈ Metric.closedBall 0 δ :=
    mem_closedBall_zero_iff.mpr (hs i).le
  obtain ⟨z, _, ψ, hψ, hz⟩ := (isCompact_closedBall (0 : Vec) δ).tendsto_subseq hmem
  have ht : Tendsto (fun i => (φ (ψ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hφ.comp hψ.tendsto_atTop)
  obtain ⟨i, hi⟩ := (ha.eventually_full ht (fun i => hn (ψ i)) hz).exists
  have h1 := hg _ hi
  rw [← form_U_mul (φ (ψ i)), form, value_pull, ← mulVec_mulVec] at h1
  have h2 := h1.trans (value_bound _)
  nlinarith [hs (ψ i), norm_nonneg (U (φ (ψ i)) *ᵥ A *ᵥ embed (n (ψ i)))]

/-- An invertible transverse frame with a positive restricted gap admits
a reduced tail at its absolute determinant. -/
theorem reduce_tail (hd : 0 < Δ) (hdA : |A.det| = Δ) (ha : Transverse A)
    (he : 0 < ε) (hg : RestrictedGap ε A) : Nonempty (ReducedTail A Δ) := by
  obtain ⟨δ, hp, hs⟩ := separation_scale he
  obtain ⟨N, hn⟩ := eventually_atTop.mp (late_separated ha hg hs)
  obtain ⟨K, hk, hk', hr⟩ := bounded_basis hd hp
  have h (i : ℕ) : ∃ γ, move (↑(i + N)) γ A ∈ K :=
    hr _ (by simpa [det_mul] using hdA) (hn _ (Nat.le_add_left N i))
  choose γ hγ using h
  refine ⟨fun i => ↑(i + N), tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N),
    ?_, γ, K, hk, hk', hγ⟩
  intro i
  push_cast
  ring

namespace ReducedTail

variable (d : ReducedTail A Δ)

/-- The representative at index `i`. -/
def frame (i : ℕ) : Mat := move (d.time i) (d.change i) A

/-- Change of integral basis from index `i` to its successor. -/
def transition (i : ℕ) : Change := (d.change i)⁻¹ * d.change (i + 1)

/-- In a reduced tail, a shear at time one followed by the integral basis change
`d.transition i` takes frame `i` to frame `i + 1`. -/
theorem next (i : ℕ) : d.frame (i + 1) = move 1 (d.transition i) (d.frame i) := by
  rw [frame, frame, move_move, d.step, transition, mul_inv_cancel_left]

/-- With positive absolute determinant the changes between successive
representatives range over a finite set. -/
theorem finite_transitions (hd : 0 < Δ) : (range d.transition).Finite := by
  let f := fun p : Mat × Mat => p.1⁻¹ * U (-1) * p.2
  have hc : ContinuousOn f (d.box ×ˢ d.box) := by
    intro p hp
    have hu := unit_of_det hd (d.det _ hp.1)
    exact (((continuousAt_inv hu).comp continuousAt_fst).mul continuousAt_const
      |>.mul continuousAt_snd).continuousWithinAt
  apply (finite_changes ((d.compact.prod d.compact).image_of_continuousOn hc)).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨(d.frame i, d.frame (i + 1)), ⟨d.mem i, d.mem _⟩, ?_⟩
  have hu : IsUnit (d.frame i).det := unit_of_det hd (d.det _ (d.mem i))
  dsimp only [f]
  rw [d.next, move, ← mul_assoc, ← mul_assoc, mul_assoc _ (U (-1)), U_mul, neg_add_cancel,
    U_zero, mul_one, nonsing_inv_mul _ hu, one_mul]

/-- For a transverse initial frame with a restricted gap, every limit
along indices tending to infinity belongs to the full gap set. -/
theorem limit (ha : Transverse A) (hg : RestrictedGap ε A) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (h : Tendsto (d.frame ∘ φ) atTop (𝓝 x)) :
    x ∈ frames Δ ε := by
  refine ⟨d.det x (d.compact.isClosed.mem_of_tendsto h (.of_forall fun i => d.mem _)), ?_⟩
  intro n hn
  let m := fun i => (d.change (φ i)).val *ᵥ n
  have heq (i) : d.frame (φ i) *ᵥ embed n = U (d.time (φ i)) *ᵥ A *ᵥ embed (m i) := by
    unfold m
    rw [frame, move, ← mulVec_mulVec, ← mulVec_mulVec, embed_mul]
    rfl
  have ht := tendsto_vec h (tendsto_const_nhds (x := embed n))
  have hf := ha.eventually_full (d.unbounded.comp hφ) (fun i => change_ne_zero (d.change (φ i)) hn)
    (ht.congr heq)
  rw [form, value_pull]
  have hc : Continuous (value J) := continuous_value continuous_const continuous_id
  apply ge_of_tendsto (((hc.tendsto _).comp ht).abs)
  filter_upwards [hf] with i hi
  change ε ≤ |value J (d.frame (φ i) *ᵥ embed n)|
  rw [heq, mulVec_mulVec, ← value_pull, show pull J _ = _ from form_U_mul _ _]
  exact hg _ hi

end ReducedTail

end MathlibExt.NumberTheory.TernaryShear
