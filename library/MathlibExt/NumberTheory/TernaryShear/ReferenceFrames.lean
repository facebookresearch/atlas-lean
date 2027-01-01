/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.ReducedTail
public import MathlibExt.NumberTheory.TernaryShear.IsolatedForms

/-!
# Reference frames along the reduced tail

For a transverse frame of positive absolute determinant with a positive
restricted gap, choose nearest frames with a full gap in the compact set.
Along every convergent subsequence the references approach the same limit.
There are finitely many transitions between successive reduced frames. Local
isolation at subsequential limits therefore forces the reference forms to
obey the same transition rule eventually.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear.ReducedTail

private local instance instFirstCountableTopologyMat : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

variable {A : Mat} {Δ ε : ℝ} (d : ReducedTail A Δ)

/-- A sequence of frames with a full gap approaching the same limits
as the reduced frames along indices tending to infinity. -/
structure Reference (ε : ℝ) (r : ℕ → Mat) : Prop where
  mem : ∀ i, r i ∈ frames Δ ε
  shadow : ∀ ⦃φ : ℕ → ℕ⦄ ⦃x : Mat⦄, Tendsto φ atTop atTop →
    Tendsto (d.frame ∘ φ) atTop (𝓝 x) → Tendsto (r ∘ φ) atTop (𝓝 x)

/-- For a reduced tail of a transverse frame with a restricted gap,
choose reference frames by minimizing distance in the compact set. -/
theorem reference_exists (ha : Transverse A) (hg : RestrictedGap ε A) :
    ∃ r, d.Reference ε r := by
  let S := d.box ∩ frames Δ ε
  have hk : IsCompact S := d.compact.inter_right (frames_closed _ _)
  have hn : S.Nonempty := by
    obtain ⟨y, hy, φ, hφ, ht⟩ := d.compact.tendsto_subseq d.mem
    exact ⟨y, hy, d.limit ha hg hφ.tendsto_atTop ht⟩
  have h (i) := hk.exists_isMinOn hn (f := fun z => dist z (d.frame i))
    (continuous_id.dist continuous_const).continuousOn
  choose r hr hmin using h
  refine ⟨r, fun i => (hr i).2, ?_⟩
  intro φ x hφ hx
  have hxs : x ∈ S := ⟨d.compact.isClosed.mem_of_tendsto hx (.of_forall fun i => d.mem _),
    d.limit ha hg hφ hx⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun i => dist x (d.frame (φ i))) atTop (𝓝 0) := by
    simpa only [dist_self, Function.comp_apply] using! (tendsto_const_nhds (x := x)).dist hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using ht.add ht :
      Tendsto (fun i => dist x (d.frame (φ i)) + dist x (d.frame (φ i))) atTop (𝓝 0))
    (fun _ => dist_nonneg)
  intro i
  exact (dist_triangle_right _ _ _).trans (add_le_add (hmin _ hxs) le_rfl)

variable {d} {r : ℕ → Mat}

/-- For positive determinant magnitude and gap, the forms of the reference
frames eventually transform by the changes of basis of the reduced tail. -/
theorem Reference.eventual_transition (h : d.Reference ε r) (hd : 0 < Δ) (he : 0 < ε) :
    ∀ᶠ i in atTop, form (r (i + 1)) = pull (form (r i)) (basis (d.transition i)) := by
  by_contra hn
  let := (d.finite_transitions hd).to_subtype
  have hbad : ∃ᶠ i in atTop, ∃ b : range d.transition,
      d.transition i = b.val ∧ form (r (i + 1)) ≠ pull (form (r i)) (basis b.val) :=
    (not_eventually.mp hn).mono fun i hi => ⟨⟨_, i, rfl⟩, rfl, hi⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp hbad
  obtain ⟨φ, hφ, hfail⟩ := frequently_iff_seq_forall.mp hb
  obtain ⟨x, _, ψ, hψ, hx⟩ := d.compact.tendsto_subseq (fun i => d.mem (φ i))
  let u := φ ∘ ψ
  have hu : Tendsto u atTop atTop := hφ.comp hψ.tendsto_atTop
  have hu' := (tendsto_add_atTop_nat 1).comp hu
  have hnext : Tendsto (fun i => d.frame (u i + 1)) atTop (𝓝 (move 1 b.val x)) := by
    apply (((continuous_move 1 b.val).tendsto x).comp hx).congr
    intro i
    rw [d.next, show d.transition (u i) = b.val from (hfail _).1]
    rfl
  have hr := h.shadow hu hx
  have hr' := h.shadow hu' hnext
  have hx' := (frames_closed Δ ε).mem_of_tendsto hr (.of_forall fun i => h.mem _)
  have hy' := frames_stable Δ ε hx' 1 b.val
  obtain ⟨i, hi, hi'⟩ :=
    ((hr.eventually (isolated hd he hx')).and (hr'.eventually (isolated hd he hy'))).exists
  apply (hfail (ψ i)).2
  exact (hi' (h.mem _)).trans ((form_move _ _ _).trans
    (congrArg (pull · (basis b.val)) (hi (h.mem _)).symm))

/-- In the original integral coordinates the reference forms are eventually
equal to one fixed form of a frame with the prescribed positive determinant
magnitude and positive gap. -/
theorem Reference.fixed (h : d.Reference ε r) (hd : 0 < Δ) (he : 0 < ε) :
    ∃ y ∈ frames Δ ε, ∀ᶠ i in atTop, form (r i) = pull (form y) (basis (d.change i)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventual_transition hd he)
  refine ⟨_, (frames_stable Δ ε).change (h.mem N) (d.change N)⁻¹, ?_⟩
  refine eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => rw [form_mul, ← pull_mul, basis_inv_mul, pull_one]
  | succ i hi ih =>
    rw [hN i hi, ih, ← pull_mul, ← map_mul, transition, mul_inv_cancel_left]

end MathlibExt.NumberTheory.TernaryShear.ReducedTail
