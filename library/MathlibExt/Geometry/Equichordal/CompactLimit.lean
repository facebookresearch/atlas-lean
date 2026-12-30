/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Equichordal.Boundary
public import MathlibExt.Geometry.Equichordal.Recovery
import MathlibExt.Analysis.Complex.NormalFamilies
import Mathlib.Tactic

/-!
# Compact limit of the alternating analytic profiles

The first step gives a uniform bound which is independent of the iteration count.
Montel's theorem gives a locally uniformly convergent subsequence. The axis values and
hence the limiting mass come from the geometric comparison, not an interchange of limits.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet

variable (P : Profiles)

private lemma iterations : ∃ F : ℕ → Bool → ℂ → ℂ,
    (∀ n j, Admissible P.A (P.β j) (F n j)) ∧
    (∀ n j, Transforms (fun z => chord P.A z - F n (!j) z) (F (n + 1) j)) := by
  let S := {f : Bool → ℂ → ℂ // ∀ j, Admissible P.A (P.β j) (f j)}
  have le (j) : P.β j ≤ P.A := by linarith [P.total j, P.mass_pos (!j)]
  let seed : S := ⟨fun j => chord (P.β j), fun j => admissible_seed (P.mass_pos j) (le j)⟩
  have update (f : S) :
      ∃ g : S, ∀ j, Transforms (fun z => chord P.A z - f.val (!j) z) (g.val j) := by
    have hc j := (f.property (!j)).complement P.length_pos
    have hm j : 1 < P.A - P.β (!j) := by linarith [P.total j, P.mass_pos j]
    choose g hg using fun j => (hc j).transform (hm j)
    refine ⟨⟨g, fun j => ?_⟩, hg⟩
    have h := (hg j).admissible (hc j) (one_pos.trans (hm j))
      (sub_le_self _ (P.mass_pos (!j)).le)
    rwa [show P.A - P.β (!j) - 1 = P.β j by linarith [P.total j]] at h
  choose next hn using update
  let seq : ℕ → S := fun n => next^[n] seed
  refine ⟨fun n => (seq n).val, fun n => (seq n).property, ?_⟩
  intro n j
  simpa only [seq, Function.iterate_succ_apply'] using hn (seq n) j

private lemma axis_limit {F : ℕ → Bool → ℂ → ℂ}
    (hf : ∀ n j, Admissible P.A (P.β j) (F n j))
    (ht : ∀ n j, Transforms (fun z => chord P.A z - F n (!j) z) (F (n + 1) j))
    (j s : Bool) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => F n j (I * p)) atTop (𝓝 (-(I * ↑(P.R j s p)))) := by
  let r n k := height (F n k)
  have pos n k y (hy : 0 < y) : 0 < r n k y := neg_pos.mpr
    ((hf n k).low (P.mass_pos k) (by simpa [upperHalfPlaneSet] using hy))
  have hm k : 0 < P.A - P.β k := by linarith [P.total k, P.mass_pos (!k)]
  have hc n k := (hf n k).complement P.length_pos
  have he n k (y : ℝ) : height (fun z => chord P.A z - F n k z) y =
      P.A / √(1 + y ^ 2) - r n k y := by
    simp [height, r, chord_axis, add_comm]
  have mo n k : MonotoneOn (fun y => y * (P.A / √(1 + y ^ 2) - r n k y)) (Ioi 0) := by
    simpa only [he] using (hc n k).monotone (hm k)
  have step n k y (hy : 0 < y) :
      let q := y + (r (n + 1) k y)⁻¹
      r (n + 1) k y + r n (!k) q = P.A / √(1 + q ^ 2) := by
    have hh := ((ht n k).axis (hc n (!k)) (hm (!k)) hy).2
    rw [he] at hh
    exact eq_sub_iff_add_eq.mp hh.symm
  have hlim := P.recover r pos mo step (fun k => (hf 0 k).mass) j s p hp
  exact (hlim.ofReal.const_mul I).neg.congr' (Eventually.of_forall fun n =>
    ((hf n j).axis hp).symm)

open MathlibExt.Analysis.Complex.NormalFamilies

private lemma compact_limit {F : ℕ → ℂ → ℂ} {A m C : ℝ} (hc : 0 < C)
    (hf : ∀ n, Admissible A m (F n)) (hb : ∀ n z, z ∈ U → ‖F n z‖ ≤ C) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ z ∈ U, G (-conj z) = -conj (G z)) ∧
      (∀ z ∈ U, ∀ b, weight b z (G z) ∈ Icc 0 (weight b z (chord A z))) ∧
      ∀ z ∈ U, ∀ a, Tendsto (fun n => F n z) atTop (𝓝 a) → G z = a := by
  obtain ⟨φ, hφ, G, hd, hl⟩ := montel isOpen_upperHalfPlaneSet F
    (fun n => (hf n).hol.differentiableOn)
    (isLocallyUniformlyBoundedOn_of_forall_norm_le isOpen_upperHalfPlaneSet hc.le hb)
  refine ⟨G, hd.analyticOnNhd isOpen_upperHalfPlaneSet, ?_, ?_, fun _ hz _ ht =>
    tendsto_nhds_unique (hl.tendsto_at hz) (ht.comp hφ.tendsto_atTop)⟩
  · intro z hz
    have hu : -conj z ∈ U := by simpa [upperHalfPlaneSet] using hz
    exact tendsto_nhds_unique_of_eventuallyEq (hl.tendsto_at hu)
      (continuous_conj.continuousAt.tendsto.comp (hl.tendsto_at hz)).neg
      (Eventually.of_forall fun n => (hf (φ n)).symm z hz)
  · intro z hz b
    have hw : Continuous (weight b z) := continuous_im.comp
      (continuous_const.mul continuous_id) |>.neg
    exact isClosed_Icc.mem_of_tendsto ((hw.tendsto _).comp (hl.tendsto_at hz))
      (Eventually.of_forall fun n => (hf (φ n)).range z hz b)

/-- For signed geometric profiles and either center, an admissible function of the
corresponding mass recovers both signed heights at every positive imaginary argument. -/
public theorem Profiles.analytic_profile (j : Bool) :
    ∃ G, Admissible P.A (P.β j) G ∧ ∀ s (p : ℝ), 0 < p → G (I * p) = -(I * ↑(P.R j s p)) := by
  obtain ⟨F, hf, ht⟩ := iterations P
  have ha := P.length_pos
  have hm : 0 < P.A - P.β (!j) := by linarith [P.total j, P.mass_pos j]
  obtain ⟨G, hd, hs, hb, he⟩ := compact_limit (by positivity : 0 < 16 * P.A ^ 3)
    (fun n => hf (n + 1) j) (fun n _ hz => (ht n j).bound
      ((hf n (!j)).complement ha) hm (sub_le_self _ (P.mass_pos (!j)).le) hz)
  have eq (s : Bool) (p : ℝ) (hp : 0 < p) : G (I * p) = -(I * ↑(P.R j s p)) :=
    he _ (by simpa [upperHalfPlaneSet] using hp) _
      ((axis_limit P hf ht j s hp).comp (tendsto_add_atTop_nat 1))
  refine ⟨G, ⟨hd, hs, hb, (P.limit j false).congr' ?_⟩, eq⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  simp [eq false p hp]

end

end MathlibExt.Geometry.Equichordal
