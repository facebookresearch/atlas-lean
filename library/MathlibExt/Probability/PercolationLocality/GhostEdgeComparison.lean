/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MergeHit
public import MathlibExt.Probability.PercolationLocality.InsertIntegral

/-! # The single-edge insertion inequality for two large finite clusters -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation SimpleGraph Filter
open scoped NNReal

/-- **Range of the ghost hit probability.** For nonnegative intensity, the hit weight of any
finite number of bonds lies in the interval $[0,1]$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem hitFactor_unit {h : ℝ} (hh : 0 ≤ h) (n : ℕ) : hitFactor h n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh)
    (Nat.cast_nonneg _))), sub_le_self _ (Real.exp_pos _).le⟩

private theorem hit_mono {h : ℝ} (hh : 0 ≤ h) {k n : ℕ} (hkn : k ≤ n) :
    hitFactor h k ≤ hitFactor h n := sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hkn) (neg_nonpos.mpr hh))) _

/-- **Separated incident-edge tails.** The two endpoint clusters are distinct and finite,
and each touches at least $n$ edges of the ambient graph.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def separatedIncident {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (x y : V) (n : ℕ) :
    Set (Sym2 V → Bool) := {ω | y ∉ gcluster G ω x ∧ (gcluster G ω x).Finite ∧
      (gcluster G ω y).Finite ∧ n ≤ (touching G (finiteCarrier G x ω)).card ∧
      n ≤ (touching G (finiteCarrier G y ω)).card}

private theorem mem_carrier_iff_finite {V : Type*} {G : SimpleGraph V} {x : V} {ω : Sym2 V → Bool} :
    x ∈ finiteCarrier G x ω ↔ (gcluster G ω x).Finite := by
  classical
  by_cases hf : (gcluster G ω x).Finite
  · rw [show finiteCarrier G x ω = hf.toFinset from dite_eq_left hf]
    exact ⟨fun _ => hf, fun _ => hf.mem_toFinset.mpr (self_mem_gcluster G ω x)⟩
  · rw [show finiteCarrier G x ω = ∅ from dite_eq_right hf]; simp [hf]

private theorem tail_meas {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (x y : V) (n : ℕ) : MeasurableSet (separatedIncident G x y n) := by
  classical
  have fiber (z : V) (f : Finset V → Prop) : MeasurableSet {ω | f (finiteCarrier G z ω)} := by
    have h : {ω | f (finiteCarrier G z ω)} =
        ⋃ K : Finset V, ⋃ _ : f K, {ω | finiteCarrier G z ω = K} := by
      ext ω
      exact ⟨fun hω => Set.mem_iUnion₂.mpr ⟨_, hω, rfl⟩, fun hh => by
        obtain ⟨K, hK, he⟩ := Set.mem_iUnion₂.mp hh
        change f (finiteCarrier G z ω); rw [show finiteCarrier G z ω = K from he]; exact hK⟩
    rw [h]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iUnion fun _ => measurable_carrier_eq G z K
  have hF z : MeasurableSet {ω | (gcluster G ω z).Finite} := by
    simp_rw [← mem_carrier_iff_finite]; exact fiber z (z ∈ ·)
  exact (measurable_connected G x y).compl.inter ((hF x).inter ((hF y).inter
    ((fiber x (fun K => n ≤ (touching G K).card)).inter
      (fiber y (fun K => n ≤ (touching G K).card)))))

/-- **Measurability of the endpoint hit weight.** On a countable locally finite graph the sum of
hit weights of the two endpoint carriers is a measurable function of the bond configuration
$\omega$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_pairHit {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (h : ℝ) (x y : V) : Measurable (pairHit G h x y) := by
  classical
  have hm (u : V) : Measurable fun ω => hitFactor h (touching G (finiteCarrier G u ω)).card :=
    measurable_on_carrier G u (fun K _ => hitFactor h (touching G K).card) fun _ => measurable_const
  exact (hm x).add (Measurable.ite (measurable_connected G x y) measurable_const (hm y))

private theorem merge_bound {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    {h : ℝ} (hh : 0 ≤ h) {x y : V} (hxy : G.Adj x y) (n : ℕ) (ω : Sym2 V → Bool)
    (hx : (gcluster G ω x).Finite) (hy : (gcluster G ω y).Finite) :
    (separatedIncident G x y n).indicator (fun _ => (hitFactor h n)^2) ω +
      pairHit G h x y (setOpen s(x, y) ω) ≤ pairHit G h x y ω := by
  classical
  let K := hx.toFinset
  let L := hy.toFinset
  have hK : gcluster G ω x = (K : Set V) := hx.coe_toFinset.symm
  have hL : gcluster G ω y = (L : Set V) := hy.coe_toFinset.symm
  by_cases hcon : y ∈ gcluster G ω x
  · have heq : gcluster G ω y = gcluster G ω x := Set.ext fun z =>
      ⟨fun hh' => hcon.trans hh', fun hh' => hcon.symm.trans hh'⟩
    have hnew := gcluster_insert G hxy ω
    rw [heq, Set.union_self] at hnew
    have ha : (openSubgraph G (setOpen s(x, y) ω)).Adj x y := ⟨⟨setOpen_self _ _, hxy.ne⟩, hxy⟩
    have hno : ω ∉ separatedIncident G x y n := fun h' => h'.1 hcon
    simp only [Set.indicator_of_notMem hno, zero_add, pairHit, ite_eq_left hcon,
      ite_eq_left (show y ∈ gcluster G (setOpen s(x, y) ω) x from ha.reachable), add_zero,
      finiteCarrier_eq G (hnew.trans hK), finiteCarrier_eq G hK, le_refl]
  · have hi := finite_merge_hit G hh hxy hK hL hcon
    apply le_trans _ hi
    apply add_le_add_left
    by_cases hsep : ω ∈ separatedIncident G x y n
    · have hk := hsep.2.2.2.1
      have hl := hsep.2.2.2.2
      rw [finiteCarrier_eq G hK] at hk; rw [finiteCarrier_eq G hL] at hl
      rw [Set.indicator_of_mem hsep, sq]
      exact mul_le_mul (hit_mono hh hk) (hit_mono hh hl)
        (hitFactor_unit hh n).1 (hitFactor_unit hh _).1
    · rw [Set.indicator_of_notMem hsep]
      exact mul_nonneg (hitFactor_unit hh _).1 (hitFactor_unit hh _).1

/-- **Single-edge ghost comparison.** When both endpoint clusters of an edge are almost surely
finite, the expected loss of incident hit weight from forcing the edge open dominates the
probability of separated clusters each touching $n$ edges times $(1-e^{-hn})^2$. The
expectation over the forced law is written as an integral on the open-edge event.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ghost_edge_insert_bound {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    {x y : V} (hxy : G.Adj x y) (p : ℝ≥0) (hp : p ≤ 1) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (hf : ∀ᵐ ω ∂bernoulliProductMeasure p hp, (gcluster G ω x).Finite ∧ (gcluster G ω y).Finite) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    let W := pairHit G h x y
    (p : ℝ) * μ.real (separatedIncident G x y n) * (hitFactor h n)^2 +
      (∫ ω in {ω | ω s(x, y) = true}, W ω ∂μ) ≤ p * ∫ ω, W ω ∂μ := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let W := pairHit G h x y
  let B := separatedIncident G x y n
  let π := setOpen s(x, y)
  have hπ : Measurable π := by
    apply Measurable.of_eval
    intro i
    by_cases he : i = s(x, y)
    · subst i; simp [π]
    · simpa only [π, setOpen_of_ne he] using
        (measurable_pi_apply i : Measurable (fun ω : Sym2 V → Bool => ω i))
  have hm : Measurable W := measurable_pairHit G h x y
  have hbound (ω : Sym2 V → Bool) : ‖W ω‖ ≤ (2 : ℝ) := by
    have hx := hitFactor_unit hh (touching G (finiteCarrier G x ω)).card
    have hy := hitFactor_unit hh (touching G (finiteCarrier G y ω)).card
    unfold W pairHit
    split <;> rw [Real.norm_eq_abs] <;> apply abs_le.mpr <;> constructor <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  have hi : Integrable W μ :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hbound)
  have hi' : Integrable (fun ω => W (π ω)) μ := (integrable_const (2 : ℝ)).mono'
    (hm.comp hπ).aestronglyMeasurable (ae_of_all _ fun ω => hbound (π ω))
  have hBi := (integrable_const (μ := μ) ((hitFactor h n)^2)).indicator (tail_meas G x y n)
  have hle := integral_mono_ae (hBi.add hi') hi
    (hf.mono fun ω hh' => merge_bound G hh hxy n ω hh'.1 hh'.2)
  simp only [Pi.add_apply] at hle
  rw [integral_add hBi hi', integral_indicator_const _ (tail_meas G x y n), smul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ p from p.2)
  rw [mul_add, ← mul_assoc, ← integral_insert_open s(x, y) p hp W hm] at hmul
  exact hmul

end MathlibExt.Probability.PercolationLocality
