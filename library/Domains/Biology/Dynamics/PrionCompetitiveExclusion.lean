/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PrionStrainParams
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import MathlibExt.Analysis.ODE.LaSalle
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.PicardIteration
import MathlibExt.Analysis.ODE.ThresholdBarrier
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Competitive exclusion of prion strains

Lemarre, Pujo-Menjouet and Sindi, Theorem 1 (https://doi.org/10.1007/s00285-018-1280-4).
The proof uses compact invariant sets and LaSalle's invariance principle.
-/

@[expose] public section

namespace WantedExt.Biology.PrionCompetitiveExclusionWanted

open Filter
open scoped Topology

/-- A state `(V, U, W)` of the moment equations. -/
abbrev State (n : ℕ) := ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- Total misfolded mass `P_i = W_i + x_i U_i`. -/
noncomputable def mass {n : ℕ} (p : Params n) (z : State n) (i : Fin (n + 1)) : ℝ :=
  z.2.2 i + p.x i * z.2.1 i

/-- The physical state space `X = {V ≥ 0, U_i ≥ 0, P_i - x_i U_i ≥ 0}`. -/
def stateSpace (n : ℕ) : Set (State n) :=
  {z | 0 ≤ z.1 ∧ ∀ i, 0 ≤ z.2.1 i ∧ 0 ≤ z.2.2 i}

/-- System (6) in the coordinates `W_i = P_i - x_i U_i`. -/
noncomputable def field {n : ℕ} (p : Params n) (z : State n) : State n :=
  (p.lambda - p.gamma * z.1 +
      ∑ i, (-p.tau i * z.1 * z.2.1 i + p.beta i * p.x i ^ 2 * z.2.1 i),
    (fun i => p.beta i * z.2.2 i - (p.mu i + p.beta i * p.x i) * z.2.1 i),
    fun i => p.tau i * z.1 * z.2.1 i - (p.mu i + p.beta i * p.x i) * z.2.2 i)

/-- The strain reproduction number `R₀ⁱ = λ β_i τ_i / (γ (μ_i + β_i x_i)²)`. -/
noncomputable def reproductionNumber {n : ℕ} (p : Params n) (i : Fin (n + 1)) : ℝ :=
  p.lambda * p.beta i * p.tau i / (p.gamma * (p.mu i + p.beta i * p.x i) ^ 2)

/-- The largest strain reproduction number, over the finite nonempty set of strains. -/
noncomputable def R0 {n : ℕ} (p : Params n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (reproductionNumber p)

/-- The disease-free equilibrium `(λ / γ, 0, 0)`. -/
noncomputable def diseaseFree {n : ℕ} (p : Params n) : State n :=
  (p.lambda / p.gamma, 0, 0)

/-- The single-strain equilibrium with the source's formulas for `V*`, `U_i*` and `P_i*`;
its `W_i*` coordinate is `P_i* - x_i U_i*`, and every other strain is absent. -/
noncomputable def endemic {n : ℕ} (p : Params n) (i : Fin (n + 1)) : State n :=
  let numerator := p.lambda * p.beta i * p.tau i -
    p.gamma * (p.mu i + p.beta i * p.x i) ^ 2
  let U := numerator / (p.mu i * p.tau i * (p.mu i + 2 * p.beta i * p.x i))
  let P := numerator / (p.mu i * p.beta i * p.tau i)
  ((p.mu i + p.beta i * p.x i) ^ 2 / (p.beta i * p.tau i),
    (fun j => if j = i then U else 0),
    fun j => if j = i then P - p.x i * U else 0)

/-- Lyapunov stability relative to initial states in `D`, for forward integral curves.
At time zero the derivative is taken within `[0, ∞)`. -/
def IsLyapunovStable {n : ℕ} (p : Params n) (D : Set (State n)) (e : State n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → State n,
    IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) → z 0 ∈ D →
      dist (z 0) e < δ → ∀ t, 0 ≤ t → dist (z t) e < ε

/-- An equilibrium in `D` that is Lyapunov stable relative to `D` and attracts every
forward solution starting in `D`. -/
def IsGloballyAsymptoticallyStable {n : ℕ} (p : Params n)
    (D : Set (State n)) (e : State n) : Prop :=
  e ∈ D ∧ field p e = 0 ∧ IsLyapunovStable p D e ∧
    ∀ z : ℝ → State n, IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) →
      z 0 ∈ D → Tendsto z atTop (𝓝 e)

open Set Metric MathlibExt.Analysis.ODE

variable {n : ℕ} {p : Params n}

private structure Positive (p : Params n) : Prop where
  lam : 0 < p.lambda
  gam : 0 < p.gamma
  tau : ∀ i, 0 < p.tau i
  beta : ∀ i, 0 < p.beta i
  mu : ∀ i, 0 < p.mu i
  x : ∀ i, 0 < p.x i

private noncomputable def clearance (p : Params n) (i : Fin (n + 1)) : ℝ :=
  p.mu i + p.beta i * p.x i

private noncomputable def threshold (p : Params n) (i : Fin (n + 1)) : ℝ :=
  clearance p i ^ 2 / (p.beta i * p.tau i)

private noncomputable def recycling (p : Params n) (i : Fin (n + 1)) : ℝ :=
  p.beta i * p.x i ^ 2 / p.tau i

private lemma clearance_pos (h : Positive p) (i : Fin (n + 1)) : 0 < clearance p i :=
  add_pos (h.mu i) (mul_pos (h.beta i) (h.x i))

private lemma recycling_pos (h : Positive p) (i : Fin (n + 1)) : 0 < recycling p i :=
  div_pos (mul_pos (h.beta i) (pow_pos (h.x i) _)) (h.tau i)

private lemma recycling_lt_threshold (h : Positive p) (i : Fin (n + 1)) :
    recycling p i < threshold p i := by
  rw [threshold, recycling, div_lt_div_iff₀ (h.tau i) (mul_pos (h.beta i) (h.tau i))]
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (h.tau i)
  have hlt : p.beta i * p.x i < clearance p i := by
    unfold clearance
    linarith [h.mu i]
  nlinarith [mul_pos (h.beta i) (h.x i),
    mul_pos (sub_pos.mpr hlt) (add_pos (clearance_pos h i) (mul_pos (h.beta i) (h.x i)))]

private lemma threshold_pos (h : Positive p) (i : Fin (n + 1)) : 0 < threshold p i :=
  (recycling_pos h i).trans (recycling_lt_threshold h i)

private lemma reproduction_eq (h : Positive p) (i : Fin (n + 1)) :
    reproductionNumber p i = (p.lambda / p.gamma) / threshold p i := by
  unfold reproductionNumber threshold clearance
  have := clearance_pos h i
  change 0 < p.mu i + p.beta i * p.x i at this
  field_simp [h.gam.ne', (h.beta i).ne', (h.tau i).ne', this.ne']

private noncomputable def monomer : State n →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ _ _

private noncomputable def aggregates (i : Fin (n + 1)) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def excess (i : Fin (n + 1)) : State n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def total (p : Params n) : State n →L[ℝ] ℝ :=
  monomer + ∑ i, (excess i + p.x i • aggregates i)

private lemma total_apply (z : State n) : total p z = z.1 + ∑ i, mass p z i := by
  simp [total, monomer, excess, aggregates, mass]

private lemma total_field (z : State n) :
    total p (field p z) = p.lambda - p.gamma * z.1 - ∑ i, p.mu i * mass p z i := by
  rw [total_apply]
  simp only [field, mass]
  rw [add_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg (p.lambda - _), ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private def massSublevel (p : Params n) (M : ℝ) : Set (State n) :=
  {z ∈ stateSpace n | total p z ≤ M}

private noncomputable def boxUpper (p : Params n) (M : ℝ) : State n :=
  (M, fun i => M / p.x i, fun _ => M)

private lemma massSublevel_subset_box (h : Positive p) (M : ℝ) :
    massSublevel p M ⊆ Icc (0 : State n) (boxUpper p M) := by
  intro z hz
  obtain ⟨hz, hM⟩ := hz
  rw [total_apply] at hM
  have hm (i : Fin (n + 1)) : 0 ≤ mass p z i :=
    add_nonneg (hz.2 i).2 (mul_nonneg (h.x i).le (hz.2 i).1)
  have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hm i)
  have hi (i : Fin (n + 1)) : mass p z i ≤ M :=
    (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans (by linarith [hz.1])
  refine ⟨⟨hz.1, fun i => (hz.2 i).1, fun i => (hz.2 i).2⟩,
    ⟨by change z.1 ≤ M; linarith, fun i => (le_div_iff₀ (h.x i)).2 ?_, fun i => ?_⟩⟩
  · have := hi i
    unfold mass at this
    nlinarith [(hz.2 i).2]
  · change z.2.2 i ≤ M
    have := hi i
    unfold mass at this
    linarith [mul_nonneg (h.x i).le (hz.2 i).1]

private lemma field_locallyLipschitz (p : Params n) : LocallyLipschitz (field p) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  unfold field
  fun_prop

private lemma compact_massSublevel (h : Positive p) (M : ℝ) :
    IsCompact (massSublevel p M) := by
  have hSpace : stateSpace n = Ici (0 : State n) := by
    ext z
    exact ⟨fun hz => ⟨hz.1, fun i => (hz.2 i).1, fun i => (hz.2 i).2⟩,
      fun hz => ⟨hz.1, fun i => ⟨hz.2.1 i, hz.2.2 i⟩⟩⟩
  apply isCompact_Icc.of_isClosed_subset _ (massSublevel_subset_box h M)
  change IsClosed (stateSpace n ∩ {z | total p z ≤ M})
  rw [hSpace]
  exact isClosed_Ici.inter (isClosed_le (total p).continuous continuous_const)

private lemma exists_decay (h : Positive p) :
    ∃ d > 0, d ≤ p.gamma ∧ ∀ i, d ≤ p.mu i := by
  let d := Finset.univ.inf' Finset.univ_nonempty p.mu
  have hpos : 0 < d := (Finset.lt_inf'_iff _).2 fun i _ => h.mu i
  exact ⟨min d p.gamma, lt_min hpos h.gam, min_le_right _ _,
    fun i => (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))⟩

private noncomputable def clamp (b v : ℝ) : ℝ := min (max v 0) b

private lemma clamp_lipschitz (b : ℝ) : LipschitzWith 1 (clamp b) :=
  (LipschitzWith.id.max_const 0).min_const b

private lemma clamp_eq {b v : ℝ} (hv : 0 ≤ v) (hb : v ≤ b) : clamp b v = v := by
  simp [clamp, max_eq_left hv, min_eq_left hb]

private noncomputable def clip (p : Params n) (M : ℝ) (z : State n) : State n :=
  (clamp M z.1, fun i => clamp (M / p.x i) (z.2.1 i), fun i => clamp M (z.2.2 i))

private lemma clip_lipschitz (p : Params n) (M : ℝ) : LipschitzWith 1 (clip p M) := by
  have hpi (b : Fin (n + 1) → ℝ) :
      LipschitzWith 1 (fun u : Fin (n + 1) → ℝ => fun i => clamp (b i) (u i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    exact ((clamp_lipschitz (b i)).dist_le_mul (u i) (v i)).trans (by
      simpa using dist_le_pi_dist u v i)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · exact (by simpa [clip] using (clamp_lipschitz M).dist_le_mul z.1 w.1 :
      dist (clip p M z).1 (clip p M w).1 ≤ dist z.1 w.1) |>.trans (le_max_left _ _)
  · rw [Prod.dist_eq, max_le_iff]
    exact ⟨(by simpa [clip] using (hpi (fun i => M / p.x i)).dist_le_mul z.2.1 w.2.1 :
      dist (clip p M z).2.1 (clip p M w).2.1 ≤ dist z.2.1 w.2.1).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      (by simpa [clip] using (hpi (fun _ => M)).dist_le_mul z.2.2 w.2.2 :
        dist (clip p M z).2.2 (clip p M w).2.2 ≤ dist z.2.2 w.2.2).trans
        ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma clip_mem_box (h : Positive p) {M : ℝ} (hM : 0 ≤ M) (z : State n) :
    clip p M z ∈ Icc 0 (boxUpper p M) :=
  ⟨⟨le_min (le_max_right _ _) hM, fun i => le_min (le_max_right _ _) (div_nonneg hM (h.x i).le),
    fun _ => le_min (le_max_right _ _) hM⟩, ⟨min_le_right _ _, fun _ => min_le_right _ _,
    fun _ => min_le_right _ _⟩⟩

private lemma clip_eq (p : Params n) {M : ℝ} {z : State n} (hz : z ∈ Icc 0 (boxUpper p M)) :
    clip p M z = z :=
  Prod.ext (clamp_eq hz.1.1 hz.2.1) (Prod.ext
    (funext fun i => clamp_eq (hz.1.2.1 i) (hz.2.2.1 i))
    (funext fun i => clamp_eq (hz.1.2.2 i) (hz.2.2.2 i)))

private lemma clip_mass_of_mass_ge (h : Positive p) {M : ℝ} (hM : 0 ≤ M)
    {z : State n} (hz : z ∈ stateSpace n) (hzt : M ≤ total p z) : M ≤ total p (clip p M z) := by
  let w := clip p M z
  have hw := (clip_mem_box h hM z).1
  have hb := (massSublevel_subset_box h (total p w)
    (show w ∈ massSublevel p (total p w) from
      ⟨⟨hw.1, fun i => ⟨hw.2.1 i, hw.2.2 i⟩⟩, le_rfl⟩)).2
  by_contra hnon
  have hn := lt_of_not_ge hnon
  have hclamp {b v : ℝ} (hc : clamp b v < b) : v ≤ b :=
    le_of_not_gt fun hv => by
      rw [clamp, min_eq_right (hv.le.trans (le_max_left _ _))] at hc
      exact lt_irrefl _ hc
  have hv : z.1 ≤ M := hclamp (hb.1.trans_lt hn)
  have hu (i : Fin (n + 1)) : z.2.1 i ≤ M / p.x i :=
    hclamp ((hb.2.1 i).trans_lt (div_lt_div_of_pos_right hn (h.x i)))
  have hx (i : Fin (n + 1)) : z.2.2 i ≤ M := hclamp ((hb.2.2 i).trans_lt hn)
  have heq : w = z := clip_eq p ⟨⟨hz.1, fun i => (hz.2 i).1, fun i => (hz.2 i).2⟩, ⟨hv, hu, hx⟩⟩
  apply hnon
  change M ≤ total p w
  rwa [heq]

private lemma total_field_bound (h : Positive p) {d : ℝ} (hdγ : d ≤ p.gamma)
    (hdμ : ∀ i, d ≤ p.mu i) {z : State n} (hz : z ∈ stateSpace n) :
    total p (field p z) ≤ p.lambda - d * total p z := by
  rw [total_field, total_apply, mul_add, Finset.mul_sum]
  have hs : ∑ i, d * mass p z i ≤ ∑ i, p.mu i * mass p z i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdμ i)
      (add_nonneg (hz.2 i).2 (mul_nonneg (h.x i).le (hz.2 i).1))
  linarith only [hs, mul_le_mul_of_nonneg_right hdγ hz.1]

private lemma zero_monomer_rate (h : Positive p) {z : State n} (hz : z ∈ stateSpace n)
    (h0 : z.1 = 0) : 0 ≤ (field p z).1 := by
  simp only [field, h0, mul_zero, zero_mul, zero_add, sub_zero]
  exact add_nonneg h.lam.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (h.beta i).le (sq_nonneg _))
      (hz.2 i).1)

private lemma clip_solution_mem (h : Positive p) {M d : ℝ} (hM : 0 ≤ M)
    (hd : 0 < d) (hdγ : d ≤ p.gamma) (hdμ : ∀ i, d ≤ p.mu i) (hMd : p.lambda ≤ d * M)
    {z : ℝ → State n} (hz₀ : z 0 ∈ massSublevel p M)
    (hz : ∀ t, HasDerivAt z (field p (clip p M (z t))) t) :
    ∀ t ≥ 0, z t ∈ massSublevel p M := by
  have clipNN (w : State n) : clip p M w ∈ stateSpace n := by
    have hw := (clip_mem_box h hM w).1
    exact ⟨hw.1, fun i => ⟨hw.2.1 i, hw.2.2 i⟩⟩
  have below {b v : ℝ} (hb : 0 ≤ b) (hv : v ≤ 0) : clamp b v = 0 := by
    simp [clamp, max_eq_right hv, min_eq_left hb]
  have nonneg (l : State n →L[ℝ] ℝ) (hl : 0 ≤ l (z 0))
      (hs : ∀ w, l w ≤ 0 → 0 ≤ l (field p (clip p M w))) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ l (z t) := by
    refine neg_nonpos.mp (ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
      (fun s _ => (l.hasFDerivAt.comp_hasDerivAt s (hz s)).neg) (neg_nonpos.mpr hl)
      (fun s _ hneg _ => ?_) t ht)
    simpa only [zero_mul, neg_nonpos] using hs (z s) (neg_pos.mp hneg).le
  have preserves (t : ℝ) (ht : 0 ≤ t) : z t ∈ stateSpace n := by
    refine ⟨nonneg monomer hz₀.1.1 (fun w hw => ?_) t ht, fun i =>
      ⟨nonneg (aggregates i) (hz₀.1.2 i).1 (fun w hw => ?_) t ht,
        nonneg (excess i) (hz₀.1.2 i).2 (fun w hw => ?_) t ht⟩⟩
    · exact zero_monomer_rate h (clipNN w) (below hM hw)
    · change 0 ≤ (field p (clip p M w)).2.1 i
      have hc : (clip p M w).2.1 i = 0 := below (div_nonneg hM (h.x i).le) hw
      simp only [field, hc, mul_zero, sub_zero]
      exact mul_nonneg (h.beta i).le ((clipNN w).2 i).2
    · change 0 ≤ (field p (clip p M w)).2.2 i
      have hc : (clip p M w).2.2 i = 0 := below hM hw
      simp only [field, hc, mul_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (h.tau i).le (clipNN w).1) ((clipNN w).2 i).1
  intro t ht
  refine ⟨preserves t ht, ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0)
    (fun s _ => (total p).hasFDerivAt.comp_hasDerivAt s (hz s)) hz₀.2 (fun s hs hl _ => ?_) t ht⟩
  have ht' := clip_mass_of_mass_ge h hM (preserves s hs) hl.le
  have hle := total_field_bound h hdγ hdμ (clipNN (z s))
  rw [zero_mul]
  linarith only [hle, hMd, mul_le_mul_of_nonneg_left ht' hd.le]

private lemma exists_forward_in_massSublevel (h : Positive p) {d M : ℝ} (hd : 0 < d)
    (hdγ : d ≤ p.gamma) (hdμ : ∀ i, d ≤ p.mu i) (hMd : p.lambda ≤ d * M)
    {z₀ : State n} (hz₀ : z₀ ∈ massSublevel p M) :
    ∃ z : ℝ → State n, z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => field p) (Ici 0) ∧
      ∀ t ≥ 0, z t ∈ massSublevel p M := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right (h.lam.le.trans hMd) hd
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : State n) (boxUpper p M)))
    (field_locallyLipschitz p).locallyLipschitzOn
  let f := field p ∘ clip p M
  have hf : LipschitzWith L f := LipschitzWith.of_dist_le_mul fun x y =>
    (hL.dist_le_mul _ (clip_mem_box h hM x) _ (clip_mem_box h hM y)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (clip_lipschitz p M).dist_le_mul x y) L.coe_nonneg)
  let u : ℕ → ℝ → State n := Nat.rec (fun _ => z₀)
    (fun _ v t => z₀ + ∫ s in (0 : ℝ)..t, f (v s))
  obtain ⟨z, hz₀', hz, _⟩ := PicardIterationWanted.picard_iterates_converge
    (fun _ => f) 0 z₀ L (hf.continuous.comp continuous_snd) (fun _ => hf) u rfl (fun _ _ => rfl)
  have hstay := clip_solution_mem h hM hd hdγ hdμ hMd (hz₀' ▸ hz₀) hz
  refine ⟨z, hz₀', fun t ht => ?_, hstay⟩
  have hclip := clip_eq p (massSublevel_subset_box h M (hstay t ht))
  simpa only [f, Function.comp_apply, hclip] using (hz t).hasDerivWithinAt (s := Ici 0)

private lemma forward_unique {z y : ℝ → State n}
    (hz : IsIntegralCurveOn z (fun _ => field p) (Ici 0))
    (hy : IsIntegralCurveOn y (fun _ => field p) (Ici 0)) (h0 : z 0 = y 0) : EqOn z y (Ici 0) := by
  intro t ht
  let K := z '' Icc 0 t ∪ y '' Icc 0 t
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn (hz.continuousOn.mono
    Icc_subset_Ici_self)).union (isCompact_Icc.image_of_continuousOn (hy.continuousOn.mono
    Icc_subset_Ici_self))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (field_locallyLipschitz p).locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field p) (s := fun _ => K)
    (fun _ _ => hL) (hz.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hz s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)
    (hy.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0 ⟨ht, le_rfl⟩

private lemma forward_in_massSublevel (h : Positive p) {d M : ℝ} (hd : 0 < d) (hdγ : d ≤ p.gamma)
    (hdμ : ∀ i, d ≤ p.mu i) (hMd : p.lambda ≤ d * M)
    {z : ℝ → State n} (hz : IsIntegralCurveOn z (fun _ => field p) (Ici 0))
    (hz₀ : z 0 ∈ massSublevel p M) : ∀ t ≥ 0, z t ∈ massSublevel p M := by
  obtain ⟨y, hy0, hy, hstay⟩ := exists_forward_in_massSublevel h hd hdγ hdμ hMd hz₀
  intro t ht
  exact (forward_unique hz hy hy0.symm ht).symm ▸ hstay t ht

private lemma exists_forward (h : Positive p) {z₀ : State n} (hz₀ : z₀ ∈ stateSpace n) :
    ∃ z : ℝ → State n, z 0 = z₀ ∧ IsIntegralCurveOn z (fun _ => field p) (Ici 0) := by
  obtain ⟨d, hd, hdγ, hdμ⟩ := exists_decay h
  let M := max (total p z₀) (p.lambda / d)
  have hM : p.lambda ≤ d * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  obtain ⟨z, h₀, hz, _⟩ := exists_forward_in_massSublevel h hd hdγ hdμ hM
    (show z₀ ∈ massSublevel p M from ⟨hz₀, le_max_left _ _⟩)
  exact ⟨z, h₀, hz⟩

private lemma forward_mem (h : Positive p) {z : ℝ → State n}
    (hz : IsIntegralCurveOn z (fun _ => field p) (Ici 0)) (h₀ : z 0 ∈ stateSpace n) :
    ∀ t ≥ 0, z t ∈ stateSpace n := by
  obtain ⟨d, hd, hdγ, hdμ⟩ := exists_decay h
  let M := max (total p (z 0)) (p.lambda / d)
  have hM : p.lambda ≤ d * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  intro t ht
  exact (forward_in_massSublevel h hd hdγ hdμ hM hz ⟨h₀, le_max_left _ _⟩ t ht).1

private lemma threshold_mul (h : Positive p) (i : Fin (n + 1)) :
    p.tau i * threshold p i = clearance p i ^ 2 / p.beta i := by
  unfold threshold
  field_simp [(h.beta i).ne', (h.tau i).ne']

private lemma recycling_mul (h : Positive p) (i : Fin (n + 1)) :
    p.tau i * recycling p i = p.beta i * p.x i ^ 2 := by
  unfold recycling
  field_simp [(h.tau i).ne']

private lemma field_monomer (h : Positive p) (z : State n) :
    (field p z).1 = p.lambda - p.gamma * z.1 -
      ∑ i, p.tau i * (z.1 - recycling p i) * z.2.1 i := by
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [field]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_sub, recycling_mul h]
    ring

private lemma field_aggregate (z : State n) (i : Fin (n + 1)) :
    (field p z).2.1 i = p.beta i * z.2.2 i - clearance p i * z.2.1 i := rfl

private lemma field_excess (z : State n) (i : Fin (n + 1)) :
    (field p z).2.2 i = p.tau i * z.1 * z.2.1 i - clearance p i * z.2.2 i := rfl

private lemma diseaseFree_equilibrium (h : Positive p) :
    diseaseFree p ∈ stateSpace n ∧ field p (diseaseFree p) = 0 := by
  refine ⟨⟨div_nonneg h.lam.le h.gam.le, fun _ => ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp [field_monomer h, diseaseFree, mul_div_cancel₀ _ h.gam.ne']
  · simp [field_aggregate, diseaseFree]
  · simp [field_excess, diseaseFree]

private lemma endemic_coordinates (h : Positive p) (i : Fin (n + 1)) :
    let q := threshold p i
    let u := (p.lambda - p.gamma * q) / (p.tau i * (q - recycling p i))
    endemic p i = (q, fun j => if j = i then u else 0,
      fun j => if j = i then clearance p i / p.beta i * u else 0) := by
  dsimp only [endemic]
  let Q := p.lambda * p.beta i * p.tau i - p.gamma * clearance p i ^ 2
  let A := p.mu i * (p.mu i + 2 * p.beta i * p.x i)
  have hc : p.tau i * (threshold p i - recycling p i) = A / p.beta i := by
    rw [mul_sub, threshold_mul h, recycling_mul h]
    unfold clearance A
    field_simp [(h.beta i).ne']
    ring
  change (threshold p i, (fun j => if j = i then Q / (p.mu i * p.tau i *
      (p.mu i + 2 * p.beta i * p.x i)) else 0), _) = _
  have hu : (p.lambda - p.gamma * threshold p i) / (p.tau i *
      (threshold p i - recycling p i)) = Q / (p.mu i * p.tau i *
      (p.mu i + 2 * p.beta i * p.x i)) := by
    rw [hc]
    unfold Q threshold A
    field_simp [(h.beta i).ne', (h.tau i).ne', (h.mu i).ne',
      (show 0 < p.mu i + 2 * p.beta i * p.x i from
        add_pos (h.mu i) (mul_pos (mul_pos two_pos (h.beta i)) (h.x i))).ne']
  rw [hu]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  change (if j = i then Q / (p.mu i * p.beta i * p.tau i) -
      p.x i * (Q / (p.mu i * p.tau i * (p.mu i + 2 * p.beta i * p.x i))) else 0) =
      (if j = i then clearance p i / p.beta i *
        (Q / (p.mu i * p.tau i * (p.mu i + 2 * p.beta i * p.x i))) else 0)
  split_ifs
  · let B := p.mu i + 2 * p.beta i * p.x i
    have hB : 0 < B := add_pos (h.mu i) (mul_pos (mul_pos two_pos (h.beta i)) (h.x i))
    have hP : Q / (p.mu i * p.beta i * p.tau i) =
        B / p.beta i * (Q / (p.mu i * p.tau i * B)) := by
      field_simp [(h.beta i).ne', (h.tau i).ne', (h.mu i).ne', hB.ne']
    have hcoeff : B / p.beta i - p.x i = clearance p i / p.beta i := by
      change (p.mu i + 2 * p.beta i * p.x i) / p.beta i - p.x i =
        (p.mu i + p.beta i * p.x i) / p.beta i
      field_simp [(h.beta i).ne']
      ring
    change Q / (p.mu i * p.beta i * p.tau i) -
        p.x i * (Q / (p.mu i * p.tau i * B)) =
      clearance p i / p.beta i * (Q / (p.mu i * p.tau i * B))
    rw [hP, ← sub_mul, hcoeff]
  · rfl

private lemma endemic_equilibrium (h : Positive p) (i : Fin (n + 1))
    (hi : 1 < reproductionNumber p i) :
    endemic p i ∈ stateSpace n ∧ field p (endemic p i) = 0 ∧
      0 < (endemic p i).1 ∧ 0 < (endemic p i).2.1 i ∧ 0 < mass p (endemic p i) i := by
  have hq := threshold_pos h i
  have hd := recycling_lt_threshold h i
  have hβ := (h.beta i).ne'
  have hc := clearance_pos h i
  have ht := h.tau i
  have hl : p.gamma * threshold p i < p.lambda := by
    rw [reproduction_eq h, lt_div_iff₀ hq, one_mul, lt_div_iff₀ h.gam] at hi
    simpa [mul_comm] using hi
  rw [endemic_coordinates h i]
  let u := (p.lambda - p.gamma * threshold p i) /
    (p.tau i * (threshold p i - recycling p i))
  have hu : 0 < u := div_pos (sub_pos.mpr hl) (mul_pos ht (sub_pos.mpr hd))
  have hw : 0 < clearance p i / p.beta i * u := mul_pos (div_pos hc (h.beta i)) hu
  refine ⟨⟨hq.le, fun j => ?_⟩, ?_, hq, by simpa using hu, ?_⟩
  · by_cases hj : j = i
    · simpa [hj] using And.intro hu.le hw.le
    · simp [hj]
  · refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · rw [field_monomer h]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Prod.fst_zero]
      rw [mul_div_cancel₀ _ (mul_pos ht (sub_pos.mpr hd)).ne', sub_self]
    · rw [field_aggregate]
      by_cases hj : j = i
      · subst j
        simp only [ite_true, Pi.zero_apply, Prod.snd_zero, Prod.fst_zero]
        field_simp [hβ]
        ring
      · simp [hj]
    · rw [field_excess]
      by_cases hj : j = i
      · subst j
        simp only [ite_true, Pi.zero_apply, Prod.snd_zero]
        rw [threshold_mul h]
        ring
      · simp [hj]
  · simpa [mass] using add_pos hw (mul_pos (h.x i) hu)

private abbrev ForwardCurve (p : Params n) (z : ℝ → State n) :=
  IsIntegralCurveOn z (fun _ => field p) (Ici 0)

private lemma deriv_monomer {z : ℝ → State n} (hz : ForwardCurve p z) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (z s).1) (field p (z t)).1 (Ici 0) t :=
  (hz t ht).fst

private lemma deriv_aggregates {z : ℝ → State n} (hz : ForwardCurve p z) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin (n + 1)) :
    HasDerivWithinAt (fun s => (z s).2.1 i) ((field p (z t)).2.1 i) (Ici 0) t :=
  (aggregates i).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

private lemma deriv_excess {z : ℝ → State n} (hz : ForwardCurve p z) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin (n + 1)) :
    HasDerivWithinAt (fun s => (z s).2.2 i) ((field p (z t)).2.2 i) (Ici 0) t :=
  (excess i).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)

private lemma forward_pos (h : Positive p) {z : ℝ → State n} (hz : ForwardCurve p z)
    (h₀ : z 0 ∈ stateSpace n) (i : Fin (n + 1)) (hui : 0 < (z 0).2.1 i)
    {t : ℝ} (ht : 0 < t) : 0 < (z t).2.1 i ∧ 0 < (z t).2.2 i := by
  have hm := forward_mem h hz h₀
  have hu (s : ℝ) (hs : 0 ≤ s) : 0 < (z s).2.1 i :=
    ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
      (fun _ hr => deriv_aggregates hz hr i) (k := clearance p i) (fun r hr => by
        rw [field_aggregate, sub_eq_add_neg]
        exact le_add_of_nonneg_left (mul_nonneg (h.beta i).le ((hm r hr).2 i).2)) hui hs
  have hv : 0 < (z t).1 := ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
    (fun s hs => (hm s hs).1) ((deriv_monomer hz ht.le).hasDerivAt (Ici_mem_nhds ht)) ht
    (fun hv => by
      simp only [field, hv, mul_zero, zero_mul, zero_add, sub_zero]
      exact add_pos_of_pos_of_nonneg h.lam
        (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (h.beta j).le (sq_nonneg _))
          ((hm t ht.le).2 j).1))
  refine ⟨hu t ht.le, ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt
    (fun s hs => ((hm s hs).2 i).2) ((deriv_excess hz ht.le i).hasDerivAt (Ici_mem_nhds ht)) ht
    fun hw => ?_⟩
  rw [field_excess, hw, mul_zero, sub_zero]
  exact mul_pos (mul_pos (h.tau i) hv) (hu t ht.le)

private noncomputable def response (q v : ℝ) : ℝ := 2 * (v - q) / (v + q)

private noncomputable def tangentPoint (p : Params n) (q : ℝ) (i : Fin (n + 1)) : ℝ :=
  max q ((recycling p i + threshold p i) / 2)

private noncomputable def weight (p : Params n) (q : ℝ) (i : Fin (n + 1)) : ℝ :=
  let s := tangentPoint p q i
  response q s + 4 * q / (s + q) ^ 2 * (s - recycling p i)

private lemma weight_pos (h : Positive p) {q : ℝ} (hq : 0 < q) (i : Fin (n + 1)) :
    0 < weight p q i := by
  let s := tangentPoint p q i
  have hs : q ≤ s := le_max_left _ _
  have hd : recycling p i < s := lt_of_lt_of_le (by linarith [recycling_lt_threshold h i])
    (le_max_right _ _)
  have hsq : 0 < s + q := by linarith
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hs)) hsq.le)
    (mul_pos (div_pos (by positivity) (pow_pos hsq _)) (sub_pos.mpr hd))

private lemma weight_at_threshold (h : Positive p) (i : Fin (n + 1)) :
    weight p (threshold p i) i =
      (threshold p i - recycling p i) / threshold p i := by
  have hq := threshold_pos h i
  have hs : (recycling p i + threshold p i) / 2 ≤ threshold p i := by
    linarith [recycling_lt_threshold h i]
  unfold weight tangentPoint response
  rw [max_eq_left hs]
  field_simp [hq.ne']
  ring

private noncomputable def loss (p : Params n) (q v : ℝ) (i : Fin (n + 1)) : ℝ :=
  response q v * (v - recycling p i) - weight p q i * (v - threshold p i)

-- The affine lower bound is the tangent at `s`; its intercept at the threshold is nonnegative.
private lemma loss_bounds (h : Positive p) {q v : ℝ} (hq : 0 < q) (hv : 0 ≤ v)
    (i : Fin (n + 1)) (hi : q ≤ threshold p i) :
    0 ≤ loss p q v i ∧ (q < threshold p i → 0 < loss p q v i) := by
  let s := tangentPoint p q i
  let d := recycling p i
  let b := threshold p i
  have hqs : q ≤ s := le_max_left _ _
  have hds : d < s := lt_of_lt_of_le (by linarith [recycling_lt_threshold h i])
    (le_max_right _ _)
  have hsb : s ≤ b := max_le hi (by linarith [recycling_lt_threshold h i])
  have hsb' (hqb : q < b) : s < b := max_lt hqb (by linarith [recycling_lt_threshold h i])
  have hsq : 0 < s + q := by linarith
  have hvq : 0 < v + q := by positivity
  have hd := recycling_pos h i
  have heq : loss p q v i = response q s * (s - d) + weight p q i * (b - s) +
      4 * q * (q + d) * (v - s) ^ 2 / ((v + q) * (s + q) ^ 2) := by
    change response q v * (v - d) -
      (response q s + 4 * q / (s + q) ^ 2 * (s - d)) * (v - b) = _
    conv_rhs => rw [show weight p q i =
      response q s + 4 * q / (s + q) ^ 2 * (s - d) from rfl]
    unfold response
    field_simp [hsq.ne', hvq.ne']
    ring
  have hrs : 0 ≤ response q s :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hqs)) hsq.le
  have h₁ := mul_nonneg hrs (sub_nonneg.mpr hds.le)
  have h₂ : 0 ≤ 4 * q * (q + d) * (v - s) ^ 2 / ((v + q) * (s + q) ^ 2) := by
    change 0 < d at hd
    positivity
  have hw := weight_pos h hq i
  rw [heq]
  exact ⟨add_nonneg (add_nonneg h₁ (mul_nonneg hw.le (sub_nonneg.mpr hsb))) h₂,
    fun hb => add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos h₁ (mul_pos hw (sub_pos.mpr (hsb' hb)))) h₂⟩

private noncomputable def gap (a x : ℝ) : ℝ := x - a - a * Real.log (x / a)

private lemma gap_self (a : ℝ) : gap a a = 0 := by
  by_cases ha : a = 0 <;> simp [gap, ha]

private lemma gap_nonneg_eq {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hpos : 0 < a → 0 < x) : 0 ≤ gap a x ∧ (gap a x = 0 → x = a) := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, gap, hx]
  by_cases h : x = a
  · simp [h, gap_self]
  have hx := hpos ha
  have ht := Real.log_lt_sub_one_of_pos (div_pos hx ha)
    (fun he => h ((div_eq_one_iff_eq ha.ne').1 he))
  have hm := mul_lt_mul_of_pos_left ht ha
  rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at hm
  have : 0 < gap a x := by unfold gap; linarith
  exact ⟨this.le, fun he => (this.ne' he).elim⟩

private lemma gap_deriv {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < a → 0 < x) :
    HasDerivAt (gap a) (1 - a / x) x := by
  rcases ha.eq_or_lt with h | ha
  · have hgap : gap a = id := by
      funext t
      simp [gap, ← h]
    rw [hgap]
    simpa [← h] using hasDerivAt_id x
  have hx := hx ha
  have hl := ((hasDerivAt_id x).div_const a).log (div_ne_zero hx.ne' ha.ne')
  convert ((hasDerivAt_id x).sub_const a).sub (hl.const_mul a) using 1
  · rfl
  · simp only [id_eq]
    field_simp [ha.ne', hx.ne']

private lemma gap_lower {a x C : ℝ} (ha : 0 < a) (hx : 0 < x) (hC : gap a x ≤ C) :
    a * Real.exp (-(C + a) / a) ≤ x := by
  have hlog : -(C + a) / a ≤ Real.log (x / a) := by
    rw [div_le_iff₀ ha]
    unfold gap at hC
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hx ha)] at hexp
  exact (le_div_iff₀' ha).mp hexp

private def supportDomain (e : State n) : Set (State n) :=
  {z ∈ stateSpace n | ∀ i, 0 < e.2.1 i → 0 < z.2.1 i ∧ 0 < z.2.2 i}

private structure Reference (p : Params n) (e : State n) : Prop where
  mem : e ∈ stateSpace n
  equilibrium : field p e = 0
  pos : 0 < e.1
  le_threshold : ∀ i, e.1 ≤ threshold p i

private lemma reference_excess (h : Positive p) {e : State n} (he : Reference p e)
    (i : Fin (n + 1)) : e.2.2 i = clearance p i / p.beta i * e.2.1 i := by
  have hzero := congrArg (fun z : State n => z.2.1 i) he.equilibrium
  rw [field_aggregate] at hzero
  change p.beta i * e.2.2 i - clearance p i * e.2.1 i = 0 at hzero
  rw [div_mul_eq_mul_div, eq_div_iff (h.beta i).ne']
  linarith only [hzero, mul_comm (e.2.2 i) (p.beta i)]

private lemma reference_threshold (h : Positive p) {e : State n} (he : Reference p e)
    (i : Fin (n + 1)) (hu : 0 < e.2.1 i) : e.1 = threshold p i := by
  have hzero := congrArg (fun z : State n => z.2.2 i) he.equilibrium
  rw [field_excess, reference_excess h he] at hzero
  change p.tau i * e.1 * e.2.1 i -
    clearance p i * (clearance p i / p.beta i * e.2.1 i) = 0 at hzero
  have heq : p.tau i * (e.1 - threshold p i) * e.2.1 i = 0 := by
    rw [mul_sub, threshold_mul h]
    linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hu.ne')).resolve_left
    (h.tau i).ne')

private noncomputable def energyTerm (p : Params n) (e z : State n) (i : Fin (n + 1)) : ℝ :=
  weight p e.1 i * (clearance p i / p.beta i * gap (e.2.1 i) (z.2.1 i) +
    gap (e.2.2 i) (z.2.2 i))

private noncomputable def energy (p : Params n) (e z : State n) : ℝ :=
  2 * gap (2 * e.1) (z.1 + e.1) + ∑ i, energyTerm p e z i

private lemma energyTerm_gaps (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) (i : Fin (n + 1)) :
    (0 ≤ gap (e.2.1 i) (z.2.1 i) ∧ (gap (e.2.1 i) (z.2.1 i) = 0 → z.2.1 i = e.2.1 i)) ∧
    (0 ≤ gap (e.2.2 i) (z.2.2 i) ∧ (gap (e.2.2 i) (z.2.2 i) = 0 → z.2.2 i = e.2.2 i)) := by
  refine ⟨gap_nonneg_eq (he.mem.2 i).1 (hz.1.2 i).1 (fun hp => (hz.2 i hp).1),
    gap_nonneg_eq (he.mem.2 i).2 (hz.1.2 i).2 fun hp => (hz.2 i ?_).2⟩
  rw [reference_excess h he] at hp
  exact pos_of_mul_pos_right hp (div_pos (clearance_pos h i) (h.beta i)).le

private lemma energyTerm_nonneg (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) (i : Fin (n + 1)) : 0 ≤ energyTerm p e z i := by
  obtain ⟨hu, hw⟩ := energyTerm_gaps h he hz i
  exact mul_nonneg (weight_pos h he.pos i).le
    (add_nonneg (mul_nonneg (div_pos (clearance_pos h i) (h.beta i)).le hu.1) hw.1)

private lemma energy_self (p : Params n) (e : State n) : energy p e e = 0 := by
  simp [energy, energyTerm, show e.1 + e.1 = 2 * e.1 by ring, gap_self]

private lemma energy_eq (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) (hz0 : energy p e z = 0) : z = e := by
  have hvp : 0 < z.1 + e.1 := add_pos_of_nonneg_of_pos hz.1.1 he.pos
  obtain ⟨hv, hv0⟩ := gap_nonneg_eq (mul_pos two_pos he.pos).le hvp.le (fun _ => hvp)
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => energyTerm_nonneg h he hz i)
  unfold energy at hz0
  have h₁ : z.1 = e.1 := by
    have := hv0 (by linarith : gap (2 * e.1) (z.1 + e.1) = 0)
    linarith
  have ht (i : Fin (n + 1)) : energyTerm p e z i = 0 := by
    have := Finset.single_le_sum (fun j _ => energyTerm_nonneg h he hz j) (Finset.mem_univ i)
    linarith [energyTerm_nonneg h he hz i]
  have hu (i : Fin (n + 1)) : z.2.1 i = e.2.1 i ∧ z.2.2 i = e.2.2 i := by
    have hs := (mul_eq_zero.mp (ht i)).resolve_left (weight_pos h he.pos i).ne'
    obtain ⟨hu, hw⟩ := energyTerm_gaps h he hz i
    have hcp := div_pos (clearance_pos h i) (h.beta i)
    have hmul := mul_nonneg hcp.le hu.1
    have hzero : clearance p i / p.beta i * gap (e.2.1 i) (z.2.1 i) = 0 := by linarith
    exact ⟨hu.2 ((mul_eq_zero.mp hzero).resolve_left hcp.ne'), hw.2 (by linarith)⟩
  exact Prod.ext h₁ (Prod.ext (funext fun i => (hu i).1) (funext fun i => (hu i).2))

private noncomputable def energyRate (p : Params n) (e z : State n) : ℝ :=
  response e.1 z.1 * (field p z).1 + ∑ i, weight p e.1 i *
    (clearance p i / p.beta i * (1 - e.2.1 i / z.2.1 i) * (field p z).2.1 i +
      (1 - e.2.2 i / z.2.2 i) * (field p z).2.2 i)

private lemma response_eq {q v : ℝ} (h : v + q ≠ 0) :
    2 * (1 - (2 * q) / (v + q)) = response q v := by
  unfold response
  field_simp
  ring

private lemma energy_deriv (h : Positive p) {e : State n} (he : Reference p e)
    {z : ℝ → State n} (hz : ForwardCurve p z) {t : ℝ} (ht : 0 ≤ t)
    (hp : z t ∈ supportDomain e) :
    HasDerivWithinAt (fun s => energy p e (z s)) (energyRate p e (z t)) (Ici 0) t := by
  have hv : 0 < (z t).1 + e.1 := add_pos_of_nonneg_of_pos hp.1.1 he.pos
  have hd := (gap_deriv (mul_pos two_pos he.pos).le (fun _ => hv)).comp_hasDerivWithinAt t
    ((deriv_monomer hz ht).add_const e.1)
  have hmono : HasDerivWithinAt (fun s => 2 * gap (2 * e.1) ((z s).1 + e.1))
      (response e.1 (z t).1 * (field p (z t)).1) (Ici 0) t := by
    convert hd.const_mul 2 using 1
    · rfl
    · rw [← mul_assoc, response_eq hv.ne']
  refine hmono.add (HasDerivWithinAt.fun_sum fun i _ => ?_)
  have hu := (gap_deriv (he.mem.2 i).1 (fun hpos => (hp.2 i hpos).1)).comp_hasDerivWithinAt t
    (deriv_aggregates hz ht i)
  have hw := (gap_deriv (he.mem.2 i).2 (fun hpos => (hp.2 i (by
    rw [reference_excess h he] at hpos
    exact pos_of_mul_pos_right hpos (div_pos (clearance_pos h i) (h.beta i)).le)).2)
    ).comp_hasDerivWithinAt t (deriv_excess hz ht i)
  convert (((hu.const_mul (clearance p i / p.beta i)).add hw).const_mul (weight p e.1 i)) using 1
  · rfl
  · ring

private lemma energy_continuousAt (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) : ContinuousAt (energy p e) z := by
  have hv := (gap_deriv (mul_pos two_pos he.pos).le (fun _ =>
    add_pos_of_nonneg_of_pos hz.1.1 he.pos)).continuousAt
  unfold energy
  have hcoord : ContinuousAt (fun y : State n => y.1 + e.1) z := by fun_prop
  refine (continuousAt_const.mul (hv.comp (x := z) hcoord)).add ?_
  have hterm (i : Fin (n + 1)) : ContinuousAt (fun y => energyTerm p e y i) z := by
    have hu := (gap_deriv (he.mem.2 i).1 (fun hpos => (hz.2 i hpos).1)).continuousAt
    have hw := (gap_deriv (he.mem.2 i).2 (fun hpos => (hz.2 i (by
      rw [reference_excess h he] at hpos
      exact pos_of_mul_pos_right hpos (div_pos (clearance_pos h i) (h.beta i)).le)).2)).continuousAt
    exact continuousAt_const.mul ((continuousAt_const.mul
      (hu.comp (x := z) (aggregates i).continuous.continuousAt)).add
      (hw.comp (x := z) (excess i).continuous.continuousAt))
  classical
  suffices ∀ s : Finset (Fin (n + 1)), ContinuousAt (fun y => ∑ i ∈ s, energyTerm p e y i) z
    from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hterm i).add ih

private noncomputable def influx (p : Params n) (e : State n) (i : Fin (n + 1)) : ℝ :=
  p.tau i * (e.1 - recycling p i) * e.2.1 i

private noncomputable def ratioU (p : Params n) (z : State n) (i : Fin (n + 1)) : ℝ :=
  p.beta i * z.2.2 i / (clearance p i * z.2.1 i)

private noncomputable def ratioW (p : Params n) (z : State n) (i : Fin (n + 1)) : ℝ :=
  p.tau i * z.1 * z.2.1 i / (clearance p i * z.2.2 i)

private lemma harmonic_bound {a b v q : ℝ} (hq : 0 < q) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b = v / q) : 2 + response q v ≤ a + b := by
  have hqv : 0 < v + q := by positivity
  have hv' : v = q * (a * b) := by
    have := (eq_div_iff hq.ne').mp hab
    linarith only [this, mul_comm (a * b) q]
  have heq : (a + b) * (v + q) - (2 * (v + q) + 2 * (v - q)) =
      q * (a * (b - 1) ^ 2 + b * (a - 1) ^ 2) := by rw [hv']; ring
  have hn : 0 ≤ q * (a * (b - 1) ^ 2 + b * (a - 1) ^ 2) := by positivity
  unfold response
  rw [← le_sub_iff_add_le', div_le_iff₀ hqv]
  linarith only [heq, hn, sub_mul (a + b) 2 (v + q)]

private lemma influx_identity (h : Positive p) {e : State n} (he : Reference p e)
    (i : Fin (n + 1)) :
    influx p e i = weight p e.1 i * (clearance p i ^ 2 / p.beta i) * e.2.1 i := by
  rcases (he.mem.2 i).1.eq_or_lt with h0 | hi
  · simp [influx, ← h0]
  · rw [influx, reference_threshold h he i hi, weight_at_threshold h, ← threshold_mul h]
    field_simp [(threshold_pos h i).ne']

private lemma energyRate_term (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) (i : Fin (n + 1)) :
    weight p e.1 i *
      (clearance p i / p.beta i * (1 - e.2.1 i / z.2.1 i) * (field p z).2.1 i +
        (1 - e.2.2 i / z.2.2 i) * (field p z).2.2 i) =
      weight p e.1 i * p.tau i * (z.1 - threshold p i) * z.2.1 i +
        influx p e i * (2 - ratioU p z i - ratioW p z i) := by
  rw [field_aggregate, field_excess, reference_excess h he, influx_identity h he]
  have hlin : p.tau i * (z.1 - threshold p i) =
      p.tau i * z.1 - clearance p i ^ 2 / p.beta i := by rw [mul_sub, threshold_mul h]
  rw [mul_assoc (weight p e.1 i), hlin]
  rcases (he.mem.2 i).1.eq_or_lt with h0 | hi
  · rw [← h0]
    simp only [zero_div, sub_zero, mul_zero, one_mul]
    field_simp [(h.beta i).ne']
    ring
  · obtain ⟨hu, hw⟩ := hz.2 i hi
    unfold ratioU ratioW
    field_simp [(clearance_pos h i).ne', (h.beta i).ne', hu.ne', hw.ne']
    ring

private noncomputable def dissipation (p : Params n) (e z : State n) (i : Fin (n + 1)) : ℝ :=
  p.tau i * loss p e.1 z.1 i * z.2.1 i +
    influx p e i * (ratioU p z i + ratioW p z i - (2 + response e.1 z.1))

private lemma dissipation_log_nonneg (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) (i : Fin (n + 1)) :
    0 ≤ influx p e i * (ratioU p z i + ratioW p z i - (2 + response e.1 z.1)) := by
  rcases (he.mem.2 i).1.eq_or_lt with h0 | hi
  · simp [influx, ← h0]
  obtain ⟨hu, hw⟩ := hz.2 i hi
  have hq := reference_threshold h he i hi
  have hc := clearance_pos h i
  have ht := h.tau i
  have hb := h.beta i
  have hv := hz.1.1
  have hmul : ratioU p z i * ratioW p z i = z.1 / e.1 := by
    rw [hq]
    unfold ratioU ratioW threshold
    field_simp [hc.ne', hu.ne', hw.ne', ht.ne', hb.ne']
  have hge := harmonic_bound he.pos hv
    (show 0 ≤ ratioU p z i by unfold ratioU; positivity)
    (show 0 ≤ ratioW p z i by unfold ratioW; positivity) hmul
  rw [influx, hq]
  exact mul_nonneg (mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr
    (recycling_lt_threshold h i).le)) hi.le) (sub_nonneg.mpr (by simpa [hq] using hge))

private lemma energyRate_eq (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) :
    energyRate p e z = -(p.gamma * (2 * (z.1 - e.1) ^ 2 / (z.1 + e.1))) -
      ∑ i, dissipation p e z i := by
  have heq := congrArg Prod.fst he.equilibrium
  rw [field_monomer h] at heq
  have hbalance : p.lambda - p.gamma * e.1 = ∑ i, influx p e i := by
    exact sub_eq_zero.mp heq
  have hv : 0 < z.1 + e.1 := add_pos_of_nonneg_of_pos hz.1.1 he.pos
  have hV : p.lambda - p.gamma * z.1 = -p.gamma * (z.1 - e.1) + ∑ i, influx p e i :=
    by linarith only [hbalance]
  unfold energyRate
  rw [field_monomer h, hV, add_sub_assoc, mul_add, mul_sub (response e.1 z.1) (∑ i, influx p e i),
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, add_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg (-(p.gamma * _)),
    ← Finset.sum_neg_distrib]
  congr 1
  · unfold response
    field_simp [hv.ne']
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [energyRate_term h he hz]
    unfold dissipation loss
    ring

private lemma energyRate_nonpos (h : Positive p) {e z : State n} (he : Reference p e)
    (hz : z ∈ supportDomain e) :
    energyRate p e z ≤ 0 ∧ (energyRate p e z = 0 →
      z.1 = e.1 ∧ ∀ i, e.1 < threshold p i → z.2.1 i = 0) := by
  have hV : 0 < z.1 + e.1 := add_pos_of_nonneg_of_pos hz.1.1 he.pos
  have hγ := h.gam
  have hnn (i : Fin (n + 1)) : 0 ≤ dissipation p e z i :=
    add_nonneg (mul_nonneg (mul_nonneg (h.tau i).le
      (loss_bounds h he.pos hz.1.1 i (he.le_threshold i)).1) (hz.1.2 i).1)
      (dissipation_log_nonneg h he hz i)
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hnn i)
  have hp : 0 ≤ p.gamma * (2 * (z.1 - e.1) ^ 2 / (z.1 + e.1)) := by positivity
  rw [energyRate_eq h he hz]
  refine ⟨by linarith, fun hzero => ⟨?_, ?_⟩⟩
  · by_contra hne
    have hs : 0 < (z.1 - e.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < p.gamma * (2 * (z.1 - e.1) ^ 2 / (z.1 + e.1)) := by positivity
    linarith
  · intro i hi
    have hsingle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have hlog := dissipation_log_nonneg h he hz i
    have hcoeff := mul_pos (h.tau i) ((loss_bounds h he.pos hz.1.1 i (he.le_threshold i)).2 hi)
    by_contra hne
    have hzpos := (hz.1.2 i).1.lt_of_ne (Ne.symm hne)
    have hpos := mul_pos hcoeff hzpos
    have hstrict : 0 < dissipation p e z i := add_pos_of_pos_of_nonneg hpos hlog
    linarith only [hzero, hp, hsingle, hstrict]

private lemma support_forward (h : Positive p) {e : State n} {z : ℝ → State n}
    (hz : ForwardCurve p z) (h₀ : z 0 ∈ supportDomain e) :
    ∀ t ≥ 0, z t ∈ supportDomain e := by
  intro t ht
  rcases ht.eq_or_lt with ht | ht
  · rwa [← ht]
  exact ⟨forward_mem h hz h₀.1 t ht.le, fun i hi => forward_pos h hz h₀.1 i (h₀.2 i hi).1 ht⟩

private lemma energy_antitone (h : Positive p) {e : State n} (he : Reference p e)
    {z : ℝ → State n} (hz : ForwardCurve p z) (hm : ∀ t ≥ 0, z t ∈ supportDomain e) :
    AntitoneOn (fun t => energy p e (z t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => energyRate p e (z t))
    (convex_Ici 0) (fun t ht => (energy_deriv h he hz ht (hm t ht)).continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_)
  · have ht₀ : 0 ≤ t := interior_subset ht
    exact (energy_deriv h he hz ht₀ (hm t ht₀)).mono interior_subset
  · exact (energyRate_nonpos h he (hm t (interior_subset ht))).1

private lemma deriv_eq_zero_of_constant {f : ℝ → ℝ} {d t c : ℝ} (ht : 0 ≤ t)
    (hf : HasDerivWithinAt f d (Ici 0) t) (hc : ∀ s ≥ 0, f s = c) : d = 0 :=
  (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hf
    ((hasDerivWithinAt_const t (Ici 0) c).congr hc (hc t ht))

private lemma eq_of_energy_constant (h : Positive p) {e : State n} (he : Reference p e)
    (hini : Function.Injective (threshold p))
    {z : ℝ → State n} (hz : ForwardCurve p z)
    (hm : ∀ t ≥ 0, z t ∈ supportDomain e) (hconst : ∀ t ≥ 0, energy p e (z t) = energy p e (z 0)) :
    z 0 = e := by
  have profile (t : ℝ) (ht : 0 ≤ t) :
      (z t).1 = e.1 ∧ ∀ i, e.1 < threshold p i → (z t).2.1 i = 0 :=
    (energyRate_nonpos h he (hm t ht)).2
      (deriv_eq_zero_of_constant ht (energy_deriv h he hz ht (hm t ht)) hconst)
  have hU (t : ℝ) (ht : 0 ≤ t) (i : Fin (n + 1)) : (z t).2.1 i = e.2.1 i := by
    rcases (he.le_threshold i).eq_or_lt with hi | hi
    · have heq := congrArg Prod.fst he.equilibrium
      have hzq := deriv_eq_zero_of_constant ht (deriv_monomer hz ht) (fun s hs =>
        (profile s hs).1)
      rw [field_monomer h, (profile t ht).1] at hzq
      rw [field_monomer h] at heq
      have hlt (j : Fin (n + 1)) (hj : j ≠ i) : e.1 < threshold p j :=
        (he.le_threshold j).lt_of_ne fun hq => hj (hini (hq.symm.trans hi))
      have he0 (j : Fin (n + 1)) (hj : j ≠ i) : e.2.1 j = 0 :=
        le_antisymm (le_of_not_gt fun hp =>
          (hlt j hj).ne (reference_threshold h he j hp)) (he.mem.2 j).1
      have hsum (v : Fin (n + 1) → ℝ) (hv : ∀ j, j ≠ i → v j = 0) :
          (∑ j, p.tau j * (e.1 - recycling p j) * v j) =
            p.tau i * (e.1 - recycling p i) * v i :=
        Finset.sum_eq_single i (fun j _ hj => by rw [hv j hj, mul_zero])
          (fun hmem => (hmem (Finset.mem_univ i)).elim)
      rw [hsum _ (fun j hj => (profile t ht).2 j (hlt j hj))] at hzq
      rw [hsum _ he0] at heq
      change _ = (0 : ℝ) at heq
      have hc : 0 < p.tau i * (e.1 - recycling p i) := by
        rw [hi]
        exact mul_pos (h.tau i) (sub_pos.mpr (recycling_lt_threshold h i))
      exact mul_left_cancel₀ hc.ne' (by linarith [hzq, heq])
    · rw [(profile t ht).2 i hi]
      exact (le_antisymm (le_of_not_gt fun hp => hi.ne (reference_threshold h he i hp))
        (he.mem.2 i).1).symm
  refine Prod.ext (profile 0 le_rfl).1 (Prod.ext (funext (hU 0 le_rfl)) (funext fun i => ?_))
  have hw := deriv_eq_zero_of_constant le_rfl (deriv_aggregates hz le_rfl i)
    (fun s hs => hU s hs i)
  have heq := congrArg (fun y : State n => y.2.1 i) he.equilibrium
  rw [field_aggregate, hU 0 le_rfl i] at hw
  rw [field_aggregate] at heq
  change _ = (0 : ℝ) at heq
  exact mul_left_cancel₀ (h.beta i).ne' (by linarith only [hw, heq])

private noncomputable def sublevel (p : Params n) (e : State n) (M C : ℝ) : Set (State n) :=
  {z ∈ massSublevel p M | z ∈ supportDomain e ∧ energy p e z ≤ C}

private lemma compact_sublevel (h : Positive p) {e : State n} (he : Reference p e)
    (M C : ℝ) : IsCompact (sublevel p e M C) := by
  let B := massSublevel p M
  let A i := C / weight p e.1 i / (clearance p i / p.beta i)
  let D i := C / weight p e.1 i
  let lower (a c : ℝ) := a * Real.exp (-(c + a) / a)
  let T : Set (State n) := {z | ∀ i, 0 < e.2.1 i →
    lower (e.2.1 i) (A i) ≤ z.2.1 i ∧ lower (e.2.2 i) (D i) ≤ z.2.2 i}
  have hT : IsClosed T := by
    simp only [T, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (aggregates i).continuous).inter
        (isClosed_le continuous_const (excess i).continuous)
  have hs (z : State n) (hz : z ∈ B ∩ T) : z ∈ supportDomain e :=
    ⟨hz.1.1, fun i hi => by
      have hw : 0 < e.2.2 i := by
        rw [reference_excess h he]
        exact mul_pos (div_pos (clearance_pos h i) (h.beta i)) hi
      exact ⟨(mul_pos hi (Real.exp_pos _)).trans_le ((hz.2 i hi).1),
        (mul_pos hw (Real.exp_pos _)).trans_le ((hz.2 i hi).2)⟩⟩
  have heq : sublevel p e M C = (B ∩ T) ∩ {z | energy p e z ≤ C} := by
    ext z
    constructor
    · rintro ⟨hzB, hzS, hzE⟩
      refine ⟨⟨hzB, fun i hi => ?_⟩, hzE⟩
      obtain ⟨hu, hw⟩ := energyTerm_gaps h he hzS i
      have hβ := div_pos (clearance_pos h i) (h.beta i)
      have hv : 0 < z.1 + e.1 := add_pos_of_nonneg_of_pos hzS.1.1 he.pos
      have hV := (gap_nonneg_eq (mul_pos two_pos he.pos).le hv.le (fun _ => hv)).1
      have hbound : energyTerm p e z i ≤ C :=
        (Finset.single_le_sum (fun j _ => energyTerm_nonneg h he hzS j) (Finset.mem_univ i)).trans
          ((le_add_of_nonneg_left (mul_nonneg zero_le_two hV)).trans hzE)
      have hbound : clearance p i / p.beta i * gap (e.2.1 i) (z.2.1 i) +
          gap (e.2.2 i) (z.2.2 i) ≤ D i :=
        (le_div_iff₀' (weight_pos h he.pos i)).2 hbound
      have hwpos : 0 < e.2.2 i := by rw [reference_excess h he]; exact mul_pos hβ hi
      exact ⟨gap_lower hi (hzS.2 i hi).1
        ((le_div_iff₀' hβ).2 (le_trans (le_add_of_nonneg_right hw.1) hbound)),
        gap_lower hwpos (hzS.2 i hi).2
          (le_trans (le_add_of_nonneg_left (mul_nonneg hβ.le hu.1)) hbound)⟩
    · exact fun hz => ⟨hz.1.1, hs z hz.1, hz.2⟩
  rw [heq]
  have hBT : IsCompact (B ∩ T) := (compact_massSublevel h M).inter_right hT
  exact hBT.of_isClosed_subset (hBT.isClosed.isClosed_le
    (fun z hz => (energy_continuousAt h he (hs z hz)).continuousWithinAt) continuousOn_const)
    inter_subset_left

private lemma sublevel_forward (h : Positive p) {e : State n} (he : Reference p e)
    {d M C : ℝ} (hd : 0 < d) (hdγ : d ≤ p.gamma) (hdμ : ∀ i, d ≤ p.mu i) (hM : p.lambda ≤ d * M)
    {z : ℝ → State n} (hz : ForwardCurve p z) (h₀ : z 0 ∈ sublevel p e M C) :
    ∀ t ≥ 0, z t ∈ sublevel p e M C := by
  have hm := support_forward h hz h₀.2.1
  intro t ht
  exact ⟨forward_in_massSublevel h hd hdγ hdμ hM hz h₀.1 t ht, hm t ht,
    ((energy_antitone h he hz hm) (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht).trans h₀.2.2⟩

private lemma energy_attracts (h : Positive p) {e : State n} (he : Reference p e)
    (hini : Function.Injective (threshold p)) {z : ℝ → State n} (hz : ForwardCurve p z)
    (h₀ : z 0 ∈ supportDomain e) : Tendsto z atTop (𝓝 e) := by
  obtain ⟨d, hd, hdγ, hdμ⟩ := exists_decay h
  let M := max (total p (z 0)) (p.lambda / d)
  let C := energy p e (z 0)
  let K := sublevel p e M C
  have hM : p.lambda ≤ d * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  have hK := compact_sublevel h he M C
  have hInv : IsForwardInvariant (field p) K := by
    intro x hx
    obtain ⟨y, hy₀, hy⟩ := exists_forward h hx.2.1.1
    exact ⟨y, hy, hy₀, sublevel_forward h he hd hdγ hdμ hM hy (hy₀ ▸ hx)⟩
  have hzK : ∀ t ≥ 0, z t ∈ K := sublevel_forward h he hd hdγ hdμ hM hz
    ⟨⟨h₀.1, le_max_left _ _⟩, h₀, le_rfl⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    (field_locallyLipschitz p).locallyLipschitzOn
  have hLa := lasalle_of_antitoneOn (Z := {e}) hK hL hInv hz hzK
    (fun _ hx => energy_continuousAt h he hx.2.1)
    (energy_antitone h he hz (fun t ht => (hzK t ht).2.1)) (by
      intro x _ φ hφ hφ0 hφK hφconst
      rw [← hφ0]
      exact mem_singleton_iff.mpr (eq_of_energy_constant h he hini hφ
        (fun t ht => (hφK t ht).2.1) (fun t ht => by rw [hφconst t ht, hφ0])))
  exact tendsto_nhds.2 fun U hU heU => hLa.2.2 U hU
    (largestForwardInvariantSubset_subset.trans (singleton_subset_iff.mpr heU))

private lemma energy_stable (h : Positive p) {e : State n} (he : Reference p e) :
    IsLyapunovStable p (supportDomain e) e := by
  intro ε hε
  obtain ⟨d, hd, hdγ, hdμ⟩ := exists_decay h
  let M := max (total p e + 1) (p.lambda / d)
  have hM : p.lambda ≤ d * M := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  let K := sublevel p e M 1
  have hK := compact_sublevel h he M 1
  let bad := K ∩ (ball e ε)ᶜ
  have hb : IsCompact bad := hK.inter_right isOpen_ball.isClosed_compl
  have hsep : ∃ c > 0, c ≤ 1 ∧ ∀ x ∈ bad, c ≤ energy p e x := by
    rcases bad.eq_empty_or_nonempty with hb0 | hb1
    · exact ⟨1, one_pos, le_rfl, fun x hx => by simp [hb0] at hx⟩
    obtain ⟨x, hx, hmin⟩ := hb.exists_isMinOn hb1
      (fun _ hy => (energy_continuousAt h he hy.1.2.1).continuousWithinAt)
    have hpos : 0 < energy p e x := by
      have hv : 0 < x.1 + e.1 := add_pos_of_nonneg_of_pos hx.1.2.1.1.1 he.pos
      have hV := (gap_nonneg_eq (mul_pos two_pos he.pos).le hv.le (fun _ => hv)).1
      have hn : 0 ≤ energy p e x := add_nonneg (mul_nonneg zero_le_two hV)
        (Finset.sum_nonneg fun i _ => energyTerm_nonneg h he hx.1.2.1 i)
      exact hn.lt_of_ne fun hz => hx.2 (show x ∈ ball e ε from
        (energy_eq h he hx.1.2.1 hz.symm).symm ▸ mem_ball_self hε)
    exact ⟨min 1 (energy p e x), lt_min one_pos hpos, min_le_left _ _,
      fun y hy => (min_le_right _ _).trans (hmin hy)⟩
  obtain ⟨c, hc, hc1, hcBad⟩ := hsep
  have heS : e ∈ supportDomain e := ⟨he.mem, fun i hi => ⟨hi, by
    rw [reference_excess h he]; exact mul_pos (div_pos (clearance_pos h i) (h.beta i)) hi⟩⟩
  have heTot : total p e < M := (lt_add_one _).trans_le (le_max_left _ _)
  have htot : ∀ᶠ x in 𝓝 e, total p x < M := (total p).continuous.continuousAt
    (Iio_mem_nhds heTot)
  have henergy : ∀ᶠ x in 𝓝 e, energy p e x < c := (energy_continuousAt h he heS)
    (Iio_mem_nhds (by rwa [energy_self]))
  have hn := htot.and henergy
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, fun z hz hz₀ hd0 t ht => ?_⟩
  obtain ⟨hm, hc0⟩ := hclose (show z 0 ∈ ball e δ from hd0)
  have hmK : z 0 ∈ sublevel p e M c := ⟨⟨hz₀.1, hm.le⟩, hz₀, hc0.le⟩
  have hstay := sublevel_forward h he hd hdγ hdμ hM hz hmK t ht
  have hl := energy_antitone h he hz (support_forward h hz hz₀) self_mem_Ici
    (mem_Ici.2 ht) ht
  by_contra hnot
  have hzBad : z t ∈ bad := ⟨⟨hstay.1, hstay.2.1, hstay.2.2.trans hc1⟩, hnot⟩
  exact (not_lt_of_ge (hcBad _ hzBad)) (hl.trans_lt hc0)

private lemma reproduction_le_R0 (p : Params n) (i : Fin (n + 1)) :
    reproductionNumber p i ≤ R0 p :=
  Finset.le_sup' (reproductionNumber p) (Finset.mem_univ i)

private lemma threshold_injective (h : Positive p)
    (hi : Function.Injective (reproductionNumber p)) : Function.Injective (threshold p) := by
  intro i j hij
  apply hi
  rw [reproduction_eq h, reproduction_eq h, hij]

private lemma diseaseFree_stable (h : Positive p) (hi : Function.Injective (threshold p))
    (hR : R0 p ≤ 1) : IsGloballyAsymptoticallyStable p (stateSpace n) (diseaseFree p) := by
  obtain ⟨hmem, heq⟩ := diseaseFree_equilibrium h
  have href : Reference p (diseaseFree p) :=
    ⟨hmem, heq, div_pos h.lam h.gam, fun i => by
      have hb := (reproduction_le_R0 p i).trans hR
      rwa [reproduction_eq h, div_le_iff₀ (threshold_pos h i), one_mul] at hb⟩
  have hdom : supportDomain (diseaseFree p) = stateSpace n := by
    ext z
    simp [supportDomain, diseaseFree]
  refine ⟨hmem, heq, hdom ▸ energy_stable h href, fun z hz hz₀ => ?_⟩
  exact energy_attracts h href hi hz (hdom.symm ▸ hz₀)

private lemma endemic_support (h : Positive p) {i : Fin (n + 1)} {z : State n}
    (hi : 1 < reproductionNumber p i) :
    z ∈ supportDomain (endemic p i) ↔
      z ∈ stateSpace n ∧ 0 < z.2.1 i ∧ 0 < z.2.2 i := by
  obtain ⟨_, _, _, hu, _⟩ := endemic_equilibrium h i hi
  constructor
  · exact fun hz => ⟨hz.1, hz.2 i hu⟩
  · rintro ⟨hz, huz, hwz⟩
    refine ⟨hz, fun j hj => ?_⟩
    by_cases heq : j = i
    · exact heq ▸ ⟨huz, hwz⟩
    · rw [endemic_coordinates h i] at hj
      simp [heq] at hj

private def present (n : ℕ) (p : Params n) : Set (State n) :=
  {z ∈ stateSpace n | 0 < z.2.1 0 ∧ 0 < mass p z 0}

private lemma present_iff (h : Positive p) (z : State n) :
    z ∈ present n p ↔ z ∈ stateSpace n ∧ 0 < z.2.1 0 := by
  refine ⟨fun hz => ⟨hz.1, hz.2.1⟩, fun hz => ⟨hz.1, hz.2, ?_⟩⟩
  exact add_pos_of_nonneg_of_pos (hz.1.2 0).2 (mul_pos (h.x 0) hz.2)

private lemma endemic_stable (h : Positive p) (hinj : Function.Injective (threshold p))
    (hR : 1 < R0 p) (hmax : reproductionNumber p 0 = R0 p) :
    IsGloballyAsymptoticallyStable p (present n p) (endemic p 0) := by
  have hi : 1 < reproductionNumber p 0 := hmax ▸ hR
  obtain ⟨hmem, heq, hV, hU, hP⟩ := endemic_equilibrium h 0 hi
  have href : Reference p (endemic p 0) :=
    ⟨hmem, heq, hV, fun i => by
      have hw := reproduction_le_R0 p i
      rw [← hmax, reproduction_eq h, reproduction_eq h] at hw
      rw [endemic_coordinates h 0]
      exact (div_le_div_iff_of_pos_left (div_pos h.lam h.gam) (threshold_pos h i)
        (threshold_pos h 0)).mp hw⟩
  have hW : 0 < (endemic p 0).2.2 0 := by
    rw [reference_excess h href]
    exact mul_pos (div_pos (clearance_pos h 0) (h.beta 0)) hU
  refine ⟨⟨hmem, hU, hP⟩, heq, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hs⟩ := energy_stable h href ε hε
    have hw : ∀ᶠ z in 𝓝 (endemic p 0), 0 < z.2.2 0 :=
      ((excess (0 : Fin (n + 1))).continuous.continuousAt (x := endemic p 0))
        (Ioi_mem_nhds hW)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp hw
    refine ⟨min δ ρ, lt_min hδ hρ, fun z hz h₀ hzclose => hs z hz ?_
      (hzclose.trans_le (min_le_left _ _))⟩
    exact (endemic_support h hi).2 ⟨h₀.1, h₀.2.1, hρW (hzclose.trans_le (min_le_right _ _))⟩
  · intro z hz hz₀
    let y : ℝ → State n := fun t => z (t + 1)
    have hy : ForwardCurve p y := by
      intro t ht
      have hpos : 0 < t + 1 := by linarith [mem_Ici.mp ht]
      exact (((hz (t + 1) hpos.le).hasDerivAt (Ici_mem_nhds hpos)).comp_add_const t 1)
        |>.hasDerivWithinAt
    have h₁ := forward_pos h hz hz₀.1 0 hz₀.2.1 one_pos
    have hy₀ : y 0 ∈ supportDomain (endemic p 0) := (endemic_support h hi).2 (by
      simpa only [y, zero_add] using And.intro (forward_mem h hz hz₀.1 1 one_pos.le) h₁)
    have hlim := (energy_attracts h href hinj hy hy₀).comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    convert hlim using 1
    funext t
    change z t = z (t + -1 + 1)
    congr 1
    ring

private lemma unique_stable_of_attraction (h : Positive p) {a : State n}
    (ha : IsGloballyAsymptoticallyStable p (present n p) a) {e : State n}
    (he : e ∈ stateSpace n) (hs : IsLyapunovStable p (stateSpace n) e) : e = a := by
  by_contra hne
  let ε := dist e a / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  obtain ⟨δ, hδ, hstable⟩ := hs ε hε
  let d : State n := (0, fun _ => 1, 0)
  let perturb : ℝ → State n := fun t => e + t • d
  have hc : Continuous perturb := by unfold perturb; fun_prop
  have hball : ball e δ ∈ 𝓝 (perturb 0) := by
    simpa [perturb] using Metric.ball_mem_nhds e hδ
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), perturb t ∈ ball e δ :=
    hc.continuousAt hball
  obtain ⟨t, htball, ht⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hp : perturb t ∈ present n p := (present_iff h _).2 (by
    refine ⟨⟨by simpa [perturb, d] using he.1, fun i => ?_⟩, ?_⟩
    · change 0 ≤ e.2.1 i + t * 1 ∧ 0 ≤ e.2.2 i + t * 0
      exact ⟨by linarith [(he.2 i).1, mem_Ioi.mp ht], by simpa using (he.2 i).2⟩
    · change 0 < e.2.1 0 + t * 1
      linarith [(he.2 0).1, mem_Ioi.mp ht])
  obtain ⟨z, hz0, hz⟩ := exists_forward h hp.1
  have hnear := hstable z hz (hz0 ▸ hp.1) (hz0 ▸ htball)
  have hlim := ha.2.2.2 z hz (hz0 ▸ hp)
  have haBall : a ∈ closedBall e ε := isClosed_closedBall.mem_of_tendsto hlim
    ((eventually_ge_atTop 0).mono fun t ht => (hnear t ht).le)
  have hh : dist a e ≤ dist e a / 2 := haBall
  rw [dist_comm] at hh
  linarith [dist_pos.mpr hne]

-- The frozen statement names the injectivity premise, which is used in the proof.
set_option linter.unusedVariables false in
/-- **Competitive exclusion in the nucleated polymerization model.** For finitely many,
nonempty strains and strictly positive parameters, every initial state in `X` has a unique
forward solution remaining in `X`. With distinct strain reproduction numbers and
`R₀ = max_i R₀ⁱ`, the disease-free equilibrium is globally asymptotically stable on `X` when
`R₀ ≤ 1`. Every strain with `R₀ⁱ > 1` has the single-strain endemic equilibrium `endemic p i`.
If `R₀ > 1` and strain 1 attains the maximum, its equilibrium is globally asymptotically
stable on `X ∩ {U₁ > 0, P₁ > 0}`. It is the only equilibrium in `X` that is Lyapunov stable
relative to `X`, so the strain with the largest reproduction number alone propagates stably.

The source's positive solutions are interpreted as nonnegative solutions on its closed
state space: a strain initially absent stays absent. Uniqueness compares curves only on
`[0, ∞)`. The indexing `Fin (n + 1)` supplies the source's finite nonempty strain set, with
index `0` representing strain 1.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 2, System (6),
Theorem 1 and Appendix A. https://doi.org/10.1007/s00285-018-1280-4 -/
public theorem competitive_exclusion (n : ℕ) (p : Params n)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma)
    (hTau : ∀ i, 0 < p.tau i) (hBeta : ∀ i, 0 < p.beta i)
    (hMu : ∀ i, 0 < p.mu i) (hNucleus : ∀ i, 0 < p.x i) :
    (∀ z₀ ∈ stateSpace n, ∃ z : ℝ → State n, z 0 = z₀ ∧
      IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) ∧
      (∀ t, 0 ≤ t → z t ∈ stateSpace n) ∧
      ∀ y : ℝ → State n, IsIntegralCurveOn y (fun _ => field p) (Set.Ici 0) →
        y 0 = z₀ → Set.EqOn y z (Set.Ici 0)) ∧
    ∀ hdistinct : Function.Injective (reproductionNumber p),
    (R0 p ≤ 1 → IsGloballyAsymptoticallyStable p (stateSpace n) (diseaseFree p)) ∧
    (∀ i, 1 < reproductionNumber p i →
      endemic p i ∈ stateSpace n ∧ field p (endemic p i) = 0 ∧
      0 < (endemic p i).1 ∧ 0 < (endemic p i).2.1 i ∧ 0 < mass p (endemic p i) i) ∧
    (1 < R0 p → reproductionNumber p 0 = R0 p →
      IsGloballyAsymptoticallyStable p
        {z ∈ stateSpace n | 0 < z.2.1 0 ∧ 0 < mass p z 0} (endemic p 0) ∧
      ∀ e ∈ stateSpace n, field p e = 0 →
        IsLyapunovStable p (stateSpace n) e → e = endemic p 0)
    := by
  let h : Positive p := ⟨hLambda, hGamma, hTau, hBeta, hMu, hNucleus⟩
  refine ⟨?_, fun hdistinct => ?_⟩
  · intro z₀ hz₀
    obtain ⟨z, hz0, hz⟩ := exists_forward h hz₀
    exact ⟨z, hz0, hz, forward_mem h hz (hz0 ▸ hz₀), fun y hy hy0 =>
      forward_unique hy hz (hy0.trans hz0.symm)⟩
  have hinj := threshold_injective h hdistinct
  refine ⟨diseaseFree_stable h hinj, endemic_equilibrium h, fun hR hmax => ?_⟩
  have hstable := endemic_stable h hinj hR hmax
  exact ⟨hstable, fun e he _ hs => unique_stable_of_attraction h hstable he hs⟩

end WantedExt.Biology.PrionCompetitiveExclusionWanted
