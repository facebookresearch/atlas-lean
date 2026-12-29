/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CubicalRandomWalk.PathRecord
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.DonskerVector

/-!
# Random walks on a cubical complex converge to Brownian motion

`tendsto_randomWalk_brownian_endpoint`: on a locally finite cubical complex of dimension `n > 0`
with a connected incidence graph, the law of the endpoint after `m * n` moves of the random walk
that starts inside a top cell, with displacements uniform on `(-√(3 t₀ / m), √(3 t₀ / m))`,
converges weakly, as `m → ∞`, to the law of the Brownian motion on the complex, from the same point,
at the time `t₀`.
-/

@[expose] public section

namespace WantedExt.Biology.CubicalRandomWalkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.DonskerWanted MathlibExt.Probability.DonskerVector
open scoped ENNReal NNReal

/-- The normalised moves of the unfolded walk: `√(3n)` times the displacement in the chosen
coordinate. -/
private noncomputable def scaledMove (n : ℕ) (k : Fin n) (j : ℕ) (ω : ℕ → Fin n × ℝ) : ℝ :=
  if (ω j).1 = k then Real.sqrt (3 * n) * (ω j).2 else 0

private theorem measurable_scaledMove (n : ℕ) (k : Fin n) (j : ℕ) :
    Measurable (scaledMove n k j) := by
  have h1 : Measurable fun ω : ℕ → Fin n × ℝ => (ω j).1 :=
    measurable_fst.comp (measurable_pi_apply j)
  have h2 : Measurable fun ω : ℕ → Fin n × ℝ => (ω j).2 :=
    measurable_snd.comp (measurable_pi_apply j)
  exact Measurable.ite (h1 (measurableSet_singleton k)) (h2.const_mul _) measurable_const

/-- The law of a sequence of independent moves with displacements uniform on `(-1, 1)`. -/
private noncomputable def movesLaw (n : ℕ) : Measure (ℕ → Fin n × ℝ) :=
  Measure.infinitePi fun _ => stepLaw n 1

private instance isProbabilityMeasure_stepLaw_one (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (stepLaw n 1) :=
  isProbabilityMeasure_stepLaw (Nat.pos_of_ne_zero (NeZero.ne n)) one_pos

private instance isProbabilityMeasure_movesLaw (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (movesLaw n) := by
  unfold movesLaw
  infer_instance

/-- The path `t ↦ u₀ + √t₀ • z t` in `ℝⁿ`. -/
private noncomputable def unfoldedPath (n : ℕ) (t₀ : ℝ) (u₀ : Cube n)
    (z : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ)) : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) where
  toFun t k := u₀.1 k + Real.sqrt t₀ * z t k
  continuous_toFun := by fun_prop

private theorem continuous_unfoldedPath (n : ℕ) (t₀ : ℝ) (u₀ : Cube n) :
    Continuous (unfoldedPath n t₀ u₀) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun k => ?_)
  have h : Continuous fun p : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) × Set.Icc (0 : ℝ) 1 => p.1 p.2 k :=
    (continuous_apply k).comp continuous_eval
  exact continuous_const.add (continuous_const.mul h)

/-- The normalised paths whose unfolded path has the record of the crossing walk `w` and ends in
the set selected by `U`. -/
private def goodPaths {n : ℕ} {X : Type*} [MetricSpace X] {C : CubicalComplex n X} {A : FaceAtlas C}
    {c₀ : C.Cell n} (t₀ : ℝ) (u₀ : Cube n) (U : Set X) (w : CrossingWalk C A c₀) :
    Set C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) :=
  {z | CrossingRecord w.projected (unfoldedPath n t₀ u₀ z) ∧
    C.chart n (w.cells (Fin.last _)) ((w.frames (Fin.last _)).symm
      (foldPoint (unfoldedPath n t₀ u₀ z ⟨1, zero_le_one, le_rfl⟩))) ∈ U}

private theorem isOpen_goodPaths {n : ℕ} {X : Type*} [MetricSpace X] {C : CubicalComplex n X}
    {A : FaceAtlas C} {c₀ : C.Cell n} (t₀ : ℝ) (u₀ : Cube n) {U : Set X} (hU : IsOpen U)
    (w : CrossingWalk C A c₀) : IsOpen (goodPaths t₀ u₀ U w) := by
  have h1 := (isOpen_setOf_crossingRecord w.projected).preimage (continuous_unfoldedPath n t₀ u₀)
  have h2 : Continuous fun z : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) =>
      C.chart n (w.cells (Fin.last _)) ((w.frames (Fin.last _)).symm
        (foldPoint (unfoldedPath n t₀ u₀ z ⟨1, zero_le_one, le_rfl⟩))) :=
    (C.embedding n _).continuous.comp ((w.frames (Fin.last _)).symm.continuous.comp
      (continuous_foldPoint.comp
        ((continuous_eval_const _).comp (continuous_unfoldedPath n t₀ u₀))))
  exact h1.inter (hU.preimage h2)

/-- The displacement law on `(-h, h)` is the scaled displacement law on `(-1, 1)`. -/
private lemma map_mul_displacement {h : ℝ} (h0 : 0 < h) :
    (cond volume (Set.Ioo (-1 : ℝ) 1)).map (fun δ => h * δ) = cond volume (Set.Ioo (-h) h) := by
  ext s hs
  have hm : Measurable fun δ : ℝ => h * δ := measurable_const_mul h
  rw [Measure.map_apply hm hs, cond_apply measurableSet_Ioo, cond_apply measurableSet_Ioo]
  have hpre : Set.Ioo (-1 : ℝ) 1 ∩ (fun δ => h * δ) ⁻¹' s =
      (fun δ => h * δ) ⁻¹' (Set.Ioo (-h) h ∩ s) := by
    ext δ
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨?_, ?_⟩, h3⟩ <;> nlinarith
  rw [hpre, Real.volume_preimage_mul_left h0.ne', ← mul_assoc]
  congr 1
  rw [Real.volume_Ioo, Real.volume_Ioo, abs_of_pos (inv_pos.2 h0),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp

private lemma map_scale_stepLaw {n : ℕ} (hn : 0 < n) {h : ℝ} (h0 : 0 < h) :
    (stepLaw n 1).map (fun p => (p.1, h * p.2)) = stepLaw n h := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : IsProbabilityMeasure (cond volume (Set.Ioo (-1 : ℝ) 1)) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  unfold stepLaw
  rw [← map_mul_displacement h0]
  have h2 := Measure.map_prod_map (uniformOn (Set.univ : Set (Fin n)))
    (cond volume (Set.Ioo (-1 : ℝ) 1)) measurable_id (measurable_const_mul h)
  rw [Measure.map_id] at h2
  exact h2.symm

private lemma map_moves {n : ℕ} [NeZero n] {h : ℝ} (h0 : 0 < h) (M : ℕ) :
    (movesLaw n).map (fun ω (j : Fin M) => ((ω j).1, h * (ω j).2)) =
      Measure.pi fun _ : Fin M => stepLaw n h := by
  have hφ : Measurable fun p : Fin n × ℝ => (p.1, h * p.2) :=
    measurable_fst.prodMk (measurable_snd.const_mul h)
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → Fin n × ℝ) => ((ω j).1, h * (ω j).2))
      (movesLaw n) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stepLaw n 1)
      (X := fun _ (p : Fin n × ℝ) => (p.1, h * p.2)) fun _ => hφ
  have hm : ∀ j : ℕ, Measurable fun ω : ℕ → Fin n × ℝ => ((ω j).1, h * (ω j).2) := fun j =>
    hφ.comp (measurable_pi_apply j)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin M => (hm j).aemeasurable)).1
    (hind.precomp Fin.val_injective)]
  congr 1
  funext j
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw n 1) (j : ℕ)).map_eq
  rw [← map_scale_stepLaw (Nat.pos_of_ne_zero (NeZero.ne n)) h0]
  conv_rhs => rw [← h1]
  rw [Measure.map_map hφ (measurable_pi_apply _)]
  rfl

/-- The unfolded walk never stands on an integer level during the first `M` moves. -/
private def OffLevels {n : ℕ} : (M : ℕ) → (Fin n → ℝ) → (Fin M → Fin n × ℝ) → Prop
  | 0, x, _ => ∀ k, ∀ z : ℤ, x k ≠ z
  | M + 1, x, a => (∀ k, ∀ z : ℤ, x k ≠ z) ∧ OffLevels M (movePoint x (a 0)) (Fin.tail a)

private lemma OffLevels.position_ne {n M : ℕ} {x : Fin n → ℝ} {a : ℕ → Fin n × ℝ}
    (h : OffLevels M x fun i => a i) :
    ∀ j ≤ M, ∀ k, ∀ z : ℤ, unfoldedPosition j x (fun i => a i) k ≠ z := by
  induction M generalizing x a with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h
  | succ M ih =>
    intro j hj
    rcases j with _ | j
    · exact h.1
    · exact ih (a := fun i => a (i + 1)) h.2 j (by omega)

private lemma measurableSet_offLevels {n : ℕ} (M : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin M → Fin n × ℝ) | OffLevels M p.1 p.2} := by
  have hbase : MeasurableSet {x : Fin n → ℝ | ∀ k, ∀ z : ℤ, x k ≠ z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun z =>
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).compl
  induction M with
  | zero => exact hbase.preimage measurable_fst
  | succ M ih =>
    have hmove : Measurable fun p : (Fin n → ℝ) × (Fin n × ℝ) => movePoint p.1 p.2 :=
      measurable_of_fin_fst fun k => measurable_movePoint k
    have hmap : Measurable fun p : (Fin n → ℝ) × (Fin (M + 1) → Fin n × ℝ) =>
        (movePoint p.1 (p.2 0), Fin.tail p.2) :=
      (hmove.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd)
    exact (hbase.preimage measurable_fst).inter (ih.preimage hmap)

private lemma ae_offLevels {n : ℕ} (hn : 0 < n) {h : ℝ} (h0 : 0 < h) (M : ℕ) (x : Fin n → ℝ)
    (hx : ∀ k, ∀ z : ℤ, x k ≠ z) :
    ∀ᵐ a ∂(Measure.pi fun _ : Fin M => stepLaw n h), OffLevels M x a := by
  have := isProbabilityMeasure_stepLaw hn h0
  induction M generalizing x with
  | zero => exact ae_of_all _ fun _ => hx
  | succ M ih =>
    have hset : MeasurableSet {a : Fin (M + 1) → Fin n × ℝ | ¬OffLevels (M + 1) x a} :=
      ((measurableSet_offLevels (M + 1)).preimage measurable_prodMk_left).compl
    have hstep : ∀ᵐ a₀ ∂(stepLaw n h), ∀ k, ∀ z : ℤ, movePoint x a₀ k ≠ z := by
      have hz : ∀ᵐ a₀ ∂(stepLaw n h), ∀ z : ℤ, x a₀.1 + a₀.2 ≠ z := by
        refine ae_all_iff.2 fun z => ?_
        have hm : MeasurableSet {p : Fin n × ℝ | ¬x p.1 + p.2 ≠ z} := by
          have h1 : Measurable fun p : Fin n × ℝ => x p.1 + p.2 :=
            ((measurable_of_finite x).comp measurable_fst).add measurable_snd
          simpa using measurableSet_eq_fun h1 measurable_const
        have h2 : IsProbabilityMeasure (cond volume (Set.Ioo (-h) h)) :=
          cond_isProbabilityMeasure_of_finite (by simp; linarith) (by simp)
        rw [ae_iff, stepLaw, Measure.measure_prod_null hm]
        refine ae_of_all _ fun k => ?_
        refine cond_absolutelyContinuous (measure_mono_null (t := {z - x k}) (fun δ hδ => ?_)
          (measure_singleton _))
        have h3 : x k + δ = z := by simpa using hδ
        exact Set.mem_singleton_iff.2 (by linarith)
      filter_upwards [hz] with a₀ h1 k z
      by_cases hk : k = a₀.1
      · subst hk; rw [movePoint, Function.update_self]; exact h1 z
      · rw [movePoint, Function.update_of_ne hk]; exact hx k z
    rw [ae_iff, ← lintegral_indicator_one hset,
      lintegral_pi_succ _ (measurable_one.indicator hset)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hstep] with a₀ h1
    have h2 := ih (movePoint x a₀) h1
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h2] with b h3
    have h4 : OffLevels (M + 1) x (Fin.cons a₀ b : Fin (M + 1) → Fin n × ℝ) :=
      ⟨hx, by rwa [Fin.cons_zero, Fin.tail_cons]⟩
    exact Set.indicator_of_notMem (s := {a | ¬OffLevels (M + 1) x a}) (fun hcon => hcon h4) _

private lemma unfoldedPosition_eq_sum {n : ℕ} (x : Fin n → ℝ) (a : ℕ → Fin n × ℝ) (j : ℕ)
    (k : Fin n) : unfoldedPosition j x (fun i => a i) k =
      x k + ∑ i ∈ Finset.range j, if (a i).1 = k then (a i).2 else 0 := by
  induction j with
  | zero => simp [unfoldedPosition]
  | succ j ih =>
    rw [unfoldedPosition_succ, Finset.sum_range_succ, ← add_assoc, ← ih]
    by_cases hk : (a j).1 = k
    · subst hk; simp [movePoint]
    · simp [movePoint, hk, Function.update_of_ne (Ne.symm hk)]

/-- The unfolded path interpolates the positions of the unfolded walk linearly. -/
private lemma unfoldedPath_donskerPath {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {t₀ : ℝ} (ht : 0 < t₀)
    (u₀ : Cube n) (ω : ℕ → Fin n × ℝ) {j : ℕ} (hj : j < m * n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {t : Set.Icc (0 : ℝ) 1}
    (htj : (t : ℝ) * (m * n : ℕ) = j + θ) (k : Fin n) :
    unfoldedPath n t₀ u₀ (donskerPath (m * n) (scaledMove n) ω) t k =
      (1 - θ) * unfoldedPosition j (fun i => u₀.1 i)
        (fun i => ((ω i).1, Real.sqrt (3 * t₀ / m) * (ω i).2)) k +
      θ * unfoldedPosition (j + 1) (fun i => u₀.1 i)
        (fun i => ((ω i).1, Real.sqrt (3 * t₀ / m) * (ω i).2)) k := by
  set M := m * n with hM
  set h := Real.sqrt (3 * t₀ / m) with hh
  have hM0 : 0 < M := Nat.mul_pos hm hn
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hc : Real.sqrt t₀ / Real.sqrt M * Real.sqrt (3 * n) = h := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.sqrt_div ht.le, ← Real.sqrt_mul (by positivity), hh]
    congr 1
    rw [hM]; push_cast; field_simp
  set D : ℕ → ℝ := fun i => if (ω i).1 = k then h * (ω i).2 else 0 with hD
  have hX : ∀ i, Real.sqrt t₀ * (scaledMove n k i ω / Real.sqrt M) = D i := fun i => by
    simp only [scaledMove, hD]
    split_ifs
    · rw [← hc]; ring
    · simp
  have hP : ∀ j, unfoldedPosition j (fun i => u₀.1 i) (fun i => ((ω i).1, h * (ω i).2)) k =
      u₀.1 k + ∑ i ∈ Finset.range j, D i := fun j =>
    unfoldedPosition_eq_sum _ (fun i => ((ω i).1, h * (ω i).2)) j k
  rw [hP, hP]
  change u₀.1 k + Real.sqrt t₀ * donskerProcess M (scaledMove n k) ω t = _
  have hsum : ∀ j, Real.sqrt t₀ * ((∑ i ∈ Finset.range j, scaledMove n k i ω) / Real.sqrt M) =
      ∑ i ∈ Finset.range j, D i := fun j => by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hX i
  rw [donskerProcess_apply_eq M _ ω t hM0.ne', mul_comm (M : ℝ), htj, add_div, mul_add, hsum]
  rcases hθ.2.lt_or_eq with hθ1 | hθ1
  · have hfl : ⌊(j : ℝ) + θ⌋₊ = j := by
      rw [Nat.floor_eq_iff (by have := hθ.1; positivity)]
      constructor <;> linarith [hθ.1]
    rw [hfl, ite_eq_left hj, Finset.sum_range_succ, show (j : ℝ) + θ - j = θ by ring]
    have := hX j
    rw [show Real.sqrt t₀ * (scaledMove n k j ω * θ / Real.sqrt M) =
      Real.sqrt t₀ * (scaledMove n k j ω / Real.sqrt M) * θ by ring, this]
    ring
  · have hfl : ⌊(j : ℝ) + θ⌋₊ = j + 1 := by
      rw [hθ1]; exact_mod_cast Nat.floor_natCast (j + 1)
    rw [hfl, hθ1]
    push_cast
    simp

private theorem sum_goodPaths_le {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    {C : CubicalComplex n X} (A : FaceAtlas C) {t₀ : ℝ} (ht : 0 < t₀) (c₀ : C.Cell n)
    (u₀ : Cube n) (hu : u₀ ∈ cubeInterior n) {U : Set X} (hU : IsOpen U)
    (T : Finset (CrossingWalk C A c₀)) {m : ℕ} (hm : 0 < m)
    (hm1 : Real.sqrt (3 * t₀ / m) < 1) :
    ∑ w ∈ T, crossingWeight w *
        movesLaw n {ω | donskerPath (m * n) (scaledMove n) ω ∈ goodPaths t₀ u₀ U w} ≤
      ∫⁻ a, (C.chart n (walkState A (m * n) (c₀, u₀) a).1 ⁻¹' U).indicator 1
          (walkState A (m * n) (c₀, u₀) a).2
        ∂(Measure.pi fun _ : Fin (m * n) => moveMeasure n t₀ m) := by
  have : NeZero n := ⟨hn.ne'⟩
  set M := m * n with hM
  set h := Real.sqrt (3 * t₀ / m) with hh
  have hM0 : 0 < M := Nat.mul_pos hm hn
  have h0 : 0 < h := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    exact Real.sqrt_pos.2 (by positivity)
  set x : Fin n → ℝ := fun i => u₀.1 i with hx
  have hxoff : ∀ k, ∀ z : ℤ, x k ≠ z := fun k z hz => by
    have h1 := hu k
    change x k = z at hz
    rw [show u₀.1 k = x k from rfl, hz] at h1
    have h2 : (0 : ℤ) < z := by exact_mod_cast h1.1
    have h3 : z < 1 := by exact_mod_cast h1.2
    omega
  have hfold : IsometryEquiv.refl (Cube n) u₀ = foldPoint x := by
    ext i
    change u₀.1 i = foldCoordinate (x i)
    have h7 := hu i
    rw [foldCoordinate_of_mem (j := 0) (by simpa using h7.1.le) (by simpa using h7.2.le)]
    simp [hx]
  let f : C.Cell n → Cube n → ℝ≥0∞ := fun c => (C.chart n c ⁻¹' U).indicator 1
  have hf : ∀ c, Measurable (f c) := fun c =>
    measurable_one.indicator (hU.preimage (C.embedding n c).continuous).measurableSet
  have hlift := lintegral_walkState hn A h0 hm1 f hf M c₀ (IsometryEquiv.refl _) u₀ x hxoff hfold
  refine le_of_le_of_eq ?_ hlift.symm
  let φ : (ℕ → Fin n × ℝ) → ℕ → Fin n × ℝ := fun ω i => ((ω i).1, h * (ω i).2)
  have hφ : Measurable fun (ω : ℕ → Fin n × ℝ) (j : Fin M) => φ ω j :=
    measurable_pi_iff.2 fun j => (measurable_fst.comp (measurable_pi_apply _)).prodMk
      ((measurable_snd.comp (measurable_pi_apply _)).const_mul h)
  have hlaw : (movesLaw n).map (fun ω (j : Fin M) => φ ω j) =
      Measure.pi fun _ : Fin M => stepLaw n h := map_moves h0 M
  have hoff : ∀ᵐ ω ∂(movesLaw n), OffLevels M x fun i : Fin M => φ ω i := by
    have h1 := ae_offLevels hn h0 M x hxoff
    rw [← hlaw] at h1
    exact ae_of_ae_map hφ.aemeasurable h1
  have hsmall : ∀ᵐ ω ∂(movesLaw n), ∀ j, |(φ ω j).2| < 1 := by
    refine ae_all_iff.2 fun j => ?_
    have h2 : IsProbabilityMeasure (cond volume (Set.Ioo (-1 : ℝ) 1)) :=
      cond_isProbabilityMeasure_of_finite (by simp) (by simp)
    have h3 : ∀ᵐ p ∂(stepLaw n 1), p.2 ∈ Set.Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem measurableSet_Ioo)
    have h4 := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw n 1)
      j).quasiMeasurePreserving.ae h3
    filter_upwards [h4] with ω h5
    change |h * (ω j).2| < 1
    have h6 : |(ω j).2| < 1 := abs_lt.2 h5
    rw [abs_mul, abs_of_pos h0]
    nlinarith [abs_nonneg (ω j).2]
  rw [← hlaw, lintegral_map (measurable_unfoldedAverage_right A f hf M x c₀ _) hφ]
  have hset : ∀ w : CrossingWalk C A c₀,
      MeasurableSet {ω | donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w} := fun w =>
    measurable_donskerPath (measurable_scaledMove n) M (isOpen_goodPaths t₀ u₀ hU w).measurableSet
  have hmeas : ∀ w ∈ T, Measurable fun ω => crossingWeight w *
      ({ω | donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w}.indicator 1 ω : ℝ≥0∞) :=
    fun w _ => (measurable_one.indicator (hset w)).const_mul _
  have hsum : ∑ w ∈ T, crossingWeight w *
      movesLaw n {ω | donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w} =
      ∫⁻ ω, ∑ w ∈ T, crossingWeight w *
        ({ω | donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w}.indicator 1 ω : ℝ≥0∞)
          ∂(movesLaw n) := by
    rw [lintegral_finsetSum _ hmeas]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hset w)),
      lintegral_indicator_one (hset w)]
  rw [hsum]
  refine lintegral_mono_ae ?_
  filter_upwards [hoff, hsmall] with ω h1 h2
  classical
  set y := unfoldedPath n t₀ u₀ (donskerPath M (scaledMove n) ω) with hy
  set l := (unfoldedCrossings M x fun i => φ ω i).destutter (· ≠ ·) with hl
  have hrec : ∀ w ∈ T, donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w →
      List.ofFn w.projected = l := fun w _ hw => by
    have h3 := hw.1.faceRecord fun i j hij => w.projected_ne hij
    exact (destutter_unfoldedCrossings hM0 x (φ ω) (h1.position_ne) (fun j _ => h2 j) y
      (fun j hj θ hθ t ht' k => unfoldedPath_donskerPath hn hm ht u₀ ω hj hθ ht' k) h3).symm
  have hend : y ⟨1, zero_le_one, le_rfl⟩ = unfoldedPosition M x fun i => φ ω i := by
    obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    funext k
    have h3 := unfoldedPath_donskerPath hn hm ht u₀ ω (j := M') (by omega) (θ := 1)
      ⟨zero_le_one, le_rfl⟩ (t := ⟨1, zero_le_one, le_rfl⟩)
      (by rw [← hM, hM']; push_cast; ring) k
    rw [sub_self, zero_mul, zero_add, one_mul] at h3
    rw [hM']
    exact h3
  set g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞ := fun c' F' =>
    f c' (F'.symm (foldPoint (unfoldedPosition M x fun i => φ ω i))) with hg
  have hterm : ∀ w ∈ T, crossingWeight w *
      ({ω | donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w}.indicator 1 ω : ℝ≥0∞) =
      if donskerPath M (scaledMove n) ω ∈ goodPaths t₀ u₀ U w then
        crossingWeight w * g (w.cells (Fin.last _)) (w.frames (Fin.last _)) else 0 := by
    intro w _
    split_ifs with hw
    · congr 1
      rw [Set.indicator_of_mem (show ω ∈ {ω | donskerPath M (scaledMove n) ω ∈
        goodPaths t₀ u₀ U w} from hw)]
      have h3 : C.chart n (w.cells (Fin.last _)) ((w.frames (Fin.last _)).symm
        (foldPoint (y ⟨1, zero_le_one, le_rfl⟩))) ∈ U := hw.2
      rw [hend] at h3
      exact (Set.indicator_of_mem (s := C.chart n (w.cells (Fin.last _)) ⁻¹' U) h3
        (1 : Cube n → ℝ≥0∞)).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | donskerPath M (scaledMove n) ω ∈
        goodPaths t₀ u₀ U w} from hw), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine (sum_crossingWeight_mul_le A c₀ l _ (fun w hw => ?_) g).trans ?_
  · exact hrec w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2
  · rw [hl, recordOp_destutter]
    exact le_of_eq rfl

/-- Independent random variables, one of them without atoms, almost surely differ. -/
private lemma ae_ne_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V W : Ω → ℝ} (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hVW : IndepFun V W P) (hatom : ∀ x, P.map W {x} = 0) : ∀ᵐ ω ∂P, V ω ≠ W ω := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h1 : ∀ᵐ p ∂(P.map V).prod (P.map W), p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae hset).2 (ae_of_all _ fun x => ?_)
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (hatom x)
    exact (not_not.1 hy).symm
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hV hW).1 hVW] at h1
  exact ae_of_ae_map (hV.prodMk hW) h1

/-- The maximum of a Brownian path over an interval that starts at a positive time has no atom. -/
private lemma ae_not_max_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {a b : ℝ≥0} (ha : 0 < a)
    (v : ℝ) : ∀ᵐ ω ∂P, ¬∃ t ∈ Set.Icc a b, B t ω = v ∧ ∀ s ∈ Set.Icc a b, B s ω ≤ v := by
  by_cases hab : a ≤ b
  swap
  · exact ae_of_all _ fun ω ⟨t, ht, _⟩ => hab (ht.1.trans ht.2)
  have : Nonempty (Set.Icc (0 : ℝ≥0) (b - a)) := ⟨⟨0, le_rfl, zero_le⟩⟩
  let d : ℕ → Set.Icc (0 : ℝ≥0) (b - a) := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hdI : ∀ m, a + d m ∈ Set.Icc a b := fun m =>
    ⟨le_self_add, by
      calc a + (d m : ℝ≥0) ≤ a + (b - a) := by gcongr; exact (d m).2.2
        _ = b := add_tsub_cancel_of_le hab⟩
  let S : Ω → ℝ := fun ω => ⨆ m, (B (a + d m) ω - B a ω)
  have hS : AEMeasurable S P := .iSup fun m => (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hψ : Measurable fun z : Set.Iic a → ℝ => z ⟨a, le_rfl⟩ := measurable_pi_apply _
  have hind : IndepFun (fun ω => v - S ω) (B a) P := by
    have h := (hB.indepFun_shift a).comp (φ := fun z : ℝ≥0 → ℝ => v - ⨆ m, z (d m))
      (ψ := fun z : Set.Iic a → ℝ => z ⟨a, le_rfl⟩)
      (measurable_const.sub (Measurable.iSup fun m => measurable_pi_apply _))
      hψ
    exact h
  have hatom : ∀ x, P.map (B a) {x} = 0 := fun x => by
    rw [(hB.hasLaw_eval a).map_eq]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := a) ha.ne'
    exact measure_singleton x
  filter_upwards [ae_ne_of_indepFun (hS.const_sub v) (hB.aemeasurable a) hind hatom, hB.cont]
    with ω hω hc ⟨t, ht, htv, hmax⟩
  apply hω
  have hle : ∀ m, B (a + d m) ω - B a ω ≤ v - B a ω := fun m =>
    sub_le_sub_right (hmax _ (hdI m)) _
  have hSv : S ω = v - B a ω := by
    refine le_antisymm (ciSup_le hle) (le_of_forall_lt fun c hcv => ?_)
    have hcont : Continuous fun s : Set.Icc (0 : ℝ≥0) (b - a) => B (a + s) ω - B a ω := by
      fun_prop
    have hmem : (⟨t - a, zero_le, tsub_le_tsub_right ht.2 a⟩ : Set.Icc (0 : ℝ≥0) (b - a)) ∈
        {s : Set.Icc (0 : ℝ≥0) (b - a) | c < B (a + s) ω - B a ω} := by
      change c < B (a + (t - a)) ω - B a ω
      rw [add_tsub_cancel_of_le ht.1, htv]
      exact hcv
    obtain ⟨m, hm⟩ := hd.exists_mem_open (isOpen_lt continuous_const hcont) ⟨_, hmem⟩
    exact lt_of_lt_of_le hm (le_ciSup (f := fun m => B (a + d m) ω - B a ω)
      ⟨v - B a ω, by rintro _ ⟨m, rfl⟩; exact hle m⟩ m)
  rw [hSv]; ring

private theorem countable_ratTimes : ratTimes.Countable := by
  have h : ratTimes = (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext t; simp [ratTimes, eq_comm]
  rw [h]
  exact (Set.countable_range _).preimage Subtype.val_injective

private theorem ae_crossesLevels {n : ℕ} {t₀ : ℝ} (ht : 0 < t₀) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (b : Fin n → ℝ≥0 → Ω → ℝ)
    (hb : ∀ i, IsBrownianReal (b i) P) (u₀ : Cube n)
    (Z : Ω → C(Set.Icc (0 : ℝ) 1, Fin n → ℝ))
    (hZ : ∀ᵐ ω ∂P, ∀ (t : Set.Icc (0 : ℝ) 1) k,
      Real.sqrt t₀ * Z ω t k = b k ⟨t₀ * t.1, mul_nonneg ht.le t.2.1⟩ ω) :
    ∀ᵐ ω ∂P, CrossesLevels (unfoldedPath n t₀ u₀ (Z ω)) := by
  let τ : Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun t => ⟨t₀ * t.1, mul_nonneg ht.le t.2.1⟩
  have key : ∀ᵐ ω ∂P, ∀ p ∈ ratTimes, ∀ q ∈ ratTimes, 0 < (p : ℝ) → ∀ (k : Fin n) (z : ℤ),
      (¬∃ s ∈ Set.Icc (τ p) (τ q), b k s ω = z - u₀.1 k ∧
        ∀ s' ∈ Set.Icc (τ p) (τ q), b k s' ω ≤ z - u₀.1 k) ∧
      ¬∃ s ∈ Set.Icc (τ p) (τ q), (-b k) s ω = -(z - u₀.1 k) ∧
        ∀ s' ∈ Set.Icc (τ p) (τ q), (-b k) s' ω ≤ -(z - u₀.1 k) := by
    refine (ae_ball_iff countable_ratTimes).2 fun p _ => (ae_ball_iff countable_ratTimes).2
      fun q _ => ?_
    by_cases hp : 0 < (p : ℝ)
    · have hp' : 0 < τ p := NNReal.coe_pos.1 (mul_pos ht hp)
      have : ∀ᵐ ω ∂P, ∀ (k : Fin n) (z : ℤ),
          (¬∃ s ∈ Set.Icc (τ p) (τ q), b k s ω = z - u₀.1 k ∧
            ∀ s' ∈ Set.Icc (τ p) (τ q), b k s' ω ≤ z - u₀.1 k) ∧
          ¬∃ s ∈ Set.Icc (τ p) (τ q), (-b k) s ω = -(z - u₀.1 k) ∧
            ∀ s' ∈ Set.Icc (τ p) (τ q), (-b k) s' ω ≤ -(z - u₀.1 k) :=
        ae_all_iff.2 fun k => ae_all_iff.2 fun z =>
          (ae_not_max_eq (hb k) hp' _).and (ae_not_max_eq (hb k).neg hp' _)
      exact this.mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hp
  filter_upwards [key, hZ] with ω hω hZω p hp q hq hp0 hpq k z ⟨t, htpq, htz⟩
  have hval : ∀ t, unfoldedPath n t₀ u₀ (Z ω) t k = u₀.1 k + b k (τ t) ω := fun t => by
    change u₀.1 k + Real.sqrt t₀ * Z ω t k = _
    rw [hZω]
  have hmem : ∀ t, t ∈ Set.Icc p q → τ t ∈ Set.Icc (τ p) (τ q) := fun t h =>
    ⟨NNReal.coe_le_coe.1 (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h.1) ht.le),
      NNReal.coe_le_coe.1 (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 h.2) ht.le)⟩
  have hsurj : ∀ s ∈ Set.Icc (τ p) (τ q), ∃ t ∈ Set.Icc p q, τ t = s := fun s hs => by
    have h1 : t₀ * (p : ℝ) ≤ s := NNReal.coe_le_coe.2 hs.1
    have h2 : (s : ℝ) ≤ t₀ * q := NNReal.coe_le_coe.2 hs.2
    have h3 : (p : ℝ) ≤ s / t₀ := (le_div_iff₀ ht).2 (by linarith)
    have h4 : (s : ℝ) / t₀ ≤ q := (div_le_iff₀ ht).2 (by linarith)
    refine ⟨⟨s / t₀, p.2.1.trans h3, h4.trans q.2.2⟩, ⟨h3, h4⟩, NNReal.coe_injective ?_⟩
    change t₀ * ((s : ℝ) / t₀) = s
    field_simp
  obtain ⟨h1, h2⟩ := hω p hp q hq hp0 k z
  rw [hval] at htz
  constructor
  · by_contra hcon
    push Not at hcon
    refine h2 ⟨τ t, hmem t htpq, by simp only [Pi.neg_apply]; linarith, fun s hs => ?_⟩
    obtain ⟨t', ht', rfl⟩ := hsurj s hs
    have := hcon t' ht'
    rw [hval] at this
    simp only [Pi.neg_apply]; linarith
  · by_contra hcon
    push Not at hcon
    refine h1 ⟨τ t, hmem t htpq, by linarith, fun s hs => ?_⟩
    obtain ⟨t', ht', rfl⟩ := hsurj s hs
    have := hcon t' ht'
    rw [hval] at this
    linarith

private theorem projectedCylinder_le {n : ℕ} {X : Type*} [MetricSpace X] {C : CubicalComplex n X}
    {A : FaceAtlas C} {t₀ : ℝ} (ht : 0 < t₀) {c₀ : C.Cell n} {u₀ : Cube n}
    (hu : u₀ ∈ cubeInterior n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (b : Fin n → ℝ≥0 → Ω → ℝ) (hb : ∀ i, IsBrownianReal (b i) P)
    (ρ : Ω → C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hρ : ∀ᵐ ω ∂P, ∀ t i, (ρ ω t).1 i = foldCoordinate (u₀.1 i + b i ⟨t.1, t.2.1⟩ ω))
    (R : ProbabilityMeasure C(Set.Icc (0 : ℝ) t₀, Cube n)) (hR : HasLaw ρ (R : Measure _) P)
    (Z : Ω → C(Set.Icc (0 : ℝ) 1, Fin n → ℝ))
    (hZ : ∀ᵐ ω ∂P, ∀ (t : Set.Icc (0 : ℝ) 1) k,
      Real.sqrt t₀ * Z ω t k = b k ⟨t₀ * t.1, mul_nonneg ht.le t.2.1⟩ ω)
    {U : Set X} (hU : IsOpen U) (w : CrossingWalk C A c₀) :
    (R : Measure _) (projectedCylinder C A c₀ t₀ ht w U) ≤ P {ω | Z ω ∈ goodPaths t₀ u₀ U w} := by
  have hBorel : BorelSpace C(Set.Icc (0 : ℝ) t₀, Cube n) := ⟨rfl⟩
  let o : Set.Icc (0 : ℝ) t₀ := ⟨0, le_rfl, ht.le⟩
  let e : Set.Icc (0 : ℝ) t₀ := ⟨t₀, ht.le, le_rfl⟩
  let sc : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) t₀) :=
    ⟨fun t => ⟨t₀ * t.1, mul_nonneg ht.le t.2.1, by nlinarith [t.2.2]⟩, by fun_prop⟩
  let Q : Set (Fin (w.steps + 1) → Set.Icc (0 : ℝ) 1) :=
    {q | StrictMono q ∧ (∀ i, 0 < (q i : ℝ)) ∧ ∀ i, q i ∈ ratTimes}
  have hQs : Q ⊆ Set.univ.pi fun _ => ratTimes := fun q hq i _ => hq.2.2 i
  have hQ : Q.Countable := (Set.countable_univ_pi fun _ => countable_ratTimes).mono hQs
  -- A Borel set of paths that contains the cylinder.
  let G : Set C(Set.Icc (0 : ℝ) t₀, Cube n) :=
    (⋃ q ∈ Q, (fun η : C(Set.Icc (0 : ℝ) t₀, Cube n) => η.comp sc) ⁻¹'
        {η | RecordWindows w.projected q η}) ∩
      {η | C.chart n (w.cells (Fin.last _)) ((w.frames (Fin.last _)).symm (η e)) ∈ U}
  let N : Set C(Set.Icc (0 : ℝ) t₀, Cube n) := {η | η o ∉ cubeInterior n}
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter (MeasurableSet.biUnion hQ fun q _ => ?_) ?_
    · have h1 : @Measurable _ _ _ (borel _)
          (fun η : C(Set.Icc (0 : ℝ) t₀, Cube n) => η.comp sc) := by
        borelize C(Set.Icc (0 : ℝ) 1, Cube n)
        exact (ContinuousMap.continuous_precomp sc).measurable
      exact h1 (measurableSet_setOf_recordWindows w.projected q)
    · have h2 : Continuous fun η : C(Set.Icc (0 : ℝ) t₀, Cube n) =>
          C.chart n (w.cells (Fin.last _)) ((w.frames (Fin.last _)).symm (η e)) :=
        (C.embedding n _).continuous.comp ((w.frames (Fin.last _)).symm.continuous.comp
          (continuous_eval_const e))
      exact (hU.preimage h2).measurableSet
  have hN : MeasurableSet N :=
    ((isOpen_cubeInterior n).preimage (continuous_eval_const o)).measurableSet.compl
  have hsub : projectedCylinder C A c₀ t₀ ht w U ⊆ G ∪ N := by
    rintro η ⟨hrec, hint, hmem⟩
    by_cases h0 : η o ∈ cubeInterior n
    · left
      refine ⟨?_, hmem⟩
      have hrec' : FaceRecord 1 (fun s u => u ∈ sideFace n s) (η.comp sc) w.steps w.projected := by
        obtain ⟨τ, h1, h2, h3, h4⟩ := hrec
        let σ : Fin w.steps → Set.Icc (0 : ℝ) 1 := fun i =>
          ⟨(τ i : ℝ) / t₀, div_nonneg (τ i).2.1 ht.le, (div_le_one ht).2 (τ i).2.2⟩
        have hσ : ∀ i, sc (σ i) = τ i := fun i => Subtype.ext (by
          change t₀ * ((τ i : ℝ) / t₀) = τ i
          field_simp)
        have hle : ∀ i t, σ i ≤ t ↔ τ i ≤ sc t := fun i t => by
          rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe]
          change (τ i : ℝ) / t₀ ≤ t ↔ (τ i : ℝ) ≤ t₀ * t
          rw [div_le_iff₀ ht, mul_comm]
        refine ⟨σ, fun i j hij => ?_, fun i => ?_, h3, fun t s hs => ?_⟩
        · exact div_lt_div_of_pos_right (Subtype.coe_lt_coe.2 (h1 hij)) ht
        · change η (sc (σ i)) ∈ _
          rw [hσ]; exact h2 i
        · obtain ⟨i, h5, h6, h7⟩ := h4 (sc t) s hs
          exact ⟨i, (hle i t).2 h5, h6, fun j hj => h7 j ((hle j t).1 hj)⟩
      have h0' : (η.comp sc) ⟨0, le_rfl, zero_le_one⟩ ∈ cubeInterior n := by
        have : sc ⟨0, le_rfl, zero_le_one⟩ = o := Subtype.ext (mul_zero t₀)
        change η (sc _) ∈ _
        rwa [this]
      have h1' : (η.comp sc) ⟨1, zero_le_one, le_rfl⟩ ∈ cubeInterior n := by
        have : sc ⟨1, zero_le_one, le_rfl⟩ = e := Subtype.ext (mul_one t₀)
        change η (sc _) ∈ _
        rwa [this]
      obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_recordWindows hrec' h0' h1'
      exact Set.mem_biUnion (show q ∈ Q from ⟨hq1, hq2, hq3⟩) hq4
    · right; exact h0
  calc (R : Measure _) (projectedCylinder C A c₀ t₀ ht w U)
      ≤ (R : Measure _) (G ∪ N) := measure_mono hsub
    _ = P (ρ ⁻¹' (G ∪ N)) := by
        rw [← hR.map_eq, Measure.map_apply_of_aemeasurable hR.aemeasurable (hG.union hN)]
    _ ≤ P {ω | Z ω ∈ goodPaths t₀ u₀ U w} := by
        refine measure_mono_ae ?_
        have hzero : ∀ᵐ ω ∂P, ∀ i, b i 0 ω = 0 :=
          ae_all_iff.2 fun i => (hb i).eval_zero_ae_eq_zero
        filter_upwards [hρ, hZ, hzero, ae_crossesLevels ht b hb u₀ Z hZ] with ω h1 h2 h3 h4 h5
        have hfold : (ρ ω).comp sc = (⟨foldPoint, continuous_foldPoint⟩ : C(_, _)).comp
            (unfoldedPath n t₀ u₀ (Z ω)) := by
          ext t i
          change (ρ ω (sc t)).1 i = foldCoordinate (u₀.1 i + Real.sqrt t₀ * Z ω t i)
          rw [h1, h2]
          rfl
        have hN' : ρ ω ∉ N := by
          intro hcon
          refine hcon ?_
          have : ρ ω o = u₀ := by
            ext i
            rw [h1 o i]
            have h6 : b i ⟨o.1, o.2.1⟩ ω = 0 := h3 i
            rw [h6, add_zero]
            have h7 := hu i
            rw [foldCoordinate_of_mem (j := 0) (by simpa using h7.1.le) (by simpa using h7.2.le)]
            simp
          rw [this]; exact hu
        rcases h5 with ⟨h6, h7⟩ | h6
        swap
        · exact absurd h6 hN'
        obtain ⟨q, hq, h8⟩ := Set.mem_iUnion₂.1 h6
        have h9 : RecordWindows w.projected q ((ρ ω).comp sc) := h8
        rw [hfold] at h9
        refine ⟨h9.crossingRecord h4 hq.1 hq.2.1 hq.2.2, ?_⟩
        have h10 : foldPoint (unfoldedPath n t₀ u₀ (Z ω) ⟨1, zero_le_one, le_rfl⟩) = ρ ω e := by
          have h11 : sc ⟨1, zero_le_one, le_rfl⟩ = e := Subtype.ext (mul_one t₀)
          rw [← h11]
          exact (DFunLike.congr_fun hfold ⟨1, zero_le_one, le_rfl⟩).symm
        rw [h10]
        exact h7

private theorem endpoint_le_tsum {n : ℕ} {X : Type*} [MetricSpace X]
    {C : CubicalComplex n X} {A : FaceAtlas C} {c₀ : C.Cell n} {t₀ : ℝ} {ht : 0 < t₀} {x₀ : X}
    (B : @Measure (RegularPath C A c₀ t₀ ht x₀) (crossingMeasurableSpace C A c₀ t₀ ht x₀))
    (U : Set X) :
    B (regularEndpoint ⁻¹' U) ≤
      ∑' w : CrossingWalk C A c₀, B (Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht x₀ w U) := by
  refine (measure_mono fun η hη => ?_).trans (measure_iUnion_le _)
  obtain ⟨-, w, hw⟩ := η.2
  exact Set.mem_iUnion.2 ⟨w, hη, hw.2⟩

/-- The normalised move as a function of the coordinate and the displacement. -/
private noncomputable def scaledStep (n : ℕ) (p : Fin n × ℝ) (k : Fin n) : ℝ :=
  (if p.1 = k then 1 else 0) * (Real.sqrt (3 * n) * p.2)

private lemma scaledMove_eq (n : ℕ) (k : Fin n) (j : ℕ) (ω : ℕ → Fin n × ℝ) :
    scaledMove n k j ω = scaledStep n (ω j) k := by
  simp [scaledMove, scaledStep]

private lemma measurable_scaledStep (n : ℕ) : Measurable (scaledStep n) := by
  refine measurable_pi_iff.2 fun k => Measurable.mul ?_ (measurable_snd.const_mul _)
  exact Measurable.ite (measurable_fst (measurableSet_singleton k)) measurable_const
    measurable_const

private lemma integral_displacement (g : ℝ → ℝ) :
    ∫ δ, g δ ∂(cond volume (Set.Ioo (-1 : ℝ) 1)) = 2⁻¹ * ∫ δ in (-1 : ℝ)..1, g δ := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioo]
  norm_num

private lemma integral_coordinate {n : ℕ} [NeZero n] (k : Fin n) :
    ∫ i, (if i = k then (1 : ℝ) else 0) ∂(uniformOn (Set.univ : Set (Fin n))) = (n : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single k]
  · simp [measureReal_def, uniformOn_univ]
  · intro i _ hi; simp [hi]
  · simp

private theorem exists_tendstoInDistribution_scaledMove {n : ℕ} [NeZero n] {t₀ : ℝ} (ht : 0 < t₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (b : Fin n → ℝ≥0 → Ω → ℝ) (hb : ∀ i, IsBrownianReal (b i) P)
    (hind : iIndepFun (fun i ω t => b i t ω) P) :
    ∃ Z : Ω → C(Set.Icc (0 : ℝ) 1, Fin n → ℝ),
      (∀ᵐ ω ∂P, ∀ (t : Set.Icc (0 : ℝ) 1) k,
        Real.sqrt t₀ * Z ω t k = b k ⟨t₀ * t.1, mul_nonneg ht.le t.2.1⟩ ω) ∧
      TendstoInDistribution (fun N ω => donskerPath N (scaledMove n) ω) atTop Z
        (fun _ => movesLaw n) P := by
  let c : ℝ≥0 := ⟨t₀, ht.le⟩
  have hc : c ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  have hmp : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → Fin n × ℝ => ω j) (movesLaw n) (stepLaw n 1) :=
    fun j => measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw n 1) j
  have hint : ∀ g : Fin n × ℝ → ℝ, AEStronglyMeasurable g (stepLaw n 1) →
      ∫ ω, g (ω 0) ∂(movesLaw n) = ∫ p, g p ∂(stepLaw n 1) := fun g hg => by
    rw [← (hmp 0).map_eq, integral_map (hmp 0).measurable.aemeasurable]
    rwa [(hmp 0).map_eq]
  have hstepm : ∀ k, Measurable fun p => scaledStep n p k := fun k =>
    (measurable_pi_apply k).comp (measurable_scaledStep n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hprob : IsProbabilityMeasure (cond volume (Set.Ioo (-1 : ℝ) 1)) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hfun : ∀ j, (fun (ω : ℕ → Fin n × ℝ) (k : Fin n) => scaledMove n k j ω) =
      fun ω => scaledStep n (ω j) := fun j => by
    funext ω k
    exact scaledMove_eq n k j ω
  obtain ⟨Z, hZ, hlim⟩ := exists_tendstoInDistribution_donskerPath (P := movesLaw n) (P' := P)
    (scaledMove n) (measurable_scaledMove n)
    (by
      rw [show (fun (j : ℕ) (ω : ℕ → Fin n × ℝ) (k : Fin n) => scaledMove n k j ω) =
        fun j ω => scaledStep n (ω j) from funext hfun]
      exact iIndepFun_infinitePi (P := fun _ : ℕ => stepLaw n 1)
        (X := fun _ p => scaledStep n p) fun _ => measurable_scaledStep n)
    (fun j => by
      have h1 : IdentDistrib (fun ω : ℕ → Fin n × ℝ => ω j) (fun ω => ω 0) (movesLaw n)
          (movesLaw n) := ⟨(hmp j).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
            (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
      rw [hfun, hfun]
      exact h1.comp (measurable_scaledStep n))
    (fun k => by
      have h3 : ∀ᵐ p ∂(stepLaw n 1), p.2 ∈ Set.Ioo (-1 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_cond_mem measurableSet_Ioo)
      refine MemLp.of_bound (measurable_scaledMove n k 0).aestronglyMeasurable
        (Real.sqrt (3 * n)) ?_
      filter_upwards [(hmp 0).quasiMeasurePreserving.ae h3] with ω h4
      have h5 : |(ω 0).2| ≤ 1 := abs_le.2 ⟨h4.1.le, h4.2.le⟩
      rw [Real.norm_eq_abs, scaledMove]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h5
      · rw [abs_zero]; exact Real.sqrt_nonneg _)
    (fun k => by
      simp only [scaledMove_eq]
      rw [hint (fun p => scaledStep n p k) (hstepm k).aestronglyMeasurable]
      unfold scaledStep stepLaw
      rw [integral_prod_mul (fun i : Fin n => if i = k then (1 : ℝ) else 0)
        (fun δ : ℝ => Real.sqrt (3 * n) * δ), integral_displacement,
        intervalIntegral.integral_const_mul, integral_id]
      norm_num)
    (fun k l => by
      simp only [scaledMove_eq]
      rw [hint (fun p => scaledStep n p k * scaledStep n p l)
        ((hstepm k).mul (hstepm l)).aestronglyMeasurable]
      split_ifs with hkl
      · subst hkl
        have h1 : ∀ p : Fin n × ℝ, scaledStep n p k * scaledStep n p k =
            (if p.1 = k then 1 else 0) * (3 * n * p.2 ^ 2) := fun p => by
          unfold scaledStep
          split_ifs
          · rw [one_mul, one_mul, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]; ring
          · ring
        simp only [h1]
        unfold stepLaw
        rw [integral_prod_mul (fun i : Fin n => if i = k then (1 : ℝ) else 0)
          (fun δ : ℝ => 3 * n * δ ^ 2), integral_displacement, integral_coordinate]
        simp only [intervalIntegral.integral_const_mul, integral_pow]
        field_simp
        norm_num
      · have h1 : ∀ p : Fin n × ℝ, scaledStep n p k * scaledStep n p l = 0 := fun p => by
          unfold scaledStep
          by_cases h2 : p.1 = k
          · rw [ite_eq_right fun h3 => hkl (h2.symm.trans h3)]; ring
          · rw [ite_eq_right h2]; ring
        simp only [h1, integral_zero])
    (fun k t ω => (Real.sqrt c)⁻¹ * b k (c * t) ω) (fun k => (hb k).smul hc)
    (hind.comp (fun _ (f : ℝ≥0 → ℝ) t => (Real.sqrt c)⁻¹ * f (c * t)) fun _ =>
      measurable_pi_iff.2 fun t => (measurable_pi_apply _).const_mul _)
  refine ⟨Z, ?_, hlim⟩
  filter_upwards [hZ] with ω h1 t k
  rw [h1, ← mul_assoc, show (c : ℝ) = t₀ from rfl, mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne',
    one_mul]
  rfl

private theorem finset_sum_liminf_le {α : Type*} (T : Finset α) (u : α → ℕ → ℝ≥0∞) :
    ∑ w ∈ T, liminf (u w) atTop ≤ liminf (fun m => ∑ w ∈ T, u w m) atTop := by
  let _ : MeasurableSpace T := ⊤
  have h := lintegral_liminf_le (μ := (Measure.count : Measure T)) (f := fun m w => u w m)
    (u := atTop) fun m => measurable_of_finite _
  simp only [lintegral_count, tsum_fintype] at h
  have e : ∀ m, ∑ w : T, u w m = ∑ w ∈ T, u w m := fun m => Finset.sum_coe_sort T fun w => u w m
  simp only [e] at h
  rw [← Finset.sum_coe_sort T fun w => liminf (u w) atTop]
  exact h

private theorem open_le_liminf (n : ℕ) (hn : 0 < n) (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (C : CubicalComplex n X) (A : FaceAtlas C)
    (t₀ : ℝ) (ht : 0 < t₀) (c₀ : C.Cell n) (u₀ : Cube n)
    (hu : u₀ ∈ cubeInterior n)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Fin n → ℝ≥0 → Ω → ℝ)
    (hb : ∀ i, IsBrownianReal (b i) P)
    (hind : iIndepFun (fun i ω t => b i t ω) P)
    (ρ : Ω → C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hρ : ∀ᵐ ω ∂P, ∀ t i, (ρ ω t).1 i =
      foldCoordinate (u₀.1 i + b i ⟨t.1, t.2.1⟩ ω))
    (R : ProbabilityMeasure C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hR : HasLaw ρ (R : Measure _) P)
    (B : @Measure (RegularPath C A c₀ t₀ ht (C.chart n c₀ u₀))
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)))
    (hB_cyl : ∀ (w : CrossingWalk C A c₀) (U : Set X), MeasurableSet U →
      B (Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht (C.chart n c₀ u₀) w U) =
        crossingWeight w * (R : Measure _) (projectedCylinder C A c₀ t₀ ht w U))
    (ΩW : Type*) [MeasurableSpace ΩW]
    (PW : ℕ → Measure ΩW) (input : ℕ → ℕ → ΩW → Fin n × ℝ × ℝ)
    (W : ℕ → ProbabilityMeasure X)
    (hW : ∀ᶠ m : ℕ in atTop, 0 < m ∧ Real.sqrt (3 * t₀ / m) < 1 ∧
      IsProbabilityMeasure (PW m) ∧ iIndepFun (input m) (PW m) ∧
      (∀ j, HasLaw (input m j) (moveMeasure n t₀ m) (PW m)) ∧
      HasLaw (fun ω => C.chart n
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).1
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).2)
        (W m : Measure X) (PW m)) {U : Set X} (hU : IsOpen U) :
    B (regularEndpoint ⁻¹' U) ≤ liminf (fun m => (W m : Measure X) U) atTop := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Z, hZ, hlim⟩ := exists_tendstoInDistribution_scaledMove ht b hb hind
  refine (endpoint_le_tsum B U).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have hterm : ∀ w : CrossingWalk C A c₀,
      B (Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht (C.chart n c₀ u₀) w U) ≤
        liminf (fun m : ℕ => crossingWeight w *
          movesLaw n {ω | donskerPath (m * n) (scaledMove n) ω ∈ goodPaths t₀ u₀ U w}) atTop := by
    intro w
    have hweight : crossingWeight w ≠ ∞ := by
      unfold crossingWeight
      refine (ENNReal.prod_lt_top fun i _ => ENNReal.inv_lt_top.2 ?_).ne
      exact_mod_cast A.degree_pos _
    rw [hB_cyl w U hU.measurableSet, ENNReal.liminf_const_mul_of_ne_top hweight]
    refine mul_le_mul_right ((projectedCylinder_le ht hu b hb ρ hρ R hR Z hZ hU w).trans ?_) _
    have hlim' := hlim.tendsto.comp
      (tendsto_id.atTop_mul_const' hn : Tendsto (fun m : ℕ => m * n) atTop atTop)
    have hopen := (isOpen_goodPaths t₀ u₀ hU w).measurableSet
    have h1 : (P.map Z) (goodPaths t₀ u₀ U w) ≤ liminf (fun m : ℕ =>
        ((movesLaw n).map fun ω => donskerPath (m * n) (scaledMove n) ω)
          (goodPaths t₀ u₀ U w)) atTop :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim' (isOpen_goodPaths t₀ u₀ hU w)
    rw [Measure.map_apply_of_aemeasurable hlim.aemeasurable_limit hopen] at h1
    simp only [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable _) hopen] at h1
    exact h1
  refine (Finset.sum_le_sum fun w _ => hterm w).trans ((finset_sum_liminf_le T _).trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards [hW] with m hm
  obtain ⟨hm0, hm1, hprob, hindW, hlaw, hWlaw⟩ := hm
  refine (sum_goodPaths_le hn A ht c₀ u₀ hu hU T hm0 hm1).trans ?_
  -- The law of the endpoint is the image of the law of the moves.
  have hInp : (PW m).map (fun ω (j : Fin (m * n)) => input m j ω) =
      Measure.pi fun _ : Fin (m * n) => moveMeasure n t₀ m := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin (m * n) => (hlaw j).aemeasurable)).1
      (hindW.precomp Fin.val_injective)
    rw [h1]
    congr 1
    funext j
    exact (hlaw j).map_eq
  have hInpm : AEMeasurable (fun ω (j : Fin (m * n)) => input m j ω) (PW m) :=
    AEMeasurable.of_eval fun j => (hlaw j).aemeasurable
  have hF := measurable_comp_walkState A
    (fun c => (C.chart n c ⁻¹' U).indicator (1 : Cube n → ℝ≥0∞)) (fun c =>
      measurable_one.indicator (hU.preimage (C.embedding n c).continuous).measurableSet)
    (m * n) (stateOf c₀ u₀)
  rw [← hInp]
  refine (lintegral_map' hF.aemeasurable hInpm).trans_le ?_
  have hend : (fun ω => C.chart n (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).1
      (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).2) = fun ω =>
        C.chart n (walkState A (m * n) (stateOf c₀ u₀) fun j => input m j ω).1
          (walkState A (m * n) (stateOf c₀ u₀) fun j => input m j ω).2 := funext fun ω =>
    congrArg (fun y : WalkState C => C.chart n y.1 y.2) (runWalk_eq_walkState A _ _ _)
  rw [hend] at hWlaw
  rw [← hWlaw.map_eq, Measure.map_apply_of_aemeasurable hWlaw.aemeasurable hU.measurableSet]
  refine le_trans ?_ (lintegral_indicator_one_le _)
  exact le_of_eq (lintegral_congr fun ω => rfl)

-- The proof does not use `htop`, `hloc`, `hconn`, `hB` or `hB_eval`: they are hypotheses of the
-- source's setting.
set_option linter.unusedVariables false in
/-- Endpoint convergence of Algorithm 1 to Brownian motion on a locally finite cubical complex.
The dimension is positive so that uniform coordinate selection is defined. The finite face
atlas enumerates every incident cube, including the current cube. The Brownian specification
uses Definition 5's crossing sigma algebra and its cylinder formula: independent standard real
Brownian coordinates are folded at zero and one, then lifted with independent uniform face
choices. The path domain discards paths that meet codimension-two faces or end on a
codimension-one face. Endpoint measurability is required only for
that restricted sigma algebra. For the walk, only eventually admissible indices `m > 0` with
`sqrt (3 t₀ / m) < 1` are constrained; their increments have variance `t₀ / m`, and the endpoint
is taken after exactly `mn` moves. Linear interpolation has the same endpoint.

The conclusion concerns endpoint probability measures, together with the null-boundary Borel
set formulation, and imposes no curvature assumption.

Sources: T. M. W. Nye, "Convergence of random walks to Brownian motion on cubical complexes"
(2015), Definition 5, Algorithm 1, Theorem 10 and Section 5,
https://doi.org/10.48550/arXiv.1508.02906; published as "Random walks and Brownian motion on
cubical complexes", Stochastic Processes and their Applications 130 (2020), 2185–2199,
https://doi.org/10.1016/j.spa.2019.06.013. -/
theorem tendsto_randomWalk_brownian_endpoint
    (n : ℕ) (hn : 0 < n) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : CubicalComplex n X) (htop : Nonempty (C.Cell n))
    (hloc : LocallyFinite (fun c : Σ k, C.Cell k => Set.range (C.chart c.1 c.2)))
    (hconn : (incidenceGraph C).Connected) (A : FaceAtlas C)
    (t₀ : ℝ) (ht : 0 < t₀) (c₀ : C.Cell n) (u₀ : Cube n)
    (hu : u₀ ∈ cubeInterior n)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Fin n → ℝ≥0 → Ω → ℝ)
    (hb : ∀ i, IsBrownianReal (b i) P)
    (hind : iIndepFun (fun i ω t => b i t ω) P)
    (ρ : Ω → C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hρ : ∀ᵐ ω ∂P, ∀ t i, (ρ ω t).1 i =
      foldCoordinate (u₀.1 i + b i ⟨t.1, t.2.1⟩ ω))
    (R : ProbabilityMeasure C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hR : HasLaw ρ (R : Measure _) P)
    (B : @Measure (RegularPath C A c₀ t₀ ht (C.chart n c₀ u₀))
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)))
    (hB : @IsProbabilityMeasure _
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)) B)
    (hB_cyl : ∀ (w : CrossingWalk C A c₀) (U : Set X), MeasurableSet U →
      B (Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht (C.chart n c₀ u₀) w U) =
        crossingWeight w * (R : Measure _) (projectedCylinder C A c₀ t₀ ht w U))
    (hB_eval : @Measurable _ _
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)) _ regularEndpoint)
    (μ : ProbabilityMeasure X)
    (hμ : ∀ U : Set X, MeasurableSet U →
      (μ : Measure X) U = B (regularEndpoint ⁻¹' U))
    (ΩW : Type*) [MeasurableSpace ΩW]
    (PW : ℕ → Measure ΩW) (input : ℕ → ℕ → ΩW → Fin n × ℝ × ℝ)
    (W : ℕ → ProbabilityMeasure X)
    (hW : ∀ᶠ m : ℕ in atTop, 0 < m ∧ Real.sqrt (3 * t₀ / m) < 1 ∧
      IsProbabilityMeasure (PW m) ∧ iIndepFun (input m) (PW m) ∧
      (∀ j, HasLaw (input m j) (moveMeasure n t₀ m) (PW m)) ∧
      HasLaw (fun ω => C.chart n
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).1
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).2)
        (W m : Measure X) (PW m)) :
    Tendsto W atTop (𝓝 μ) ∧
      ∀ U : Set X, MeasurableSet U → (μ : Measure X) (frontier U) = 0 →
        Tendsto (fun m => (W m : Measure X) U) atTop (𝓝 ((μ : Measure X) U)) := by
  have hopen : ∀ U : Set X, IsOpen U →
      (μ : Measure X) U ≤ liminf (fun m => (W m : Measure X) U) atTop := fun U hU => by
    rw [hμ U hU.measurableSet]
    exact open_le_liminf n hn X C A t₀ ht c₀ u₀ hu Ω P b hb hind ρ hρ R hR B hB_cyl ΩW PW input
      W hW hU
  have hlim : Tendsto W atTop (𝓝 μ) := tendsto_of_forall_isOpen_le_liminf_nat' hopen
  exact ⟨hlim, fun U _ hU =>
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hU⟩

end WantedExt.Biology.CubicalRandomWalkWanted
