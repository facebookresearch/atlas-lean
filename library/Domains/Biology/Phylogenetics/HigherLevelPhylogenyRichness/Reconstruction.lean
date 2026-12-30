/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Rates
import Mathlib.Probability.Independence.InfinitePi

/-!
# The first event of a reconstructed genealogy

The two subtrees use disjoint blocks of heap coordinates. Integrate their joint law at the
random age selected by the root uniform. The probability of finishing at some finite depth
satisfies a scalar equation whose unique solution is one, so the same recursion applies to
the eventual tree.
-/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped unitInterval BigOperators ENNReal Topology

noncomputable section

variable {k : ℕ} {S : Skyline k} {x₀ h : ℝ}

open Skyline

/-- A tree test must give a measurable event on each fixed list of measurable age functions.
Its value on extinction is arbitrary. -/
def TreeTest (P : Option (List ℝ) → Prop) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] (l : List (α → ℝ)), (∀ f ∈ l, Measurable f) →
    MeasurableSet {a | P (some (l.map fun f => f a))}

/-- The two independent daughter trees, joined at the first birth. -/
def joined (S : Skyline k) (s : ℝ) (w : SkylineNoise × SkylineNoise) :=
  pruneBirth s (reconstructedTree S s w.1) (reconstructedTree S s w.2)

/-- Integrand in the first-event decomposition, with the survival factor removed. -/
def flux (S : Skyline k) (d : ℝ) (B : ℝ → ℝ) (s : ℝ) :=
  S.clock s * (rateAt S S.death s * d + rateAt S S.birth s * B s)

open scoped Classical in
-- Numeric test value.
abbrev score (a : Prop) : ℝ := if a then 1 else 0

private def shift (i : Fin 2) : ℕ → ℕ
  | 0 => i.val + 1
  | n + 1 => 2 * shift i (n / 2) + n % 2 + 1

private def below (i : Fin 2) (u : SkylineNoise) : SkylineNoise := fun j => u (shift i j.1, j.2)

private def splitNoise (u : SkylineNoise) :=
  ((u (0, 0), u (0, 1)), (below 0 u, below 1 u))

instance instProbSkyline : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance

private lemma shift_pos (i : Fin 2) (n : ℕ) : 0 < shift i n := by
  cases n <;> rw [shift] <;> omega

private lemma shift_inj {i j : Fin 2} {a b : ℕ} (he : shift i a = shift j b) : i = j ∧ a = b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      cases b with
      | zero => rw [shift, shift] at he; exact ⟨Fin.ext (by omega), rfl⟩
      | succ b => rw [shift, shift] at he; have := shift_pos j (b / 2); omega
    | succ a =>
      cases b with
      | zero => rw [shift, shift] at he; have := shift_pos i (a / 2); omega
      | succ b =>
        rw [shift, shift] at he
        obtain ⟨hij, hab⟩ := ih (a / 2) (by omega) (b := b / 2) (by omega)
        exact ⟨hij, by omega⟩

private abbrev Slot := ℕ × Fin 2

private def addr (i : Fin 2) (a : Slot) : Slot := (shift i a.1, a.2)

private lemma below_meas (i : Fin 2) : Measurable (below i) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (addr i j)

private lemma below_law (i : Fin 2) : noiseLaw.map (below i) = noiseLaw := by
  have hi : Function.Injective (addr i) := by
    intro a b h
    exact Prod.ext (shift_inj (congrArg Prod.fst h : shift i a.1 = shift i b.1)).2
      (congrArg Prod.snd h : (addr i a).2 = (addr i b).2)
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Slot => (volume : Measure unitInterval)) hi

private lemma independent_blocks (A B : Set Slot) (hd : Disjoint A B) :
    IndepFun (fun u : SkylineNoise => fun a : A => u a) (fun u => fun b : B => u b) noiseLaw := by
  have hi : iIndepFun (fun i : Slot => fun u : SkylineNoise => u i) noiseLaw :=
    iIndepFun_infinitePi (P := fun _ : Slot => (volume : Measure unitInterval))
      (X := fun _ x => x) (fun _ => measurable_id)
  exact hi.indepFun_set A B hd (fun i => measurable_pi_apply i)

private lemma split_meas : Measurable splitNoise :=
  ((measurable_pi_apply (0, 0)).prodMk (measurable_pi_apply (0, 1))).prodMk
    ((below_meas 0).prodMk (below_meas 1))

private lemma split_law : Measure.map splitNoise noiseLaw =
    ((volume : Measure unitInterval).prod (volume : Measure unitInterval)).prod
      (noiseLaw.prod noiseLaw) := by
  let A := {a : Slot | a.1 = 0}
  let B := {a : Slot | 0 < a.1}
  have hd : Disjoint A B := disjoint_left.mpr fun a ha hb => (ne_of_gt hb) ha
  let root : (A → unitInterval) → unitInterval × unitInterval :=
    fun u => (u ⟨(0, 0), rfl⟩, u ⟨(0, 1), rfl⟩)
  let child : Fin 2 → (B → unitInterval) → SkylineNoise :=
    fun i u a => u ⟨addr i a, shift_pos i a.1⟩
  have h := (independent_blocks A B hd).comp (φ := root)
    (ψ := fun u => (child 0 u, child 1 u)) (by unfold root; fun_prop)
    (by unfold child; fun_prop)
  have hmap := h.map_prod_eq_prod_map_map (by unfold root; fun_prop) (by unfold child; fun_prop)
  have he : noiseLaw.map (fun u => (u (0, 0), u (0, 1))) =
      (volume : Measure unitInterval).prod (volume : Measure unitInterval) :=
    Measure.infinitePi_map_eval_prod (P := fun _ : Slot => (volume : Measure unitInterval))
      (i := (0, 0)) (j := (0, 1)) (by decide)
  refine hmap.trans (congrArg₂ Measure.prod he ?_)
  let T := fun i => range (addr i)
  have hdis : Disjoint (T 0) (T 1) := by
    apply disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
    exact zero_ne_one (shift_inj (congrArg Prod.fst heq : shift 1 b.1 = shift 0 a.1)).1.symm
  let get := fun (i : Fin 2) (u : T i → unitInterval) (j : Slot) => u ⟨_, ⟨j, rfl⟩⟩
  have hi : IndepFun (below 0) (below 1) noiseLaw :=
    (independent_blocks _ _ hdis).comp (φ := get 0) (ψ := get 1)
      (by unfold get; fun_prop) (by unfold get; fun_prop)
  exact (hi.map_prod_eq_prod_map_map (below_meas 0).aemeasurable
    (below_meas 1).aemeasurable).trans (congrArg₂ Measure.prod (below_law 0) (below_law 1))

private lemma shift_tree (S : Skyline k) (i : Fin 2) (u : SkylineNoise) (d a : ℕ) (t : ℝ) :
    truncatedTree S (below i u) d a t = truncatedTree S u d (shift i a) t := by
  induction d generalizing a t with
  | zero => simp [truncatedTree]
  | succ d ih =>
    have h1 : shift i (2 * a + 1) = 2 * shift i a + 1 := by rw [shift]; simp
    have h2 : shift i (2 * a + 2) = 2 * shift i a + 2 := by
      rw [show 2 * a + 2 = (2 * a + 1) + 1 by rfl, shift,
        show (2 * a + 1) / 2 = a by omega, show (2 * a + 1) % 2 = 1 by omega]
    rw [truncatedTree, truncatedTree]
    simp only [ih, h1, h2, below]

private def age (S : Skyline k) (t : ℝ) (u : unitInterval) := (nextEventAge S t u).getD 0

private lemma age_spec (hS : ValidSkyline S x₀) (t : ℝ) (u : unitInterval) :
    (nextEventAge S t u = none ∧ age S t u = 0 ∧ eventHazard S 0 t + log u ≤ 0) ∨
    (nextEventAge S t u = some (age S t u) ∧ 0 < age S t u ∧ age S t u ≤ t ∧
      eventHazard S 0 (age S t u) = eventHazard S 0 t + log u) := by
  have hm := hazard_strict hS
  have h₀ : eventHazard S 0 0 = 0 := by simp [eventHazard]
  have hu := log_nonpos u.2.1 u.2.2
  by_cases ht : -log (u : ℝ) < eventHazard S 0 t
  · have ht' : 0 < t := hm.lt_iff_lt.mp (by linarith)
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht'.le (hazard_continuous S).continuousOn
      (show eventHazard S 0 t + log u ∈ Icc (eventHazard S 0 0) (eventHazard S 0 t) from
        ⟨by linarith, by linarith⟩)
    have hg : IsGreatest {r : ℝ | r ∈ Icc 0 t ∧ -log u ≤ eventHazard S r t} s := by
      refine ⟨⟨hs, by rw [hazard_sub]; linarith⟩, fun r hr => hm.le_iff_le.mp ?_⟩
      have hr' := hr.2
      rw [hazard_sub] at hr'
      linarith
    have hn : nextEventAge S t u = some s := by
      simp only [nextEventAge, ht, ↓reduceIte, hg.csSup_eq]
    right
    rw [show age S t u = s by simp [age, hn]]
    exact ⟨hn, hm.lt_iff_lt.mp (by linarith), hs.2, he⟩
  · have hn : nextEventAge S t u = none := by simp [nextEventAge, ht]
    exact .inl ⟨hn, by simp [age, hn], by linarith⟩

private lemma age_le (hS : ValidSkyline S x₀) (t : ℝ) (u : unitInterval) (v : ℝ) :
    age S t u ≤ v ↔ 0 ≤ v ∧ eventHazard S 0 t + log u ≤ eventHazard S 0 v := by
  have hm := hazard_strict hS
  rcases age_spec hS t u with ⟨_, e, hc⟩ | ⟨_, hp, _, hc⟩
  · rw [e]
    have h₀ : eventHazard S 0 0 = 0 := by simp [eventHazard]
    exact ⟨fun h => ⟨h, hc.trans (h₀.ge.trans (hm.monotone h))⟩, And.left⟩
  · rw [← hc, hm.le_iff_le]
    exact ⟨fun h => ⟨hp.le.trans h, h⟩, And.right⟩

private lemma age_meas (hS : ValidSkyline S x₀) :
    Measurable (fun w : ℝ × unitInterval => age S w.1 w.2) := by
  apply measurable_of_Iic
  intro v
  simp only [preimage, mem_Iic, age_le hS, ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le
    (((hazard_continuous S).measurable.comp measurable_fst).add
      (measurable_subtype_coe.comp measurable_snd).log) measurable_const)

private def event (S : Skyline k) (h : ℝ) := {u | 0 < age S h u}

private lemma age_at (hS : ValidSkyline S x₀) (t : ℝ) : Measurable (age S t) :=
  (age_meas hS).comp (measurable_const.prodMk measurable_id)

private lemma event_meas (hS : ValidSkyline S x₀) (t : ℝ) : MeasurableSet (event S t) :=
  measurableSet_lt measurable_const (age_at hS t)

private lemma clock_pos (S : Skyline k) (s : ℝ) : 0 < S.clock s := exp_pos _

private lemma age_cdf (hS : ValidSkyline S x₀) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ h) :
    volume {u | age S h u ≤ v} = ENNReal.ofReal (S.clock v / S.clock h) := by
  have hvc : S.clock v ≤ S.clock h := exp_le_exp.mpr ((hazard_strict hS).monotone hv')
  let p : unitInterval := ⟨S.clock v / S.clock h, (div_pos (clock_pos S v) (clock_pos S h)).le,
    (div_le_one (clock_pos S h)).mpr hvc⟩
  rw [show ENNReal.ofReal (S.clock v / S.clock h) = volume (Iic p) from
    (unitInterval.volume_Iic p).symm]
  apply measure_congr
  filter_upwards [show ∀ᵐ u : unitInterval, u ≠ 0 by simp [ae_iff]] with u hu
  have hu' : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun e => hu (Subtype.ext e.symm)
  change age S h u ≤ v ↔ (u : ℝ) ≤ S.clock v / S.clock h
  rw [age_le hS, and_iff_right hv, clock, clock, ← exp_sub, ← log_le_iff_le_exp hu']
  constructor <;> intro <;> linarith

private def speed (S : Skyline k) (s : ℝ) :=
  S.clock s * (rateAt S S.birth s + rateAt S S.death s)

private lemma speed_meas (S : Skyline k) : Measurable (speed S) :=
  (hazard_continuous S).rexp.measurable.mul ((rate_meas S S.birth).add (rate_meas S S.death))

private lemma speed_pos (hS : ValidSkyline S x₀) (s : ℝ) : 0 < speed S s := by
  obtain ⟨_, _, hb⟩ := rate_bounds hS
  exact mul_pos (clock_pos S s) (add_pos_of_pos_of_nonneg (hb s).1 (hb s).2.1)

private lemma age_law (hS : ValidSkyline S x₀) (hh : 0 ≤ h) :
    (volume.restrict (event S h)).map (age S h) =
      (volume.restrict (Ioc 0 h)).withDensity
        (fun s => ENNReal.ofReal (speed S s / S.clock h)) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (age_at hS h) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (age_at hS h)),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm (Iic x), Ioc_inter_Iic]
  by_cases hx : 0 ≤ x
  · let v := min h x
    have hv : 0 ≤ v := le_min hh hx
    have e : age S h ⁻¹' Iic x ∩ event S h = {u | age S h u ≤ v} \ {u | age S h u ≤ 0} := by
      ext u
      have hu : age S h u ≤ h := by
        rcases age_spec hS h u with ⟨_, he, _⟩ | ⟨_, _, he, _⟩
        · rwa [he]
        · exact he
      simp [v, event, le_min_iff, hu]
    rw [e, measure_sdiff (show {u | age S h u ≤ 0} ⊆ {u | age S h u ≤ v} from
      fun _ hu => le_trans hu hv)
      (measurableSet_le (age_at hS h) measurable_const).nullMeasurableSet
      (measure_ne_top _ _), age_cdf hS hv (min_le_left _ _), age_cdf hS le_rfl hh,
      ← ENNReal.ofReal_sub _ (div_pos (clock_pos S 0) (clock_pos S h)).le, ← sub_div,
      ← evolves_integral hv (clock_evolves S hv), ← intervalIntegral.integral_div,
      intervalIntegral.integral_of_le hv]
    exact ofReal_integral_eq_lintegral_ofReal
      (((clock_evolves S hv).integrable hv).div_const (S.clock h)).1
      (.of_forall fun s => (div_pos (speed_pos hS s) (clock_pos S h)).le)
  · have e : age S h ⁻¹' Iic x ∩ event S h = ∅ := by
      ext u
      simp [age_le hS, hx]
    rw [e, measure_empty, Ioc_eq_empty_of_le ((inf_le_right : h ⊓ x ≤ x).trans (not_le.mp hx).le)]
    simp

private abbrev Rest := unitInterval × SkylineNoise × SkylineNoise

private def restLaw : Measure Rest := volume.prod (noiseLaw.prod noiseLaw)

private local instance instProbRest : IsProbabilityMeasure restLaw := by
  unfold restLaw
  infer_instance

private def unpack (u : SkylineNoise) : unitInterval × Rest :=
  (u (0, 0), u (0, 1), below 0 u, below 1 u)

private lemma unpack_law : MeasurePreserving unpack noiseLaw (volume.prod restLaw) :=
  (measurePreserving_prodAssoc (volume : Measure unitInterval) (volume : Measure unitInterval)
    (noiseLaw.prod noiseLaw)).comp (show MeasurePreserving splitNoise noiseLaw _ from
      ⟨split_meas, split_law⟩)

private lemma real_sections {A : Set (unitInterval × Rest)} (hm : MeasurableSet A) :
    (volume.prod restLaw).real A = ∫ u, restLaw.real (Prod.mk u ⁻¹' A) := by
  rw [measureReal_def, Measure.prod_apply hm,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => measureReal_nonneg)
      (measurable_measure_prodMk_left (ν := restLaw) hm).ennreal_toReal.aestronglyMeasurable]
  simp [ofReal_measureReal]

private lemma real_const {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (p : Prop) : μ.real {_w | p} = score p := by
  by_cases hp : p <;> simp [hp, score]

private lemma measurable_if {α : Type} [MeasurableSpace α] {p q r : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x})
    (hr : MeasurableSet {x | r x}) : MeasurableSet {x | if p x then q x else r x} := by
  rw [measurableSet_setOfPred] at hq hr ⊢
  exact Measurable.ite hp hq hr

private lemma clock_integral (hS : ValidSkyline S x₀) (hh : 0 ≤ h) (leaf : Prop)
    (P : ℝ → Rest → Prop) (hp : MeasurableSet {z : ℝ × Rest | P z.1 z.2}) :
    let f := fun t => restLaw.real {w | P t w}
    let A := {u : SkylineNoise | if 0 < age S h (u (0, 0)) then
      P (age S h (u (0, 0))) (unpack u).2 else leaf}
    IntervalIntegrable (fun s => speed S s * f s) volume 0 h ∧
      S.clock h * noiseLaw.real A = score leaf + ∫ s in (0 : ℝ)..h, speed S s * f s := by
  classical
  intro f A
  have hf : Measurable f := (measurable_measure_prodMk_left (ν := restLaw) hp).ennreal_toReal
  have hb (s) : ‖f s‖ ≤ 1 := by
    rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ f s from measureReal_nonneg)]
    exact measureReal_le_one
  have hi : IntervalIntegrable (fun s => speed S s * f s) volume 0 h := by
    rw [intervalIntegrable_iff, uIoc_of_le hh]
    exact ((clock_evolves S hh).integrable hh).1.mul_bdd hf.aestronglyMeasurable
      (.of_forall hb)
  let E := event S h
  let R := {z : unitInterval × Rest | if 0 < age S h z.1 then P (age S h z.1) z.2 else leaf}
  have hm : MeasurableSet R := measurable_if
    (measurableSet_lt measurable_const ((age_at hS h).comp measurable_fst))
    (hp.preimage (((age_at hS h).comp measurable_fst).prodMk measurable_snd))
    (MeasurableSet.const leaf)
  have hF : (fun u => restLaw.real (Prod.mk u ⁻¹' R)) =
      E.piecewise (fun u => f (age S h u)) (fun _ => score leaf) := by
    ext u
    by_cases hu : 0 < age S h u
    · simp [R, preimage, hu, piecewise, E, event, f]
    · simp [R, preimage, hu, piecewise, E, event, real_const]
  have he : volume.real Eᶜ = 1 / S.clock h := by
    have ec : Eᶜ = {u | age S h u ≤ 0} := by ext; simp [E, event]
    rw [ec, measureReal_def, age_cdf hS le_rfl hh,
      ENNReal.toReal_ofReal (div_pos (clock_pos S 0) (clock_pos S h)).le]
    simp [clock, eventHazard]
  have hpull : noiseLaw.real A = (volume.prod restLaw).real R := by
    rw [measureReal_def, measureReal_def, ← unpack_law.map_eq,
      Measure.map_apply unpack_law.measurable hm]
    rfl
  have hint : IntegrableOn (fun u => f (age S h u)) E :=
    Integrable.of_bound (hf.comp (age_at hS h)).aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  refine ⟨hi, ?_⟩
  rw [hpull, real_sections hm, hF, integral_piecewise (event_meas hS h) hint
    (integrableOn_const (measure_ne_top _ _)), setIntegral_const, he, smul_eq_mul,
    ← integral_map (age_at hS h).aemeasurable hf.aestronglyMeasurable, age_law hS hh,
    integral_withDensity_eq_integral_toReal_smul
      ((speed_meas S).div_const (S.clock h)).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hh,
    mul_add, ← integral_const_mul]
  have hm' : S.clock h * (1 / S.clock h * score leaf) = score leaf := by
    have := clock_pos S h
    field_simp
  rw [hm', add_comm]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_pos (speed_pos hS s) (clock_pos S h)).le, smul_eq_mul]
  have := clock_pos S h
  field_simp

private def first (S : Skyline k) (h : ℝ) (leaf death : Prop)
    (B : ℝ → SkylineNoise × SkylineNoise → Prop) (u : SkylineNoise) : Prop :=
  match nextEventAge S h (u (0, 0)) with
  | none => leaf
  | some s => if (u (0, 1) : ℝ) < rateAt S S.birth s /
      (rateAt S S.birth s + rateAt S S.death s) then B s (below 0 u, below 1 u) else death

private def finished (S : Skyline k) : ℕ → ℝ → SkylineNoise → Prop
  | 0, _, _ => False
  | d + 1, t, u => first S t True True (fun s w => finished S d s w.1 ∧ finished S d s w.2) u

private def mark (S : Skyline k) (death : Prop) (B : ℝ → SkylineNoise × SkylineNoise → Prop)
    (s : ℝ) (w : Rest) : Prop :=
  if (w.1 : ℝ) < rateAt S S.birth s / (rateAt S S.birth s + rateAt S S.death s)
    then B s w.2 else death

private lemma mark_meas (S : Skyline k) (death : Prop) (B : ℝ → SkylineNoise × SkylineNoise → Prop)
    (hm : MeasurableSet {w : ℝ × SkylineNoise × SkylineNoise | B w.1 w.2}) :
    MeasurableSet {p : ℝ × Rest | mark S death B p.1 p.2} := by
  have hb : Measurable (fun w : ℝ × Rest => rateAt S S.birth w.1) :=
    (rate_meas S S.birth).comp measurable_fst
  have hd : Measurable (fun w : ℝ × Rest => rateAt S S.death w.1) :=
    (rate_meas S S.death).comp measurable_fst
  exact measurable_if (measurableSet_lt (measurable_subtype_coe.comp measurable_snd.fst)
    (hb.div (hb.add hd))) (hm.preimage (measurable_fst.prodMk measurable_snd.snd))
    (MeasurableSet.const death)

private lemma mark_mass (hS : ValidSkyline S x₀) (death : Prop)
    (B : ℝ → SkylineNoise × SkylineNoise → Prop) (s : ℝ) :
    speed S s * restLaw.real {w | mark S death B s w} =
      flux S (score death) (fun r => (noiseLaw.prod noiseLaw).real {w | B r w}) s := by
  obtain ⟨_, _, hb⟩ := rate_bounds hS
  obtain ⟨hp, hd, _⟩ := hb s
  have ht := add_pos_of_pos_of_nonneg hp hd
  let r : unitInterval := ⟨_, (div_pos hp ht).le, (div_le_one ht).mpr (le_add_of_nonneg_right hd)⟩
  have e : {w | mark S death B s w} =
      Iio r ×ˢ {w | B s w} ∪ (Iio r)ᶜ ×ˢ {_w | death} := by
    ext w
    simp only [mark, mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_Iio]
    change (if w.1 < r then B s w.2 else death) ↔ _
    split <;> simp_all only [not_true_eq_false, not_false_eq_true, true_and, false_and,
      false_or, or_false]
  have he : (volume : Measure unitInterval).real (Iio r) = (r : ℝ) := by
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal r.2.1]
  have hdis : Disjoint (Iio r ×ˢ {w | B s w}) ((Iio r)ᶜ ×ˢ {_w | death}) :=
    disjoint_left.mpr fun _ hu hv => hv.1 hu.1
  rw [e, restLaw, measureReal_union hdis
    (measurableSet_Iio.compl.prod (MeasurableSet.const _)), measureReal_prod_prod,
    measureReal_prod_prod, real_const, measureReal_compl measurableSet_Iio, he, probReal_univ]
  simp only [speed, flux, r]
  field_simp
  ring

private lemma first_eq (hS : ValidSkyline S x₀) (h : ℝ) (leaf death : Prop)
    (B : ℝ → SkylineNoise × SkylineNoise → Prop) (u : SkylineNoise) :
    first S h leaf death B u = if 0 < age S h (u (0, 0)) then
      mark S death B (age S h (u (0, 0))) (unpack u).2 else leaf := by
  rcases age_spec hS h (u (0, 0)) with ⟨hn, ha, _⟩ | ⟨hn, ha, _⟩ <;>
    simp [first, hn, ha, mark, unpack]
  rfl

private lemma first_meas (hS : ValidSkyline S x₀) (leaf death : Prop)
    (B : ℝ → SkylineNoise × SkylineNoise → Prop)
    (hm : MeasurableSet {w : ℝ × SkylineNoise × SkylineNoise | B w.1 w.2}) :
    MeasurableSet {w : ℝ × SkylineNoise | first S w.1 leaf death B w.2} := by
  have hu : Measurable (fun w : ℝ × SkylineNoise => unpack w.2) :=
    unpack_law.measurable.comp measurable_snd
  have ha := (age_meas hS).comp (measurable_fst.prodMk hu.fst)
  simp only [first_eq hS]
  exact measurable_if (measurableSet_lt measurable_const ha)
    ((mark_meas S death B hm).preimage (ha.prodMk hu.snd)) (MeasurableSet.const leaf)

private lemma first_split (hS : ValidSkyline S x₀) (hh : 0 ≤ h)
    (leaf death : Prop) (B : ℝ → SkylineNoise × SkylineNoise → Prop)
    (hm : MeasurableSet {w : ℝ × SkylineNoise × SkylineNoise | B w.1 w.2}) :
    let F := {u | first S h leaf death B u}
    let g := flux S (score death) (fun r => (noiseLaw.prod noiseLaw).real {w | B r w})
    IntervalIntegrable g volume 0 h ∧ S.clock h * noiseLaw.real F =
      score leaf + ∫ s in (0 : ℝ)..h, g s := by
  simpa only [first_eq hS, mark_mass hS] using
    clock_integral hS hh leaf (mark S death B) (mark_meas S death B hm)

private lemma finished_mono {d n : ℕ} {u : SkylineNoise} (hd : finished S d h u) (hn : d ≤ n) :
    finished S n h u := by
  induction d generalizing n u h with
  | zero => exact False.elim hd
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [finished, first] at hd ⊢
      cases he : nextEventAge S h (u (0, 0)) with
      | none => trivial
      | some s =>
        rw [he] at hd
        dsimp only at hd ⊢
        split at hd <;> rename_i hp
        · rw [ite_eq_left hp]
          exact ⟨ih hd.1 (by omega), ih hd.2 (by omega)⟩
        · simp [hp]

private def doneAt (S : Skyline k) (t : ℝ) (u : SkylineNoise) := ∃ d, finished S d t u

private lemma done_eq (S : Skyline k) (t : ℝ) (u : SkylineNoise) : doneAt S t u =
    first S t True True (fun s w => doneAt S s w.1 ∧ doneAt S s w.2) u := by
  apply propext
  constructor
  · rintro ⟨d | d, hd⟩
    · exact False.elim hd
    rw [finished, first] at hd
    rw [first]
    split at hd <;> simp_all only
    split at hd <;> rename_i hp
    · rw [ite_eq_left hp]
      exact ⟨⟨d, hd.1⟩, ⟨d, hd.2⟩⟩
    · simp [hp]
  · intro hf
    rw [first] at hf
    cases he : nextEventAge S t (u (0, 0)) with
    | none => exact ⟨1, by simp [finished, first, he]⟩
    | some s =>
      rw [he] at hf
      dsimp only at hf
      split at hf <;> rename_i hp
      · obtain ⟨⟨d, hd⟩, ⟨n, hn⟩⟩ := hf
        refine ⟨max d n + 1, ?_⟩
        rw [finished, first, he]
        dsimp only
        rw [ite_eq_left hp]
        exact ⟨finished_mono hd (le_max_left _ _), finished_mono hn (le_max_right _ _)⟩
      · exact ⟨1, by simp [finished, first, he, hp]⟩

private lemma both_meas {P : ℝ → SkylineNoise → Prop}
    (hm : MeasurableSet {w : ℝ × SkylineNoise | P w.1 w.2}) :
    MeasurableSet {w : ℝ × SkylineNoise × SkylineNoise | P w.1 w.2.1 ∧ P w.1 w.2.2} :=
  (hm.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    (hm.preimage (measurable_fst.prodMk measurable_snd.snd))

private lemma done_meas (hS : ValidSkyline S x₀) :
    MeasurableSet {w : ℝ × SkylineNoise | doneAt S w.1 w.2} := by
  unfold doneAt
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro d
  induction d with
  | zero => exact MeasurableSet.empty
  | succ d ih =>
    simp only [finished]
    exact first_meas hS True True _ (both_meas (P := finished S d) ih)

-- Resolve both descendants before identifying the root. This yields an exact recursion
-- for completion, so it suffices to solve just one more scalar integral equation.
private lemma done_ae (hS : ValidSkyline S x₀) (hh : 0 ≤ h) : ∀ᵐ u ∂noiseLaw, doneAt S h u := by
  let p := fun t => noiseLaw.real {u | doneAt S t u}
  let F := flux S 1 (fun s => p s ^ 2)
  have he (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable F volume 0 t ∧
      S.clock t * p t = 1 + ∫ s in (0 : ℝ)..t, F s := by
    have heq (s : ℝ) : (noiseLaw.prod noiseLaw).real
        {w | doneAt S s w.1 ∧ doneAt S s w.2} = p s ^ 2 := by
      rw [sq]
      exact measureReal_prod_prod {u | doneAt S s u} {u | doneAt S s u}
    have hm := both_meas (P := doneAt S) (done_meas hS)
    have hf := first_split hS ht True True (fun s w => doneAt S s w.1 ∧ doneAt S s w.2) hm
    simpa only [← done_eq, heq, show score True = 1 by simp [score]] using hf
  have hp : p h = 1 := by
    obtain ⟨M, hM, hb⟩ := rate_bounds hS
    apply mul_left_cancel₀ (clock_pos S h).ne'
    rw [mul_one]
    refine evolves_unique (X := fun t => S.clock t * p t) hh (mul_nonneg hM zero_le_two)
      (clock_evolves S hh) (he h hh).1 ?_ ?_
    · intro t ht
      rw [show S.clock 0 = 1 by simp [clock, eventHazard]]
      exact (he t ht.1).2
    · intro s _
      obtain ⟨hb₀, hd, hb'⟩ := hb s
      have hp : 0 ≤ p s := measureReal_nonneg
      have hp' : p s ≤ 1 := measureReal_le_one
      have hr : F s - S.clock s * (rateAt S S.birth s + rateAt S S.death s) =
          rateAt S S.birth s * (p s + 1) * (S.clock s * p s - S.clock s) := by
        unfold F flux
        ring
      rw [hr, abs_mul, abs_of_nonneg (mul_nonneg hb₀.le (by linarith : 0 ≤ p s + 1))]
      gcongr <;> linarith
  have hm : MeasurableSet {u | doneAt S h u} :=
    (done_meas hS).preimage (measurable_const.prodMk measurable_id)
  apply (mem_ae_iff_prob_eq_one hm).mpr
  rw [← ofReal_measureReal]
  exact (congrArg ENNReal.ofReal hp).trans ENNReal.ofReal_one

private lemma trunc_succ (S : Skyline k) (d : ℕ) (t : ℝ) (u : SkylineNoise) :
    truncatedTree S u (d + 1) 0 t = match nextEventAge S t (u (0, 0)) with
    | none => some []
    | some s => if (u (0, 1) : ℝ) < rateAt S S.birth s /
        (rateAt S S.birth s + rateAt S S.death s) then
        pruneBirth s (truncatedTree S (below 0 u) d 0 s) (truncatedTree S (below 1 u) d 0 s)
      else none := by
  simp only [truncatedTree, shift_tree, shift]
  rfl

private lemma fixed {d : ℕ} {u : SkylineNoise} (hd : finished S d h u) (n : ℕ) (hn : d ≤ n) :
    truncatedTree S u n 0 h = truncatedTree S u d 0 h := by
  induction d generalizing n u h with
  | zero => exact False.elim hd
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [finished, first] at hd
      rw [trunc_succ, trunc_succ]
      cases he : nextEventAge S h (u (0, 0)) with
      | none => rfl
      | some s =>
        rw [he] at hd
        dsimp only at hd ⊢
        split at hd <;> rename_i hp
        · rw [ite_eq_left hp, ite_eq_left hp, ih hd.1 n (by omega), ih hd.2 n (by omega)]
        · simp [hp]

private lemma reconstruct_of_fixed {u : SkylineNoise} {l : Option (List ℝ)} {d : ℕ}
    (hd : ∀ n ≥ d, truncatedTree S u n 0 h = l) : reconstructedTree S h u = l := by
  have he : ∃ tree, ∃ d₀ : ℕ, ∀ n ≥ d₀, truncatedTree S u n 0 h = tree := ⟨l, d, hd⟩
  rw [reconstructedTree, dite_eq_left he]
  obtain ⟨n, hn⟩ := he.choose_spec
  exact (hn (max d n) (le_max_right _ _)).symm.trans (hd _ (le_max_left _ _))

-- A template fixes the shape and supplies a measurable age function at each position.
-- Testing against every template avoids choosing a measurable space instance on lists.
private abbrev Tree := Option (List ℝ)

variable {α : Type} [MeasurableSpace α]

private def Template (T : α → Tree) : Prop :=
  T = (fun _ => none) ∨ ∃ l : List (α → ℝ), (∀ f ∈ l, Measurable f) ∧
    T = fun a => some (l.map fun f => f a)

private def TreeMeas (T : α → Tree) : Prop :=
  ∀ P : α → Tree → Prop, (∀ U, Template U → MeasurableSet {a | P a (U a)}) →
    MeasurableSet {a | P a (T a)}

private lemma Template.prune {T U : α → Tree} {s : α → ℝ} (ht : Template T) (hu : Template U)
    (hs : Measurable s) : Template (fun a => pruneBirth (s a) (T a) (U a)) := by
  rcases ht with rfl | ⟨l, hl, rfl⟩
  · exact hu
  rcases hu with rfl | ⟨r, hr, rfl⟩
  · exact .inr ⟨l, hl, rfl⟩
  · refine .inr ⟨l ++ [s] ++ r, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hf
      rcases hf with hf | rfl | hf
      · exact hl f hf
      · exact hs
      · exact hr f hf
    · ext a
      simp [pruneBirth]

private lemma Template.eq {T U : α → Tree} (ht : Template T) (hu : Template U) :
    MeasurableSet {a | T a = U a} := by
  rcases ht with rfl | ⟨l, hl, rfl⟩ <;> rcases hu with rfl | ⟨r, hr, rfl⟩
  · exact MeasurableSet.const _
  · simp
  · simp
  simp only [Option.some.injEq]
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons f l ih =>
    cases r with
    | nil => simp
    | cons g r =>
      simp only [List.map_cons, List.cons.injEq, ofPred_and]
      exact (measurableSet_eq_fun (hl f (by simp)) (hr g (by simp))).inter
        (ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) r
          (fun _ h => hr _ (List.mem_cons_of_mem _ h)))

private lemma TreeMeas.prune {T U : α → Tree} {s : α → ℝ} (ht : TreeMeas T) (hu : TreeMeas U)
    (hs : Measurable s) : TreeMeas (fun a => pruneBirth (s a) (T a) (U a)) := by
  intro P hp
  exact ht (fun a t => P a (pruneBirth (s a) t (U a))) fun V hv =>
    hu (fun a u => P a (pruneBirth (s a) (V a) u)) fun W hw => hp _ (hv.prune hw hs)

private lemma TreeMeas.eq {T U : α → Tree} (ht : TreeMeas T) (hu : TreeMeas U) :
    MeasurableSet {a | T a = U a} :=
  ht (fun a t => t = U a) fun V hv => hu (fun a u => V a = u) fun _ hw => hv.eq hw

private lemma TreeMeas.test {T : α → Tree} (ht : TreeMeas T) {P : Tree → Prop}
    (hp : TreeTest P) : MeasurableSet {a | P (T a)} := by
  refine ht (fun _ t => P t) ?_
  rintro U (rfl | ⟨l, hl, rfl⟩)
  · exact MeasurableSet.const (P none)
  · exact hp l hl

private lemma trunc_meas (hS : ValidSkyline S x₀) (d : ℕ) {t : α → ℝ} {u : α → SkylineNoise}
    (ht : Measurable t) (hu : Measurable u) :
    TreeMeas (fun a => truncatedTree S (u a) d 0 (t a)) := by
  induction d generalizing t u with
  | zero => exact fun _ h => h _ (.inl rfl)
  | succ d ih =>
    let s := fun a => age S (t a) (u a (0, 0))
    have hu' (j : Slot) : Measurable (fun a => u a j) := (measurable_pi_apply j).comp hu
    have hs : Measurable s := (age_meas hS).comp (ht.prodMk (hu' (0, 0)))
    let p := fun a => (u a (0, 1) : ℝ) < rateAt S S.birth (s a) /
      (rateAt S S.birth (s a) + rateAt S S.death (s a))
    have hb := (rate_meas S S.birth).comp hs
    have hd := (rate_meas S S.death).comp hs
    have hm : MeasurableSet {a | p a} := measurableSet_lt
      (measurable_subtype_coe.comp (hu' (0, 1))) (hb.div (hb.add hd))
    let T := fun i a => truncatedTree S (below i (u a)) d 0 (s a)
    have hT (i) : TreeMeas (T i) := ih hs ((below_meas i).comp hu)
    intro P hp
    classical
    have he (a) : P a (truncatedTree S (u a) (d + 1) 0 (t a)) =
        if 0 < s a then (if p a then P a (pruneBirth (s a) (T 0 a) (T 1 a)) else P a none)
        else P a (some []) := by
      rw [trunc_succ]
      rcases age_spec hS (t a) (u a (0, 0)) with ⟨hn, ha, _⟩ | ⟨hn, ha, _⟩
      · simp [hn, s, ha]
      · rw [hn, ite_eq_left (show 0 < s a from ha)]
        dsimp only
        by_cases hh : p a
        · rw [ite_eq_left hh, ite_eq_left hh]
        · rw [ite_eq_right hh, ite_eq_right hh]
    simp only [he]
    exact measurable_if (measurableSet_lt measurable_const hs)
      (measurable_if hm (((hT 0).prune (hT 1) hs) P hp) (hp _ (.inl rfl)))
      (hp _ (.inr ⟨[], by simp, rfl⟩))

private lemma tree_meas (hS : ValidSkyline S x₀) {t : α → ℝ} {u : α → SkylineNoise}
    (ht : Measurable t) (hu : Measurable u) :
    TreeMeas (fun a => reconstructedTree S (t a) (u a)) := by
  let T := fun d a => truncatedTree S (u a) d 0 (t a)
  let E := fun d => {a | ∀ n ≥ d, T n a = T d a}
  have hT (d) : TreeMeas (T d) := trunc_meas hS d ht hu
  have hm (d) : MeasurableSet (E d) := by
    simp only [E, ofPred_forall]
    exact .iInter fun n => .iInter fun _ => (hT n).eq (hT d)
  intro P hp
  have e : {a | P a (reconstructedTree S (t a) (u a))} =
      (⋃ d, E d ∩ {a | P a (T d a)}) ∪ ((⋃ d, E d)ᶜ ∩ {a | P a none}) := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    have he (d) (hd : a ∈ E d) : reconstructedTree S (t a) (u a) = T d a :=
      reconstruct_of_fixed (d := d) hd
    constructor
    · intro ha
      by_cases h : ∃ d, a ∈ E d
      · obtain ⟨d, hd⟩ := h
        rw [he d hd] at ha
        exact .inl ⟨d, hd, ha⟩
      · refine .inr ⟨h, ?_⟩
        unfold reconstructedTree at ha
        split at ha
        · rename_i ha'
          obtain ⟨l, d, hd⟩ := ha'
          exact False.elim (h ⟨d, fun n hn => (hd n hn).trans (hd d le_rfl).symm⟩)
        · exact ha
    · rintro (⟨d, hd, ha⟩ | ⟨h, ha⟩)
      · rwa [he d hd]
      · unfold reconstructedTree
        split
        · rename_i ha'
          obtain ⟨l, d, hd⟩ := ha'
          exact False.elim (h ⟨d, fun n hn => (hd n hn).trans (hd d le_rfl).symm⟩)
        · exact ha
  rw [e]
  exact (MeasurableSet.iUnion fun d => (hm d).inter (hT d P hp)).union
    ((MeasurableSet.iUnion hm).compl.inter (hp _ (.inl rfl)))

lemma test_meas (hS : ValidSkyline S x₀) {P : Option (List ℝ) → Prop} (hp : TreeTest P) :
    MeasurableSet {w : ℝ × SkylineNoise | P (reconstructedTree S w.1 w.2)} :=
  (tree_meas hS measurable_fst measurable_snd).test (P := P) hp

lemma first_event (hS : ValidSkyline S x₀) (hh : 0 ≤ h)
    {P : Option (List ℝ) → Prop} (hp : TreeTest P) :
    let B := fun r => (noiseLaw.prod noiseLaw).real {w | P (joined S r w)}
    IntervalIntegrable (flux S (score (P none)) B) volume 0 h ∧
    S.clock h * noiseLaw.real {u | P (reconstructedTree S h u)} =
      score (P (some [])) + ∫ s in (0 : ℝ)..h, flux S (score (P none)) B s := by
  let Q := fun s w => P (joined S s w)
  have hm : MeasurableSet {w : ℝ × SkylineNoise × SkylineNoise | Q w.1 w.2} := by
    have hl : TreeMeas (fun w : ℝ × SkylineNoise × SkylineNoise =>
        reconstructedTree S w.1 w.2.1) := tree_meas hS measurable_fst measurable_snd.fst
    have hr : TreeMeas (fun w : ℝ × SkylineNoise × SkylineNoise =>
        reconstructedTree S w.1 w.2.2) := tree_meas hS measurable_fst measurable_snd.snd
    exact (hl.prune hr measurable_fst).test (P := P) hp
  have he : {u | P (reconstructedTree S h u)} =ᵐ[noiseLaw]
      {u | first S h (P (some [])) (P none) Q u} := by
    filter_upwards [done_ae hS hh] with u hu
    obtain ⟨d | d, hd⟩ := hu
    · exact False.elim hd
    simp only [reconstruct_of_fixed (fixed hd), trunc_succ, first]
    rw [finished, first] at hd
    cases he : nextEventAge S h (u (0, 0)) with
    | none => rfl
    | some s =>
      rw [he] at hd
      dsimp only at hd ⊢
      split at hd <;> rename_i hb
      · rw [ite_eq_left hb, ite_eq_left hb]
        unfold Q joined
        rw [reconstruct_of_fixed (fixed hd.1), reconstruct_of_fixed (fixed hd.2)]
      · rw [ite_eq_right hb, ite_eq_right hb]
  rw [measureReal_congr he]
  exact first_split hS hh _ _ Q hm

end

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted
