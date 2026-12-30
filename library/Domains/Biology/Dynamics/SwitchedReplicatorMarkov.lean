/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SwitchedReplicatorFlowLaw
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Markov property of the switched frequency and regime

For each state at the restart time, factor the joint law of the past and the future
of the chain. First split a finite history at its earliest observation, then use
uniqueness of projective limits. For positive switching rates, mutation rates and
starting frequency in `[0,1]`, the frequency almost surely agrees with a measurable
function of the regime observations and its starting point. This allows the history
event to involve both components, not just the current regime.
-/

open Set ProbabilityTheory MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.Dynamics.SwitchedReplicatorMutator

noncomputable section

private abbrev Trace := ℝ≥0 → Fin 2
private abbrev Input := ℕ → (Fin 2 → Fin 2) × ℝ

private def cut (s : ℝ≥0) (f : Trace) : Trace := fun u => f (min u s)

private def future (s : ℝ≥0) (f : Trace) : Trace := fun u => f (s + u)

-- Use absolute observation times and subtract the elapsed time `c`. Multiple observations
-- past `s` give repeated tests at `s`, possibly with incompatible required states.
private def atom (U : Finset ℝ≥0) (v : Trace) (s c : ℝ≥0) (j : Fin 2) (B : Set Trace) :=
  {f : Trace | (∀ u ∈ U, f (min u s - c) = v u) ∧ f (s - c) = j ∧ future (s - c) f ∈ B}

private theorem measurable_atom (U : Finset ℝ≥0) (v : Trace) (s c : ℝ≥0) (j : Fin 2)
    {B : Set Trace} (hB : MeasurableSet B) : MeasurableSet (atom U v s c j B) := by
  have ht : Measurable (future (s - c)) := Measurable.of_eval fun _ => measurable_pi_apply _
  change MeasurableSet ({f : Trace | ∀ u ∈ U, f (min u s - c) = v u} ∩
    ({f : Trace | f (s - c) = j} ∩ future (s - c) ⁻¹' B))
  refine MeasurableSet.inter ?_
    ((measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (hB.preimage ht))
  simp only [ofPred_forall]
  exact MeasurableSet.biInter U.countable_toSet fun u _ =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

variable {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsRateMatrix Q)

private def mass (i : Fin 2) (B : Set Trace) :=
  (ctmcInputMeasure hQ).real {ω | ctmcPath Q i ω ∈ B}

private theorem split_atom (i j : Fin 2) (s c : ℝ≥0) (v : Trace) (U : Finset ℝ≥0)
    (hc : ∀ u ∈ U, c ≤ min u s) {B : Set Trace} (hB : MeasurableSet B) :
    mass hQ i (atom U v s c j B) = mass hQ i (atom U v s c j univ) * mass hQ j B := by
  induction U using Finset.induction_on_min generalizing i c with
  | empty =>
    have aux (C : Set Trace) (hC : MeasurableSet C) :
        mass hQ i (atom ∅ v s c j C) = ctmcTransition Q (s - c : ℝ≥0) i j * mass hQ j C := by
      simp only [mass, atom, mem_ofPred_eq, Finset.notMem_empty, false_implies, implies_true,
        true_and]
      exact hQ.ctmcInputMeasure_real_ctmcPath_add i j (s - c) hC
    rw [aux B hB, aux univ MeasurableSet.univ, show mass hQ j univ = 1 by simp [mass, Measure.real],
      mul_one]
  | insert a U ha ih =>
    let d := min a s
    have hd : c ≤ d := hc _ (Finset.mem_insert_self ..)
    have hds : d ≤ s := min_le_right ..
    have hdu (u) (hu : u ∈ U) : d ≤ min u s := min_le_min_right _ (ha u hu).le
    have sub (u : ℝ≥0) (hu : d ≤ u) : d - c + (u - d) = u - c := by
      rw [add_comm, ← add_tsub_assoc_of_le hd, tsub_add_cancel_of_le hu]
    have aux (C : Set Trace) (hC : MeasurableSet C) :
        mass hQ i (atom (insert a U) v s c j C) =
          ctmcTransition Q (d - c : ℝ≥0) i (v a) * mass hQ (v a) (atom U v s d j C) := by
      have he : atom (insert a U) v s c j C =
          {f | f (d - c) = v a ∧ future (d - c) f ∈ atom U v s d j C} := by
        ext f
        simp only [atom, mem_ofPred_eq, Finset.forall_mem_insert, future,
          sub _ hds, and_assoc]
        have hh : future (s - d) (future (d - c) f) = future (s - c) f := by
          funext u
          simp only [future, ← add_assoc, sub _ hds]
        rw [hh]
        refine and_congr_right fun _ => and_congr_left fun _ => ?_
        exact forall_congr' fun u => forall_congr' fun hu => by rw [sub _ (hdu u hu)]
      rw [he]
      exact hQ.ctmcInputMeasure_real_ctmcPath_add i (v a) (d - c) (measurable_atom U v s d j hC)
    rw [aux _ hB, aux _ MeasurableSet.univ, ih _ d hdu, mul_assoc]

-- Restrict to the terminal state rather than conditioning on it, so the identity
-- also holds for a state of probability zero.
private theorem joint_law (i j : Fin 2) (s : ℝ≥0) :
    let X := ctmcPath Q i
    let P := (ctmcInputMeasure hQ).restrict {ω | X ω s = j}
    P.map (fun ω => (cut s (X ω), future s (X ω))) =
      (P.map (fun ω => cut s (X ω))).prod ((ctmcInputMeasure hQ).map (ctmcPath Q j)) := by
  intro X P
  have hm : Measurable X := Measurable.of_eval fun _ => measurable_ctmcPath _ _
  have hcut : Measurable (cut s) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hf : Measurable (future s) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hj : Measurable (ctmcPath Q j) := Measurable.of_eval fun _ => measurable_ctmcPath _ _
  have h₁ := hcut.comp hm
  have h₂ := hf.comp hm
  have h₃ := measurableSet_eq_fun (measurable_ctmcPath (Q := Q) i s) (measurable_const (a := j))
  apply Measure.ext_prod
  intro A B ha hb
  let p := (ctmcInputMeasure hQ) (ctmcPath Q j ⁻¹' B)
  have hp : p ≠ ∞ := measure_ne_top _ _
  have key : (P.restrict (future s ∘ X ⁻¹' B)).map (cut s ∘ X) = p • P.map (cut s ∘ X) := by
    let μ := (P.restrict (future s ∘ X ⁻¹' B)).map (cut s ∘ X)
    let ν := p • P.map (cut s ∘ X)
    have hu : IsProjectiveLimit (α := fun _ : ℝ≥0 => Fin 2) μ
        (fun U => μ.map U.restrict) := fun _ => rfl
    refine hu.unique ?_
    intro U
    apply Measure.ext_of_singleton
    intro z
    let v : Trace := fun u => if h : u ∈ U then z ⟨u, h⟩ else 0
    let E := {ω | U.restrict (cut s (X ω)) = z}
    have hE : MeasurableSet E := (measurableSet_singleton z).preimage
      ((Finset.measurable_restrict U).comp h₁)
    have hE' (ω : Input) : ω ∈ E ↔ ∀ u ∈ U, X ω (min u s) = v u := by
      change U.restrict (cut s (X ω)) = z ↔ _
      rw [funext_iff]
      simp +contextual [cut, v]
    have he (C : Set Trace) : (E ∩ (future s ∘ X ⁻¹' C)) ∩ {ω | X ω s = j} =
        {ω | X ω ∈ atom U v s 0 j C} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply, hE', mem_ofPred_eq,
        atom, tsub_zero]
      tauto
    have he' : E ∩ {ω | X ω s = j} = {ω | X ω ∈ atom U v s 0 j univ} := by
      simpa using he univ
    rw [Measure.map_apply (Finset.measurable_restrict U) (measurableSet_singleton z),
      Measure.map_apply (Finset.measurable_restrict U) (measurableSet_singleton z)]
    dsimp only [ν, μ]
    have hz := (measurableSet_singleton z).preimage (Finset.measurable_restrict
      (X := fun _ : ℝ≥0 => Fin 2) U)
    rw [smul_apply, smul_eq_mul, Measure.map_apply h₁ hz, Measure.map_apply h₁ hz]
    change p * P E = (P.restrict (future s ∘ X ⁻¹' B)) E
    rw [Measure.restrict_apply (μ := P) (s := future s ∘ X ⁻¹' B) hE]
    unfold P
    rw [Measure.restrict_apply' h₃, Measure.restrict_apply' h₃, he', he, mul_comm]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) hp)
      (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul]
    exact (split_atom hQ i j s 0 v U (fun _ _ => bot_le) hb).symm
  have hk := congrArg (fun m : Measure Trace => m A) key
  rw [Measure.map_apply h₁ ha, Measure.restrict_apply (h₁ ha), smul_apply, smul_eq_mul,
    Measure.map_apply h₁ ha, mul_comm] at hk
  change (P.map (fun ω => ((cut s ∘ X) ω, (future s ∘ X) ω))) (A ×ˢ B) =
    ((P.map (cut s ∘ X)).prod ((ctmcInputMeasure hQ).map (ctmcPath Q j))) (A ×ˢ B)
  rw [Measure.map_apply (h₁.prodMk h₂) (ha.prod hb), Measure.prod_prod,
    Measure.map_apply h₁ ha, Measure.map_apply hj hb]
  exact hk

private theorem restart_event (i : Fin 2) (s : ℝ≥0) (E : Set (Trace × Trace))
    (he : MeasurableSet E) :
    let P := ctmcInputMeasure hQ
    let X := ctmcPath Q i
    P {ω | (cut s (X ω), future s (X ω)) ∈ E} =
      ∫⁻ ω, P {η | (cut s (X ω), ctmcPath Q (X ω s) η) ∈ E} ∂P := by
  intro P X
  let C := fun ω => cut s (X ω)
  let F := fun ω => future s (X ω)
  have hC : Measurable C := Measurable.of_eval fun _ => measurable_ctmcPath _ _
  have hF : Measurable F := Measurable.of_eval fun _ => measurable_ctmcPath _ _
  let R := fun j => P.restrict {ω | X ω s = j}
  have hj (j : Fin 2) : MeasurableSet {ω | X ω s = j} :=
    measurableSet_eq_fun (measurable_ctmcPath i s) measurable_const
  have piece (j : Fin 2) : R j {ω | (C ω, F ω) ∈ E} =
      ∫⁻ ω, P {η | (C ω, ctmcPath Q (X ω s) η) ∈ E} ∂R j := by
    let Y := ctmcPath Q j
    have hY : Measurable Y := Measurable.of_eval fun _ => measurable_ctmcPath _ _
    have heq : (R j).map (fun ω => (C ω, F ω)) = ((R j).map C).prod (P.map Y) :=
      joint_law hQ i j s
    change (R j) ((fun ω => (C ω, F ω)) ⁻¹' E) = _
    rw [← Measure.map_apply (hC.prodMk hF) he, heq, Measure.prod_apply he,
      lintegral_map (measurable_measure_prodMk_left he) hC]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hj j)] with ω hω
    change X ω s = j at hω
    have hg : Measurable (Prod.mk (C ω) : Trace → Trace × Trace) :=
      measurable_const.prodMk measurable_id
    rw [hω, Measure.map_apply hY (he.preimage hg)]
    rfl
  have eq : R 0 + R 1 = P := by
    have hh : {ω | X ω s = 1} = {ω | X ω s = 0}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff]
      generalize X ω s = j
      fin_cases j <;> decide
    unfold R
    rw [hh, Measure.restrict_add_restrict_compl (hj 0)]
  exact (congrArg (fun m : Measure Input => m {ω | (C ω, F ω) ∈ E}) eq.symm).trans
    ((congrArg₂ (· + ·) (piece 0) (piece 1)).trans (by rw [← lintegral_add_measure, eq]))

end

noncomputable section

variable {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x : ℝ} {i : Fin 2} {ω : Input}

-- Keep the terminal regime from the signal, not from the scanning algorithm.
private def readPair (b₁ b₂ μ₁ μ₂ x : ℝ) (t : ℝ≥0) (r : Trace) : ℝ × Fin 2 :=
  (recover b₁ b₂ μ₁ μ₂ x r t, r t)

private theorem read_measurable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (t : ℝ≥0) : Measurable fun p : ℝ × Trace => readPair b₁ b₂ μ₁ μ₂ p.1 t p.2 := by
  exact (measurable_recover hm hn t).prodMk ((measurable_pi_apply t).comp measurable_snd)

private abbrev pairAt (b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x : ℝ) (i : Fin 2) (ω : Input) (t : ℝ≥0) :=
  (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t, regime q₁₂ q₂₁ i ω t)

private theorem read_eq (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (h : IsGoodPath q₁₂ q₂₁ i ω)
    (t : ℝ≥0) (r : Trace) (hr : ∀ u ≤ t, r u = ctmcPath (rateMatrix q₁₂ q₂₁) i ω u) :
    readPair b₁ b₂ μ₁ μ₂ x t r = pairAt b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t := by
  have h₀ : switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω 0 = x := by
    have hs := (IsGoodPath.start (b₁ := b₁) (b₂ := b₂) h h₁ h₂ hm hn hx).2.1
    have he := (hs.self_of_nhdsWithin (show (0 : ℝ) ∈ Ici 0 from le_rfl)).2
    have hμ : ![μ₁, μ₂] i ∈ Icc (0 : ℝ) 1 := by
      fin_cases i
      · exact hm
      · exact hn
    exact he.trans (flow_zero hμ hx)
  have he := h.restart (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx 0 t r (by
    intro u hu
    simpa [regime] using hr u hu)
  simp only [NNReal.coe_zero, h₀, zero_add] at he
  exact Prod.ext he (by simpa [regime, readPair, pairAt] using hr t le_rfl)

private theorem law_eq (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (t : ℝ≥0) (D : Set (ℝ × Fin 2)) :
    switchingMeasure q₁₂ q₂₁ {ω | pairAt b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t ∈ D} =
      switchingMeasure q₁₂ q₂₁ {ω | readPair b₁ b₂ μ₁ μ₂ x t
        (ctmcPath (rateMatrix q₁₂ q₂₁) i ω) ∈ D} := by
  apply measure_congr
  filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
  rw [read_eq (b₁ := b₁) (b₂ := b₂) hm hn h₁ h₂ hx hω t
    (ctmcPath (rateMatrix q₁₂ q₂₁) i ω) (fun _ _ => rfl)]

/-- For both mutation rates in `[0,1]` and positive switching rates, the pair of frequency
and regime at each fixed nonnegative time is almost everywhere measurable from each
initial state in `[0,1] × Fin 2`. -/
public theorem pair_aemeasurable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ≥0) :
    AEMeasurable (fun ω => (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t, regime q₁₂ q₂₁ i ω t))
      (switchingMeasure q₁₂ q₂₁) := by
  have hf : Measurable (ctmcPath (rateMatrix q₁₂ q₂₁) i) :=
    Measurable.of_eval fun _ => measurable_ctmcPath _ _
  refine ((read_measurable (b₁ := b₁) (b₂ := b₂) hm hn t).comp
    ((measurable_const (a := x)).prodMk hf)).aemeasurable.congr ?_
  filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hω
  exact read_eq hm hn h₁ h₂ hx hω t _ (fun _ _ => rfl)

/-- For positive switching rates and both mutation rates in `[0,1]`, the probability of
each measurable set of pairs at fixed `t ≥ 0` is measurable in the initial state in
`[0,1] × Fin 2`. -/
public theorem transition_measurable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (t : ℝ≥0) (D : Set (ℝ × Fin 2)) (hD : MeasurableSet D) :
    Measurable (fun y : Icc (0 : ℝ) 1 × Fin 2 => switchingMeasure q₁₂ q₂₁
      {ω | (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ y.1.val y.2 ω t, regime q₁₂ q₂₁ y.2 ω t) ∈ D}) := by
  have : Fact (0 < q₁₂) := ⟨h₁⟩
  have : Fact (0 < q₂₁) := ⟨h₂⟩
  apply measurable_from_prod_countable_left
  intro i
  have hf : Measurable (ctmcPath (rateMatrix q₁₂ q₂₁) i) :=
    Measurable.of_eval fun _ => measurable_ctmcPath _ _
  let G := fun p : Icc (0 : ℝ) 1 × Input =>
    readPair b₁ b₂ μ₁ μ₂ p.1.val t (ctmcPath (rateMatrix q₁₂ q₂₁) i p.2)
  have hg : Measurable G := (read_measurable hm hn t).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk (hf.comp measurable_snd))
  have he : (fun y : Icc (0 : ℝ) 1 => switchingMeasure q₁₂ q₂₁
      {ω | pairAt b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ y.val i ω t ∈ D}) =
      (fun y => switchingMeasure q₁₂ q₂₁ (Prod.mk y ⁻¹' (G ⁻¹' D))) :=
    funext fun y => law_eq hm hn h₁ h₂ y.property i t D
  exact he.symm ▸ measurable_measure_prodMk_left (ν := switchingMeasure q₁₂ q₂₁) (hD.preimage hg)

/-- For both mutation rates and the starting frequency in `[0,1]` and positive switching
rates, the pair satisfies the Markov identity at deterministic times `s,t ≥ 0` for every
measurable event of its history stopped at `s` and every measurable set at `s+t`. -/
public theorem history_markov (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin 2) (s t : ℝ≥0)
    (A : Set (ℝ≥0 → ℝ × Fin 2)) (hA : MeasurableSet A)
    (D : Set (ℝ × Fin 2)) (hD : MeasurableSet D) :
    let P := switchingMeasure q₁₂ q₂₁
    let Y := fun (y : ℝ × Fin 2) ω (t : ℝ) =>
      (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ y.1 y.2 ω t, regime q₁₂ q₂₁ y.2 ω t)
    let H := {ω | (fun u : ℝ≥0 => Y (x, i) ω (min u s)) ∈ A}
    P {ω | ω ∈ H ∧ Y (x, i) ω (s + t : ℝ≥0) ∈ D} =
      ∫⁻ ω in H, P {η | Y (Y (x, i) ω s) η t ∈ D} ∂P := by
  intro P Y H
  let Q := rateMatrix q₁₂ q₂₁
  let X := ctmcPath Q i
  let L := fun (r : Trace) (u : ℝ≥0) => readPair b₁ b₂ μ₁ μ₂ x (min u s) r
  let Z := fun (r : Trace) => readPair b₁ b₂ μ₁ μ₂ x s r
  let G := fun p : Trace × Trace => readPair b₁ b₂ μ₁ μ₂ (Z p.1).1 t p.2
  let E := {p : Trace × Trace | L p.1 ∈ A ∧ G p ∈ D}
  let H' := {ω | L (cut s (X ω)) ∈ A}
  have hr (u : ℝ≥0) : Measurable fun r : Trace => readPair b₁ b₂ μ₁ μ₂ x u r :=
    (read_measurable hm hn u).comp (measurable_const.prodMk measurable_id)
  have hl : Measurable L := Measurable.of_eval fun u => hr _
  have hg : Measurable G := (read_measurable hm hn t).comp
    (((hr s).fst.comp measurable_fst).prodMk measurable_snd)
  have he : MeasurableSet E := (hA.preimage (hl.comp measurable_fst)).inter (hD.preimage hg)
  have hcut : Measurable (fun ω => cut s (X ω)) :=
    Measurable.of_eval fun _ => measurable_ctmcPath _ _
  have hm' : MeasurableSet H' := hA.preimage (hl.comp hcut)
  have hpath (ω : Input) (hw : IsGoodPath q₁₂ q₂₁ i ω) (u : ℝ≥0) (hu : u ≤ s) :
      readPair b₁ b₂ μ₁ μ₂ x u (cut s (X ω)) = Y (x, i) ω u := by
    apply read_eq hm hn h₁ h₂ hx hw
    intro z hz
    simp only [cut, min_eq_left (hz.trans hu), X, Q]
  have heq : H =ᵐ[P] H' := by
    filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hw
    have hh : L (cut s (X ω)) = fun u : ℝ≥0 => Y (x, i) ω (min u s : ℝ≥0) :=
      funext fun u => hpath ω hw _ (min_le_right ..)
    change ((fun u : ℝ≥0 => Y (x, i) ω (min u s)) ∈ A) ↔ (L (cut s (X ω)) ∈ A)
    simp only [hh, NNReal.coe_min]
  have hrate := isRateMatrix_rateMatrix h₁.le h₂.le
  have hp : P = ctmcInputMeasure hrate := by
    exact dite_eq_left (show 0 ≤ q₁₂ ∧ 0 ≤ q₂₁ from ⟨h₁.le, h₂.le⟩)
  have hsplit : P {ω | (cut s (X ω), future s (X ω)) ∈ E} =
      ∫⁻ ω, P {η | (cut s (X ω), ctmcPath Q (X ω s) η) ∈ E} ∂P := by
    rw [hp]
    exact restart_event hrate i s E he
  trans P {ω | (cut s (X ω), future s (X ω)) ∈ E}
  · apply measure_congr
    filter_upwards [ae_isGoodPath h₁ h₂ i, heq] with ω hw hh
    have hw' : G (cut s (X ω), future s (X ω)) = Y (x, i) ω (s + t : ℝ≥0) := by
      have hz : Z (cut s (X ω)) = Y (x, i) ω s := hpath ω hw s le_rfl
      change readPair _ _ _ _ (Z (cut s (X ω))).1 _ _ = _
      rw [hz]
      refine Prod.ext (hw.restart h₁ h₂ hm hn hx s t (future s (X ω)) ?_) ?_
      · intro u _
        simp [future, X, Q, regime]
      · simp [readPair, future, Y, regime, X, Q]
    change (ω ∈ H ∧ Y (x, i) ω (s + t : ℝ≥0) ∈ D) ↔
      (ω ∈ H' ∧ G (cut s (X ω), future s (X ω)) ∈ D)
    rw [hw', hh]
  rw [hsplit, Measure.restrict_congr_set heq, ← lintegral_indicator hm']
  apply lintegral_congr_ae
  filter_upwards [ae_isGoodPath h₁ h₂ i] with ω hw
  by_cases hh : ω ∈ H'
  · rw [indicator_of_mem hh]
    have hz : Z (cut s (X ω)) = Y (x, i) ω s := hpath ω hw s le_rfl
    have hx' := (hw.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx).1 s s.coe_nonneg
    have hr' : (Y (x, i) ω s).2 = X ω s := by simp [Y, regime, X, Q]
    have hevent : {η | (cut s (X ω), ctmcPath Q (X ω s) η) ∈ E} =
        {η | readPair b₁ b₂ μ₁ μ₂ (Y (x, i) ω s).1 t (ctmcPath Q (X ω s) η) ∈ D} := by
      ext η
      change (ω ∈ H' ∧ readPair _ _ _ _ (Z (cut s (X ω))).1 _ _ ∈ D) ↔ _
      rw [hz, and_iff_right hh]
      rfl
    rw [hevent, ← hr']
    exact (law_eq (b₁ := b₁) (b₂ := b₂) hm hn h₁ h₂ hx' (Y (x, i) ω s).2 t D).symm
  · rw [indicator_of_notMem hh]
    have hevent : {η | (cut s (X ω), ctmcPath Q (X ω s) η) ∈ E} = ∅ := by
      ext η
      exact iff_of_false (fun h => hh h.1) (notMem_empty η)
    rw [hevent, measure_empty]

end

end Domains.Biology.Dynamics.SwitchedReplicatorMutator
