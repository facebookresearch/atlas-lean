/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.ProductMeasure
import MathlibExt.Probability.Distributions.PoissonRace

/-!
# Finite marking of a Poisson process

For each time grid, first condition on the unmarked counts at its endpoints. The marks in the
resulting disjoint blocks have independent multinomial histograms. Averaging over the independent
Poisson block sizes yields a product law for the full array of marked increments. A common grid
then recovers the finite observations of all the marked paths.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {ν : Measure ι} [IsProbabilityMeasure ν]

/-- **Categorical thinning count.** The number of arrivals with mark `c` among the first `N t ω`
arrivals. Arrival indices start at zero. This specializes `PoissonProcess.thinning` to the Boolean
predicate that an i.i.d. categorical mark equals `c`.

Source: introduced here as a categorical specialization of `PoissonProcess.thinning`. -/
noncomputable def PoissonProcess.markedCount (N : ℝ≥0 → Ω → ℕ) (Z : ℕ → Ω → ι) (c : ι)
    (t : ℝ≥0) (ω : Ω) : ℕ :=
  PoissonProcess.thinning N (fun j ω => decide (Z j ω = c)) t ω

private noncomputable def histogramMeasure (ν : Measure ι) (m : ℕ) : Measure (ι → ℕ) :=
  (Measure.pi fun _ : Fin m ↦ ν).map (fun (z : Fin m → ι) c ↦ #{j | z j = c})

omit [IsProbabilityMeasure ν] in
private lemma hasLaw_fixedHistogram [Finite ι] {Z : ℕ → Ω → ι}
    (hZ : ∀ j, HasLaw (Z j) ν P) (hi : iIndepFun Z P) (u : Finset ℕ) :
    HasLaw (fun ω c ↦ (u.filter fun j ↦ Z j ω = c).card)
      (histogramMeasure ν u.card) P := by
  let e := u.orderEmbOfFin rfl
  let H (z : Fin u.card → ι) (c : ι) := #{j | z j = c}
  have hl := (hi.precomp e.injective).hasLaw_pi (fun j ↦ hZ (e j))
  refine ((hasLaw_map (measurable_of_countable H).aemeasurable).comp hl).congr ?_
  apply Filter.Eventually.of_forall
  intro ω
  funext c
  simp only [Function.comp_apply, H, Finset.card_filter]
  calc
    (∑ i ∈ u, if Z i ω = c then 1 else 0) =
        ∑ i ∈ Finset.univ.map e.toEmbedding, if Z i ω = c then 1 else 0 := by
      rw [Finset.map_orderEmbOfFin_univ]
    _ = _ := Finset.sum_map _ _ _

private lemma indep_fixedHistograms [Finite ι] {κ : Type*} [Finite κ]
    {Z : ℕ → Ω → ι} (hZ : ∀ j, HasLaw (Z j) ν P) (hi : iIndepFun Z P)
    (u : κ → Finset ℕ) (hu : Pairwise fun i j ↦ Disjoint (u i) (u j)) :
    iIndepFun (fun i ω c ↦ ((u i).filter fun j ↦ Z j ω = c).card) P := by
  classical
  let _ := Fintype.ofFinite κ
  have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  let f (j : (i : κ) × u i) : ℕ := j.2
  have hf : Function.Injective f := by
    rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ hab
    change a = b at hab
    subst b
    have hij : i = j := by
      by_contra h
      exact (Finset.disjoint_left.1 (hu h)) ha hb
    subst j
    rfl
  have hrow (i : κ) : HasLaw (fun ω (j : u i) ↦ Z j ω) (Measure.pi fun _ : u i ↦ ν) P :=
    (hi.precomp Subtype.val_injective).hasLaw_pi fun j ↦ hZ j
  have hflat := (hi.precomp hf).hasLaw_pi (fun j ↦ hZ (f j))
  let e := MeasurableEquiv.piCurry (fun (i : κ) (_ : u i) ↦ ι)
  have hgroup : iIndepFun (fun i ω (j : u i) ↦ Z j ω) P := by
    apply (iIndepFun_iff_hasLaw_pi_pi hrow).2
    have he : MeasurePreserving e (Measure.pi fun _ : (i : κ) × u i ↦ ν)
        (Measure.pi fun i ↦ Measure.pi fun _ : u i ↦ ν) :=
      ⟨e.measurable, by
        simpa only [Measure.infinitePi_eq_pi] using
          (Measure.infinitePi_map_piCurry (fun (i : κ) (_ : u i) ↦ ν))⟩
    exact he.fun_comp_hasLaw hflat
  have h := hgroup.comp
    (fun i (z : u i → ι) (c : ι) ↦ ∑ j : u i, if z j = c then (1 : ℕ) else 0)
    (fun _ ↦ measurable_of_countable _)
  convert h using 1
  funext i ω c
  simp only [Function.comp_apply, Finset.card_filter]
  exact (Finset.sum_coe_sort (u i) _).symm

private lemma disjoint_blocks {n : ℕ} {c : Fin (n + 1) → ℕ} (hc : Monotone c) :
    Pairwise fun (i j : Fin n) ↦
      Disjoint (Finset.Ico (c i.castSucc) (c i.succ)) (Finset.Ico (c j.castSucc) (c j.succ)) := by
  intro i j hij
  apply Finset.disjoint_left.2
  intro k hki hkj
  simp only [Finset.mem_Ico] at hki hkj
  rcases lt_or_gt_of_ne hij with h | h
  · have hle := hc (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h)
    omega
  · have hle := hc (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h)
    omega

private lemma measurable_histogram [Countable ι] (u : Finset ℕ) :
    Measurable (fun (z : ℕ → ι) c ↦ (u.filter fun j ↦ z j = c).card) := by
  apply Measurable.of_eval
  intro c
  simp only [Finset.card_filter]
  exact u.measurable_sum fun j _ ↦
    (measurable_of_countable (fun z : ι ↦ if z = c then (1 : ℕ) else 0)).comp
      (measurable_pi_apply j)

private lemma hasLaw_markedBlocks [Fintype ι] {n : ℕ} (X : Ω → Fin (n + 1) → ℕ)
    (Z : ℕ → Ω → ι) (rates : Fin n → ℝ≥0)
    (hmX : AEMeasurable X P) (hZ : ∀ j, HasLaw (Z j) ν P) (hiZ : iIndepFun Z P)
    (hXZ : IndepFun X (fun ω j ↦ Z j ω) P) (hmono : ∀ᵐ ω ∂P, Monotone (X ω))
    (hD : ∀ i : Fin n, HasLaw (fun ω ↦ X ω i.succ - X ω i.castSucc)
      (poissonMeasure (rates i)) P)
    (hiD : iIndepFun (fun (i : Fin n) ω ↦ X ω i.succ - X ω i.castSucc) P) :
    HasLaw (fun ω (i : Fin n) c ↦
      ((Finset.Ico (X ω i.castSucc) (X ω i.succ)).filter fun j ↦ Z j ω = c).card)
      (Measure.pi fun i ↦ Measure.pi fun c ↦
        poissonMeasure (rates i * (ν.real {c}).toNNReal)) P := by
  classical
  have : IsProbabilityMeasure P := hiZ.isProbabilityMeasure
  let C (x : (Fin (n + 1) → ℕ) × (ℕ → ι)) (i : Fin n) (c : ι) : ℕ :=
    ((Finset.Ico (x.1 i.castSucc) (x.1 i.succ)).filter fun j ↦ x.2 j = c).card
  have hmC : Measurable C := measurable_from_prod_countable_right fun x ↦
    Measurable.of_eval fun i ↦ measurable_histogram (Finset.Ico (x i.castSucc) (x i.succ))
  have hmZ : AEMeasurable (fun ω j ↦ Z j ω) P := .of_eval fun j ↦ (hZ j).aemeasurable
  have hmPair := hmX.prodMk hmZ
  refine ⟨hmC.comp_aemeasurable hmPair, ?_⟩
  change P.map (C ∘ (fun ω ↦ (X ω, fun j ↦ Z j ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmC.aemeasurable hmPair,
    hXZ.map_prod_eq_prod_map_map hmX hmZ]
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply hmC (measurableSet_singleton y),
    Measure.prod_apply (hmC (measurableSet_singleton y)), Measure.pi_singleton]
  let g (i : Fin n) (m : ℕ) := histogramMeasure ν m {y i}
  have hcAE : ∀ᵐ x ∂P.map X, Monotone x :=
    (ae_map_iff hmX MeasurableSet.of_discrete).2 hmono
  have hcond :
      (∫⁻ x, (P.map (fun ω j ↦ Z j ω)) (Prod.mk x ⁻¹' (C ⁻¹' {y})) ∂P.map X) =
        ∫⁻ x, ∏ i : Fin n, g i (x i.succ - x i.castSucc) ∂P.map X := by
    apply lintegral_congr_ae
    filter_upwards [hcAE] with x hx
    let u (i : Fin n) := Finset.Ico (x i.castSucc) (x i.succ)
    have hrow (i : Fin n) := hasLaw_fixedHistogram hZ hiZ (u i)
    have : ∀ i : Fin n, IsProbabilityMeasure (histogramMeasure ν (u i).card) :=
      fun i ↦ (hrow i).isProbabilityMeasure_iff.mp inferInstance
    have hfixed := (indep_fixedHistograms hZ hiZ u (disjoint_blocks hx)).hasLaw_pi hrow
    have hs : MeasurableSet (Prod.mk x ⁻¹' (C ⁻¹' {y})) :=
      (hmC (measurableSet_singleton y)).preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply_of_aemeasurable hmZ hs]
    change P ((fun ω i c ↦ ((u i).filter fun j ↦ Z j ω = c).card) ⁻¹' {y}) = _
    rw [← Measure.map_apply_of_aemeasurable hfixed.aemeasurable (measurableSet_singleton y),
      hfixed.map_eq, Measure.pi_singleton]
    simp only [g, u, Nat.card_Ico]
  rw [hcond, lintegral_map' Measurable.of_discrete.aemeasurable hmX]
  let D (ω : Ω) (i : Fin n) := X ω i.succ - X ω i.castSucc
  let G (z : Fin n → ℕ) := ∏ i, g i (z i)
  change (∫⁻ ω, G (D ω) ∂P) = _
  rw [(hiD.hasLaw_pi hD).lintegral_comp (measurable_of_countable G).aemeasurable]
  change (∫⁻ z, ∏ i, g i (z i) ∂Measure.pi (fun i ↦ poissonMeasure (rates i))) = _
  have hg (i : Fin n) : Measurable (g i) := measurable_of_countable _
  have hind := iIndepFun_pi (μ := fun i ↦ poissonMeasure (rates i))
    (X := g) (fun i ↦ (hg i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i ↦ (hg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval (fun i ↦ poissonMeasure (rates i)) i).hasLaw.lintegral_comp
    (hg i).aemeasurable]
  change (∫⁻ m, histogramMeasure ν m {y i} ∂poissonMeasure (rates i)) = _
  rw [← Measure.bind_apply (measurableSet_singleton (y i))
    (measurable_of_countable (histogramMeasure ν)).aemeasurable]
  exact congrArg (fun μ : Measure (ι → ℕ) ↦ μ {y i})
    (poissonMeasure_bind_histogram (rates i) ν)

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma markedCount_mono {N : ℝ≥0 → Ω → ℕ} {Z : ℕ → Ω → ι} {ω : Ω}
    (hN : Monotone (fun t ↦ N t ω)) (c : ι) :
    Monotone (fun t ↦ PoissonProcess.markedCount N Z c t ω) :=
  fun _ _ hst ↦ Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (hN hst)))

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma markedCount_sub {N : ℝ≥0 → Ω → ℕ} {Z : ℕ → Ω → ι} (c : ι)
    {s t : ℝ≥0} {ω : Ω} (h : N s ω ≤ N t ω) :
    PoissonProcess.markedCount N Z c t ω - PoissonProcess.markedCount N Z c s ω =
      ((Finset.Ico (N s ω) (N t ω)).filter fun j ↦ Z j ω = c).card := by
  unfold PoissonProcess.markedCount PoissonProcess.thinning
  simp only [decide_eq_true_eq]
  rw [← Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (Finset.range_mono h))]
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  by_cases hj : Z j ω = c <;> simp [hj, not_lt, and_comm]

private lemma hasLaw_markedIncrements [Fintype ι]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι}
    (hN : IsPoissonProcess N r P) (hZ : ∀ j, HasLaw (Z j) ν P) (hiZ : iIndepFun Z P)
    (hNZ : IndepFun (fun ω t ↦ N t ω) (fun ω j ↦ Z j ω) P)
    {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω c (i : Fin n) ↦ PoissonProcess.markedCount N Z c (t i.succ) ω -
      PoissonProcess.markedCount N Z c (t i.castSucc) ω)
      (Measure.pi fun c ↦ Measure.pi fun i ↦
        poissonMeasure ((r * (ν.real {c}).toNNReal) * (t i.succ - t i.castSucc))) P := by
  let μ (i : Fin n) (c : ι) :=
    poissonMeasure ((r * (ν.real {c}).toNNReal) * (t i.succ - t i.castSucc))
  have hmN (s : ℝ≥0) : AEMeasurable (N s) P := by
    apply (hN.hasLaw_sub (s := 0) (t := s) bot_le).aemeasurable.congr
    filter_upwards [hN.ae_zero] with ω hω
    simp only [hω, Nat.sub_zero]
  have hl := hasLaw_markedBlocks (fun ω i ↦ N (t i) ω) Z
    (fun i ↦ r * (t i.succ - t i.castSucc))
    (AEMeasurable.of_eval fun i ↦ hmN (t i)) hZ hiZ
    (hNZ.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (t i)) measurable_id)
    (by
      filter_upwards [hN.ae_monotone] with ω hω
      exact hω.comp ht)
    (fun i ↦ hN.hasLaw_sub (ht i.castSucc_le_succ)) (hN.hasIndepIncrements n t ht)
  have hrows : HasLaw (fun ω (i : Fin n) c ↦ PoissonProcess.markedCount N Z c (t i.succ) ω -
      PoissonProcess.markedCount N Z c (t i.castSucc) ω)
      (Measure.pi fun i ↦ Measure.pi (μ i)) P := by
    have hl' : HasLaw (fun ω (i : Fin n) c ↦
        ((Finset.Ico (N (t i.castSucc) ω) (N (t i.succ) ω)).filter fun j ↦ Z j ω = c).card)
        (Measure.pi fun i ↦ Measure.pi (μ i)) P := by
      simpa only [μ, mul_right_comm] using hl
    apply hl'.congr
    filter_upwards [hN.ae_monotone] with ω hω
    funext i c
    exact markedCount_sub (Z := Z) c (hω (ht i.castSucc_le_succ))
  let transpose (x : Fin n → ι → ℕ) (c : ι) (i : Fin n) := x i c
  have hm : Measurable transpose := measurable_of_countable _
  have hp : MeasurePreserving transpose (Measure.pi fun i ↦ Measure.pi (μ i))
      (Measure.pi fun c ↦ Measure.pi (fun i ↦ μ i c)) := by
    refine ⟨hm, ?_⟩
    apply Measure.ext_of_singleton
    intro y
    have hpre : transpose ⁻¹' {y} = {fun i c ↦ y c i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, transpose]
      exact forall_comm
    rw [Measure.map_apply hm (measurableSet_singleton y), hpre,
      Measure.pi_singleton, Measure.pi_singleton]
    simp_rw [Measure.pi_singleton]
    exact Finset.prod_comm
  exact hp.fun_comp_hasLaw hrows

private lemma sum_grid_increments {n : ℕ} (f : Fin (n + 1) → ℕ) (hf : Monotone f)
    (h0 : f 0 = 0) (j : Fin (n + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j.val),
      (f i.succ - f i.castSucc)) = f j := by
  have aux (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        (f i.succ - f i.castSucc)) = f ⟨k, Nat.lt_succ_of_le hk⟩ := by
    induction k with
    | zero => simpa using h0.symm
    | succ k ih =>
      let a : Fin n := ⟨k, by omega⟩
      have hset : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
          insert a (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change i.val < k + 1 ↔ i.val = k ∨ i.val < k
        omega
      rw [hset, Finset.sum_insert (by simp [a]), ih (by omega)]
      exact Nat.sub_add_cancel (hf a.castSucc_le_succ)
  exact aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma indep_paths_of_grid {S : Type*} {M : S → ℝ≥0 → Ω → ℕ} {R : S → ℝ≥0}
    (hP : ∀ c, IsPoissonProcess (M c) (R c) P)
    (hgrid : ∀ {n : ℕ} (t : Fin (n + 1) → ℝ≥0), Monotone t →
      iIndepFun (fun c ω (i : Fin n) ↦ M c (t i.succ) ω - M c (t i.castSucc) ω) P) :
    iIndepFun (fun c ω t ↦ M c t ω) P := by
  classical
  apply iIndepFun.iIndepFun_process₀ (X := M)
  · intro c t
    apply ((hP c).hasLaw_sub (s := 0) (t := t) bot_le).aemeasurable.congr
    filter_upwards [(hP c).ae_zero] with ω hω
    simp only [hω, Nat.sub_zero]
  · intro I J
    let S₀ : Finset ℝ≥0 := insert 0 (I.attach.biUnion J)
    have hpos : 0 < S₀.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, S₀.card = n + 1 := ⟨S₀.card - 1, by omega⟩
    let e := S₀.orderIsoOfFin hn
    let t (i : Fin (n + 1)) : ℝ≥0 := e i
    have ht : Monotone t := e.monotone
    have ht0 : t 0 = 0 := by
      apply le_antisymm _ bot_le
      let j := e.symm ⟨0, Finset.mem_insert_self _ _⟩
      have hj : t j = 0 := by simp [t, j]
      exact (ht (Fin.zero_le j)).trans_eq hj
    let k (c : I) (s : J c) : Fin (n + 1) :=
      e.symm ⟨s, Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨c, Finset.mem_attach _ _, s.property⟩)⟩
    have hk (c : I) (s : J c) : t (k c s) = s := by simp [t, k]
    have hi := (hgrid t ht).precomp (Subtype.val_injective (p := (· ∈ I)))
    let reconstruct (c : I) (d : Fin n → ℕ) (s : J c) :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (k c s).val), d i
    apply (hi.comp reconstruct (fun _ ↦ measurable_of_countable _)).congr
    intro c
    filter_upwards [(hP c).ae_zero, (hP c).ae_monotone] with ω h0 hm
    funext s
    change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < (k c s).val),
      (M c (t i.succ) ω - M c (t i.castSucc) ω)) = M c s ω
    rw [← hk c s]
    exact sum_grid_increments (fun i ↦ M c (t i) ω) (hm.comp ht) (ht0 ▸ h0) (k c s)

private lemma hasLaw_pi_eval {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {X : Ω → I → E}
    (hX : HasLaw X (Measure.pi μ) P) (i : I) : HasLaw (fun ω ↦ X ω i) (μ i) P :=
  (measurePreserving_eval μ i).fun_comp_hasLaw hX

private lemma indep_of_hasLaw_pi {I E : Type*} [Fintype I] [MeasurableSpace E]
    [IsProbabilityMeasure P] (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {X : Ω → I → E} (hX : HasLaw X (Measure.pi μ) P) :
    iIndepFun (fun i ω ↦ X ω i) P :=
  (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ hasLaw_pi_eval μ hX i)).2 hX

private lemma isPoissonProcess_of_grid [IsProbabilityMeasure P]
    {A : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h0 : ∀ᵐ ω ∂P, A 0 ω = 0) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω)
    (hgrid : ∀ {n : ℕ} (t : Fin (n + 1) → ℝ≥0), Monotone t →
      HasLaw (fun ω (i : Fin n) ↦ A (t i.succ) ω - A (t i.castSucc) ω)
        (Measure.pi fun i ↦ poissonMeasure (r * (t i.succ - t i.castSucc))) P) :
    IsPoissonProcess A r P := by
  refine ⟨h0, hmono, ?_, ?_⟩
  · intro n t ht
    let μ (i : Fin n) := poissonMeasure (r * (t i.succ - t i.castSucc))
    exact indep_of_hasLaw_pi μ (hgrid t ht)
  · intro s t hst
    let ts : Fin 2 → ℝ≥0 := ![s, t]
    have hts : Monotone ts := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hst
    let μ (i : Fin 1) := poissonMeasure (r * (ts i.succ - ts i.castSucc))
    exact hasLaw_pi_eval μ (hgrid ts hts) 0

/-- **Joint finite marking of a Poisson process.** Independently assigning i.i.d. marks with law
`ν` to the arrivals of a rate-`r` Poisson process gives jointly independent counting processes,
one for each mark `c`, of rates `r * ν.real {c}`. Independence is of the entire random paths, with
the product measurable space on time-indexed counts. This extends `IsPoissonProcess.thinning`,
which proves the Poisson law of one Boolean-thinned path.

Source: derived here from independent multinomial histograms on disjoint arrival blocks. -/
theorem IsPoissonProcess.markedCount [Finite ι]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι}
    (hN : IsPoissonProcess N r P) (hZ : ∀ j, HasLaw (Z j) ν P) (hiZ : iIndepFun Z P)
    (hNZ : IndepFun (fun ω t ↦ N t ω) (fun ω j ↦ Z j ω) P) :
    (∀ c, IsPoissonProcess (PoissonProcess.markedCount N Z c) (r * (ν.real {c}).toNNReal) P) ∧
      iIndepFun (fun c ω t ↦ PoissonProcess.markedCount N Z c t ω) P := by
  classical
  let _ := Fintype.ofFinite ι
  have : IsProbabilityMeasure P := hiZ.isProbabilityMeasure
  let M := PoissonProcess.markedCount N Z
  let R (c : ι) := r * (ν.real {c}).toNNReal
  let μ {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (c : ι) (i : Fin n) :=
    poissonMeasure (R c * (t i.succ - t i.castSucc))
  have hgrid {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
      HasLaw (fun ω c (i : Fin n) ↦ M c (t i.succ) ω - M c (t i.castSucc) ω)
        (Measure.pi fun c ↦ Measure.pi (μ t c)) P :=
    hasLaw_markedIncrements hN hZ hiZ hNZ t ht
  have hcol {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (c : ι) :
      HasLaw (fun ω (i : Fin n) ↦ M c (t i.succ) ω - M c (t i.castSucc) ω)
        (Measure.pi (μ t c)) P :=
    hasLaw_pi_eval (fun c ↦ Measure.pi (μ t c)) (hgrid t ht) c
  have hP (c : ι) : IsPoissonProcess (M c) (R c) P := by
    apply isPoissonProcess_of_grid (hgrid := fun t ht ↦ hcol t ht c)
    · filter_upwards [hN.ae_zero] with ω hω
      simp [M, PoissonProcess.markedCount, PoissonProcess.thinning, hω]
    · filter_upwards [hN.ae_monotone] with ω hω
      exact markedCount_mono (Z := Z) hω c
  refine ⟨hP, indep_paths_of_grid hP ?_⟩
  intro n t ht
  exact indep_of_hasLaw_pi (fun c ↦ Measure.pi (μ t c)) (hgrid t ht)

end ProbabilityTheory
