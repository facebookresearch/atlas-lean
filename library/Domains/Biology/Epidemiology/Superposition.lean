/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Superposition of single-index-case branching epidemics

An outbreak without susceptible depletion is an age-dependent branching process: every case
independently has negative-binomial offspring with mean `R` and dispersion `k`, and each
secondary case is infected after an independent generation interval with law `G` on `(0, ∞)`.
The marks of all potential vertices of the genealogical tree are i.i.d. under
`transmissionLaw R k G`. Riou and Althaus (2020) build epidemics started by `n` index cases,
introduced at random times `Tᵢ` independent of transmission, by resampling and time-shifting
single-index-case epidemics.

## Main result

* `branching_epidemic_superposition`: the single-founder cumulative incidence is almost surely
  finite at every time and equals `1` at time `0`; the forest counts are almost surely finite;
  the subtree processes are i.i.d. copies independent of the introduction dates; jointly with the
  dates, the combined cumulative incidence has the law of `∑ᵢ Cᵢ (t - Tᵢ)`. For `n > 0`, the
  founders’ total direct offspring is negative binomial with mean `n R` and dispersion `n k`;
  for `n = 0` its law is the point mass at zero. The forest goes extinct with probability
  `q ^ n`, where `q` is the least fixed point of `nbPgf R k` in `[0, 1]`.

## Proof outline

The founder's mark is independent of the sequence of potential subtrees, which are i.i.d.
with law `transmissionLaw R k G`. The founder's offspring count determines the length of
the initial segment retained. The probability of extinction by generation `g` is the `g`-th
iterate of the offspring generating function at `0`, which increases to `extinctionProb`. For
finiteness at finite times, the discounted weight `∑ᵥ exp (-θ τᵥ)` of the tree has expectation
at most `∑ (R φ(θ))ⁱ`, where `φ(θ) = ∫ exp (-θ d) dG(d) → 0` as `θ → ∞`. For `θ ≥ 0`, the
number of cases by time `t` is at most `exp (θ t)` times this weight. The forest statements
then follow from the product law of the founders' marks and its independence from the dates.

## References

* J. Riou and C. L. Althaus, "Pattern of early human-to-human transmission of Wuhan 2019 novel
  coronavirus (2019-nCoV), December 2019 to January 2020", Eurosurveillance 25(4) (2020),
  2000058.
-/

@[expose] public section

namespace WantedExt.Biology.SuperpositionWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open scoped BigOperators ENNReal

/-- At each potential vertex, an offspring count and a sequence of edge delays.
The root is `[]`; `j :: v` is child `j` of vertex `v`, with children numbered from zero. -/
abbrev Transmission := List ℕ → ℕ × (ℕ → ℝ)

/-- Independent vertex marks, each consisting of a negative-binomial offspring count
and independent generation intervals with common law `G`, independent of the count.
For `R ≥ 0`, `k > 0` and a probability law `G`, this is a probability measure. -/
noncomputable def transmissionLaw (R k : ℝ) (G : Measure ℝ) : Measure Transmission :=
  Measure.infinitePi fun _ : List ℕ =>
    (nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)

/-- Infection time relative to the founder, or `none` for a vertex outside the genealogy.
Each existing case transmits to exactly its prescribed children, without susceptible depletion. -/
noncomputable def infectionTime (ξ : Transmission) : List ℕ → Option ℝ
  | [] => some 0
  | j :: v => (infectionTime ξ v).bind fun b =>
      if j < (ξ v).1 then some (b + (ξ v).2 j) else none

/-- Vertices infected by time `t`, including the founder when `t ≥ 0`. -/
def casesBy (ξ : Transmission) (t : ℝ) : Set (List ℕ) :=
  {v | ∃ b, infectionTime ξ v = some b ∧ b ≤ t}

/-- Single-founder cumulative cases, extended by zero before time zero.
`ncard` is zero for an infinite set; finite-time finiteness is part of the wanted conclusion. -/
noncomputable def cumulative (ξ : Transmission) (t : ℝ) : ℕ :=
  if t < 0 then 0 else (casesBy ξ t).ncard

/-- Vertices of the whole forest infected by calendar time `t`. -/
def forestCasesBy (n : ℕ) (ξ : Fin n → Transmission) (T : Fin n → ℝ) (t : ℝ) :
    Set (Fin n × List ℕ) :=
  {p | ∃ b, infectionTime (ξ p.1) p.2 = some b ∧ T p.1 + b ≤ t}

/-- Combined cumulative incidence counted directly in the forest.
As for `cumulative`, the infinite-set value is zero. -/
noncomputable def forestCumulative (n : ℕ) (ξ : Fin n → Transmission)
    (T : Fin n → ℝ) (t : ℝ) : ℕ :=
  (forestCasesBy n ξ T t).ncard

/-- Genealogical extinction: the forest has finitely many cases in total.
This includes every founder and ignores calendar introduction times. -/
def forestExtinct (n : ℕ) (ξ : Fin n → Transmission) : Prop :=
  {p : Fin n × List ℕ | ∃ b, infectionTime (ξ p.1) p.2 = some b}.Finite

/-! ### Genealogy: existence and infection times of vertices -/

/-- The marks for which vertex `v` belongs to the genealogy. -/
private def aliveSet : List ℕ → Set Transmission
  | [] => univ
  | j :: v => aliveSet v ∩ {x | j < (x v).1}

/-- The infection time of vertex `v`, meaningful when `v` belongs to the genealogy. -/
private def time (x : Transmission) : List ℕ → ℝ
  | [] => 0
  | j :: v => time x v + (x v).2 j

private lemma infectionTime_eq_some (x : Transmission) (v : List ℕ) (b : ℝ) :
    infectionTime x v = some b ↔ x ∈ aliveSet v ∧ time x v = b := by
  induction v generalizing b with
  | nil => simp [infectionTime, aliveSet, time, eq_comm]
  | cons j v ih =>
    simp only [infectionTime, aliveSet, time, mem_inter_iff, mem_ofPred_eq]
    rcases h : infectionTime x v with _ | b0
    · have hx : x ∉ aliveSet v := fun hx => by simpa [h] using (ih (time x v)).2 ⟨hx, rfl⟩
      simp [hx]
    · obtain ⟨hx, rfl⟩ := (ih b0).1 h
      by_cases hj : j < (x v).1 <;> simp [hj, hx]

private lemma mem_casesBy (x : Transmission) (t : ℝ) (v : List ℕ) :
    v ∈ casesBy x t ↔ x ∈ aliveSet v ∧ time x v ≤ t := by
  simp only [casesBy, mem_ofPred_eq, infectionTime_eq_some]
  constructor
  · rintro ⟨b, ⟨h1, rfl⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, rfl⟩, h2⟩

private lemma exists_infectionTime_iff (x : Transmission) (v : List ℕ) :
    (∃ b, infectionTime x v = some b) ↔ x ∈ aliveSet v := by
  simp only [infectionTime_eq_some]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

private lemma measurableSet_aliveSet (v : List ℕ) : MeasurableSet (aliveSet v) := by
  induction v with
  | nil => exact MeasurableSet.univ
  | cons j v ih =>
    exact ih.inter ((measurable_fst.comp (measurable_pi_apply v)) (.of_discrete (s := {m | j < m})))

private lemma measurable_time (v : List ℕ) : Measurable fun x : Transmission => time x v := by
  induction v with
  | nil => exact measurable_const
  | cons j v ih =>
    exact ih.add ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply v)))

/-! ### Measurability of counts -/

private lemma measurableSet_eq_finset {α β : Type*} [MeasurableSpace α] [Countable β]
    {S : α → Set β} (hS : ∀ b, MeasurableSet {a | b ∈ S a}) (s : Finset β) :
    MeasurableSet {a | S a = ↑s} := by
  have he : {a | S a = ↑s} = ⋂ b, {a | b ∈ S a ↔ b ∈ s} := by
    ext a
    simp [Set.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun b => ?_
  by_cases hb : b ∈ s
  · simpa [hb] using hS b
  · simp only [hb, iff_false]
    exact (hS b).compl

private lemma measurable_ncard {α β : Type*} [MeasurableSpace α] [Countable β]
    {S : α → Set β} (hS : ∀ b, MeasurableSet {a | b ∈ S a}) :
    Measurable fun a => (S a).ncard := by
  refine measurable_to_countable' fun m => ?_
  have hfin : MeasurableSet {a | (S a).Finite} := by
    have he : {a | (S a).Finite} = ⋃ s : Finset β, {a | S a = ↑s} := by
      ext a
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨h.toFinset, h.coe_toFinset.symm⟩, fun ⟨s, hs⟩ => hs ▸ s.finite_toSet⟩
    rw [he]
    exact MeasurableSet.iUnion fun s => measurableSet_eq_finset hS s
  have he : (fun a => (S a).ncard) ⁻¹' {m} =
      (⋃ s : Finset β, ⋃ (_ : s.card = m), {a | S a = ↑s}) ∪
        ({a | (S a).Finite}ᶜ ∩ {_a | m = 0}) := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_ofPred_eq,
      mem_inter_iff, mem_compl_iff]
    constructor
    · intro h
      by_cases hf : (S a).Finite
      · exact Or.inl ⟨hf.toFinset, by rw [← h, ncard_eq_toFinset_card _ hf],
          hf.coe_toFinset.symm⟩
      · exact Or.inr ⟨hf, by rw [← h, Set.Infinite.ncard hf]⟩
    · rintro (⟨s, hs, he⟩ | ⟨hf, rfl⟩)
      · rw [he, ncard_coe_finset, hs]
      · exact Set.Infinite.ncard hf
  rw [he]
  refine (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_finset hS s).union (hfin.compl.inter ?_)
  by_cases hm : m = 0 <;> simp [hm]

private lemma measurable_cumulative_uncurry :
    Measurable fun p : Transmission × ℝ => cumulative p.1 p.2 := by
  unfold cumulative
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const ?_
  refine measurable_ncard (S := fun p : Transmission × ℝ => casesBy p.1 p.2) fun v => ?_
  simp only [mem_casesBy]
  rw [Set.ofPred_and]
  exact (measurable_fst (measurableSet_aliveSet v)).inter
    (measurableSet_le ((measurable_time v).comp measurable_fst) measurable_snd)

private lemma measurable_cumulative : Measurable cumulative :=
  Measurable.of_eval fun _ =>
    measurable_cumulative_uncurry.comp (measurable_id.prodMk measurable_const)

/-! ### Subtrees of the children of the founder -/

/-- The marks of the subtree rooted at child `j` of the founder. -/
private def shift (j : ℕ) (x : Transmission) : Transmission := fun w => x (w ++ [j])

private lemma shift_apply (j : ℕ) (x : Transmission) (w : List ℕ) :
    shift j x w = x (w ++ [j]) := rfl

private lemma measurable_shift (j : ℕ) : Measurable (shift j) :=
  Measurable.of_eval fun w => measurable_pi_apply (w ++ [j])

private lemma aliveSet_append (x : Transmission) (j : ℕ) (w : List ℕ) :
    (x ∈ aliveSet (w ++ [j]) ↔ j < (x []).1 ∧ shift j x ∈ aliveSet w) ∧
      time x (w ++ [j]) = (x []).2 j + time (shift j x) w := by
  induction w with
  | nil => simp [aliveSet, time]
  | cons i w ih =>
    simp only [List.cons_append, aliveSet, time, mem_inter_iff, mem_ofPred_eq, ih.1, ih.2,
      shift_apply]
    constructor
    · tauto
    · ring

private lemma exists_length_lt {s : Set (List ℕ)} (hs : s.Finite) :
    ∃ g, ∀ v ∈ s, v.length < g := by
  obtain ⟨b, hb⟩ := (hs.image List.length).bddAbove
  exact ⟨b + 1, fun v hv => Nat.lt_succ_of_le (hb (mem_image_of_mem _ hv))⟩

/-! ### Extinction of a single tree -/

/-- No vertex of generation `g` or later belongs to the genealogy. -/
private def extinctBy (g : ℕ) : Set Transmission :=
  {x | ∀ v, x ∈ aliveSet v → v.length < g}

private lemma mem_extinctBy_succ (g : ℕ) (x : Transmission) :
    x ∈ extinctBy (g + 1) ↔ ∀ j < (x []).1, shift j x ∈ extinctBy g := by
  constructor
  · intro h j hj w hw
    have := h (w ++ [j]) ((aliveSet_append x j w).1.2 ⟨hj, hw⟩)
    simpa using this
  · intro h v hv
    rcases List.eq_nil_or_concat v with rfl | ⟨w, j, rfl⟩
    · simp
    · rw [List.concat_eq_append] at hv ⊢
      obtain ⟨hj, hw⟩ := (aliveSet_append x j w).1.1 hv
      simpa using h j hj w hw

private lemma measurableSet_extinctBy (g : ℕ) : MeasurableSet (extinctBy g) := by
  have he : extinctBy g = ⋂ v : List ℕ, {x | x ∈ aliveSet v → v.length < g} := by
    ext
    simp [extinctBy]
  rw [he]
  refine MeasurableSet.iInter fun v => ?_
  by_cases hv : v.length < g
  · simp [hv]
  · simp only [hv, imp_false]
    exact (measurableSet_aliveSet v).compl

private lemma extinctBy_mono : Monotone extinctBy :=
  fun _ _ hgh _ hx v hv => (hx v hv).trans_le hgh

private lemma finite_alive_iff (x : Transmission) :
    {v | x ∈ aliveSet v}.Finite ↔ ∃ g, x ∈ extinctBy g := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_length_lt h
    exact ⟨g, fun v hv => hg v hv⟩
  · rintro ⟨g, hg⟩
    have hlev : ∀ d, {v | x ∈ aliveSet v ∧ v.length = d}.Finite := by
      intro d
      induction d with
      | zero =>
        refine (finite_singleton []).subset fun v hv => ?_
        simpa using hv.2
      | succ d ih =>
        refine (ih.biUnion fun w _ => (finite_lt_nat (x w).1).image fun j => j :: w).subset ?_
        rintro (_ | ⟨j, w⟩) ⟨hv, hl⟩
        · simp at hl
        · simp only [aliveSet, mem_inter_iff, mem_ofPred_eq] at hv
          simp only [List.length_cons, add_left_inj] at hl
          exact mem_biUnion ⟨hv.1, hl⟩ ⟨j, hv.2, rfl⟩
    refine ((finite_lt_nat g).biUnion fun d _ => hlev d).subset fun v hv => ?_
    exact mem_biUnion (hg v hv) ⟨hv, rfl⟩

/-! ### Independence of the founder's mark and the sequence of potential subtrees -/

section Branching

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]

private lemma map_shifts :
    (Measure.infinitePi fun _ : List ℕ => m).map (fun x : List ℕ → X => fun j w => x (w ++ [j])) =
      Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => m := by
  have hinj : Function.Injective fun p : ℕ × List ℕ => p.2 ++ [p.1] := by
    rintro ⟨j, w⟩ ⟨j', w'⟩ h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp_all
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ => m) hinj
  have h2 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => m)
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma indepFun_root_shifts :
    IndepFun (fun x : List ℕ → X => x []) (fun x j w => x (w ++ [j]))
      (Measure.infinitePi fun _ : List ℕ => m) := by
  have h := (iIndepFun_infinitePi (P := fun _ : List ℕ => m) (X := fun _ => id)
    (fun _ => measurable_id)).indepFun_set {[]} {v | v ≠ []}
    (by simp) (fun i => measurable_pi_apply i)
  exact h.comp (φ := fun y : ({[]} : Set (List ℕ)) → X => y ⟨[], rfl⟩)
    (ψ := fun (y : {v : List ℕ | v ≠ []} → X) (j : ℕ) (w : List ℕ) => y ⟨w ++ [j], by simp⟩)
    (measurable_pi_apply _) (by fun_prop)

private lemma map_root_shifts :
    (Measure.infinitePi fun _ : List ℕ => m).map (fun x => (x [], fun j w => x (w ++ [j]))) =
      m.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => m) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable
    (Measurable.of_eval fun j => Measurable.of_eval fun w =>
      measurable_pi_apply (w ++ [j])).aemeasurable).1
    (indepFun_root_shifts m), Measure.infinitePi_map_eval, map_shifts]

end Branching

/-! ### The extinction probability of one tree -/

section Law

variable {R k : ℝ} {G : Measure ℝ}

private lemma isProb_nb (hR : 0 ≤ R) (hk : 0 < k) : IsProbabilityMeasure (nbOffspring R k) :=
  isProbabilityMeasure_nbOffspring hk hR

private lemma isProb_mark (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G] :
    IsProbabilityMeasure ((nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)) := by
  have := isProb_nb hR hk
  infer_instance

private lemma isProb_law (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (transmissionLaw R k G) := by
  have := isProb_mark (G := G) hR hk
  unfold transmissionLaw
  infer_instance

private lemma map_root_shifts_law (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G] :
    (transmissionLaw R k G).map (fun x => (x [], fun j => shift j x)) =
      ((nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)).prod
        (Measure.infinitePi fun _ : ℕ => transmissionLaw R k G) := by
  have := isProb_mark (G := G) hR hk
  exact map_root_shifts _

private lemma measure_extinctBy (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G] (g : ℕ) :
    transmissionLaw R k G (extinctBy g) =
      ENNReal.ofReal ((pgf id (nbOffspring R k))^[g] 0) := by
  have := isProb_nb hR hk
  have := isProb_mark (G := G) hR hk
  have := isProb_law (G := G) hR hk
  induction g with
  | zero =>
    have he : extinctBy 0 = ∅ := by
      ext x
      simp only [extinctBy, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨[], trivial, by simp⟩
    simp [he]
  | succ g ih =>
    set μ := transmissionLaw R k G
    set B : Set ((ℕ × (ℕ → ℝ)) × (ℕ → Transmission)) :=
      {p | ∀ j, j < p.1.1 → p.2 j ∈ extinctBy g} with hB
    have hBm : MeasurableSet B := by
      rw [hB, ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      have h1 : MeasurableSet {p : (ℕ × (ℕ → ℝ)) × (ℕ → Transmission) | j < p.1.1} :=
        (measurable_fst.comp measurable_fst) (.of_discrete (s := {m | j < m}))
      have h2 : MeasurableSet {p : (ℕ × (ℕ → ℝ)) × (ℕ → Transmission) | p.2 j ∈ extinctBy g} :=
        ((measurable_pi_apply j).comp measurable_snd) (measurableSet_extinctBy g)
      convert h1.compl.union h2 using 1
      ext p
      simp [imp_iff_not_or]
    have hpre : extinctBy (g + 1) = (fun x => (x [], fun j => shift j x)) ⁻¹' B := by
      ext x
      exact mem_extinctBy_succ g x
    have hΦ : Measurable fun x : Transmission => (x [], fun j => shift j x) :=
      (measurable_pi_apply []).prodMk (Measurable.of_eval fun j => measurable_shift j)
    have hslice (a : ℕ × (ℕ → ℝ)) : Prod.mk a ⁻¹' B =
        Set.pi (Finset.range a.1 : Set ℕ) fun _ => extinctBy g := by
      ext y
      simp [hB]
    rw [hpre, ← Measure.map_apply hΦ hBm, map_root_shifts_law hR hk,
      Measure.prod_apply hBm]
    have hinner (a : ℕ × (ℕ → ℝ)) :
        (Measure.infinitePi fun _ : ℕ => μ) (Prod.mk a ⁻¹' B) = μ (extinctBy g) ^ a.1 := by
      rw [hslice, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun _ _ => measurableSet_extinctBy g),
        Finset.prod_const, Finset.card_range]
    refine (lintegral_congr fun a => hinner a).trans ?_
    rw [ih]
    have hp := iterate_pgf_mem_Icc (nbOffspring R k) g (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [(measurePreserving_fst (μ := nbOffspring R k)
      (ν := Measure.infinitePi fun _ : ℕ => G)).lintegral_comp
      (f := fun j => ENNReal.ofReal ((pgf id (nbOffspring R k))^[g] 0) ^ j) measurable_from_nat]
    simp_rw [← ENNReal.ofReal_pow hp.1]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_pow_of_abs_le_one (μ := nbOffspring R k) (X := fun j : ℕ => j) measurable_id'
        (by rw [abs_of_nonneg hp.1]; exact hp.2))
      (ae_of_all _ fun j => pow_nonneg hp.1 j), Function.iterate_succ_apply']
    rfl

private lemma measure_finite_alive (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G] :
    transmissionLaw R k G {x | {v | x ∈ aliveSet v}.Finite} =
      ENNReal.ofReal (extinctionProb (nbOffspring R k)) := by
  have := isProb_nb hR hk
  have he : {x | {v | x ∈ aliveSet v}.Finite} = ⋃ g, extinctBy g := by
    ext x
    simp [finite_alive_iff]
  rw [he]
  refine tendsto_nhds_unique
    (tendsto_measure_iUnion_atTop (μ := transmissionLaw R k G) extinctBy_mono) ?_
  have ht := (ENNReal.tendsto_ofReal (tendsto_law_real_zero (nbOffspring R k)))
  simp_rw [law_real_zero] at ht
  convert ht using 1
  ext g
  exact measure_extinctBy (G := G) hR hk g

private lemma extinctionProb_nonneg (hR : 0 ≤ R) (hk : 0 < k) :
    0 ≤ extinctionProb (nbOffspring R k) := by
  have := isProb_nb hR hk
  exact (isLeast_extinctionProb (nbOffspring R k)).1.1.1

/-! ### Finiteness at finite times -/

/-- Discounted size `∑ exp (-θ τᵥ)` of the first `g` generations. -/
private noncomputable def weight (θ : ℝ) : ℕ → Transmission → ℝ≥0∞
  | 0 => fun _ => 0
  | g + 1 => fun x => 1 + ∑ j ∈ Finset.range (x []).1,
      ENNReal.ofReal (Real.exp (-(θ * (x []).2 j))) * weight θ g (shift j x)

private lemma measurable_discount (θ : ℝ) (j : ℕ) :
    Measurable fun a : ℕ × (ℕ → ℝ) => ENNReal.ofReal (Real.exp (-(θ * a.2 j))) := by
  fun_prop

private lemma measurable_weight (θ : ℝ) (g : ℕ) : Measurable (weight θ g) := by
  induction g with
  | zero => exact measurable_const
  | succ g ih =>
    have h : Measurable fun p : Transmission × ℕ => ∑ j ∈ Finset.range p.2,
        ENNReal.ofReal (Real.exp (-(θ * (p.1 []).2 j))) * weight θ g (shift j p.1) := by
      refine measurable_from_prod_countable_left fun m => ?_
      change Measurable fun x : Transmission => ∑ j ∈ Finset.range m,
        ENNReal.ofReal (Real.exp (-(θ * (x []).2 j))) * weight θ g (shift j x)
      exact Finset.measurable_sum (Finset.range m) fun j _ =>
        ((measurable_discount θ j).comp (measurable_pi_apply [])).mul
          (ih.comp (measurable_shift j))
    exact measurable_const.add
      (h.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply []))))

private lemma weight_mono (θ : ℝ) (g : ℕ) (x : Transmission) :
    weight θ g x ≤ weight θ (g + 1) x := by
  induction g generalizing x with
  | zero => exact bot_le
  | succ g ih =>
    simp only [weight]
    gcongr with j _
    exact ih _

private lemma toENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) :=
  map_sum ENat.toENNRealRingHom f s

private lemma encard_le_weight {θ : ℝ} (hθ : 0 ≤ θ) (g : ℕ) (x : Transmission) (t : ℝ) :
    (({v | v ∈ casesBy x t ∧ v.length < g}.encard : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (θ * t)) * weight θ g x := by
  induction g generalizing x t with
  | zero => simp
  | succ g ih =>
    have hsub : {v | v ∈ casesBy x t ∧ v.length < g + 1} ⊆
        {v | v = [] ∧ 0 ≤ t} ∪ ⋃ j ∈ Finset.range (x []).1, (fun w => w ++ [j]) ''
          {w | w ∈ casesBy (shift j x) (t - (x []).2 j) ∧ w.length < g} := by
      rintro v ⟨hv, hl⟩
      rw [mem_casesBy] at hv
      rcases List.eq_nil_or_concat v with rfl | ⟨w, j, rfl⟩
      · exact Or.inl ⟨rfl, by simpa [time] using hv.2⟩
      · rw [List.concat_eq_append] at hv hl ⊢
        obtain ⟨hj, hw⟩ := (aliveSet_append x j w).1.1 hv.1
        have ht := hv.2
        rw [(aliveSet_append x j w).2] at ht
        refine Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, w, ⟨?_, ?_⟩, rfl⟩)
        · rw [mem_casesBy]
          exact ⟨hw, by linarith⟩
        · simpa using hl
    have hroot : (({v : List ℕ | v = [] ∧ 0 ≤ t}.encard : ℕ∞) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (θ * t)) := by
      by_cases ht : 0 ≤ t
      · have h1 : {v : List ℕ | v = [] ∧ 0 ≤ t} = {[]} := by
          ext v
          simp [ht]
        rw [h1, encard_singleton, ENat.toENNReal_one, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ ht))
      · have h1 : {v : List ℕ | v = [] ∧ 0 ≤ t} = ∅ := by
          ext v
          simp [ht]
        simp [h1]
    have hchild (j : ℕ) : ((((fun w => w ++ [j]) ''
        {w | w ∈ casesBy (shift j x) (t - (x []).2 j) ∧ w.length < g}).encard : ℕ∞) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (θ * t)) *
          (ENNReal.ofReal (Real.exp (-(θ * (x []).2 j))) * weight θ g (shift j x)) := by
      refine (ENat.toENNReal_mono (encard_image_le _ _)).trans
        ((ih (shift j x) _).trans (le_of_eq ?_))
      rw [show θ * (t - (x []).2 j) = θ * t + -(θ * (x []).2 j) by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    calc _ ≤ (({v : List ℕ | v = [] ∧ 0 ≤ t}.encard : ℕ∞) : ℝ≥0∞) +
          ∑ j ∈ Finset.range (x []).1, ((((fun w => w ++ [j]) ''
            {w | w ∈ casesBy (shift j x) (t - (x []).2 j) ∧ w.length < g}).encard : ℕ∞) :
              ℝ≥0∞) := by
          rw [← toENNReal_sum, ← ENat.toENNReal_add]
          exact ENat.toENNReal_mono ((encard_le_encard hsub).trans ((encard_union_le _ _).trans
            (add_le_add le_rfl (Finset.set_encard_biUnion_le _ _))))
      _ ≤ ENNReal.ofReal (Real.exp (θ * t)) + ∑ j ∈ Finset.range (x []).1,
          ENNReal.ofReal (Real.exp (θ * t)) *
            (ENNReal.ofReal (Real.exp (-(θ * (x []).2 j))) * weight θ g (shift j x)) :=
          add_le_add hroot (Finset.sum_le_sum fun j _ => hchild j)
      _ = _ := by rw [weight, mul_add, mul_one, Finset.mul_sum]

private lemma finite_casesBy_of_weight {θ : ℝ} (hθ : 0 ≤ θ) {x : Transmission}
    (hx : ⨆ g, weight θ g x ≠ ⊤) (t : ℝ) : (casesBy x t).Finite := by
  by_contra hinf
  have hB : ENNReal.ofReal (Real.exp (θ * t)) * ⨆ g, weight θ g x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hB
  obtain ⟨s, hs, hsf, hsN⟩ := Set.Infinite.exists_subset_ncard_eq hinf N
  obtain ⟨g, hg⟩ := exists_length_lt hsf
  have h1 : s ⊆ {v | v ∈ casesBy x t ∧ v.length < g} := fun v hv => ⟨hs hv, hg v hv⟩
  have h2 : ((s.encard : ℕ∞) : ℝ≥0∞) = N := by
    rw [← hsf.cast_ncard_eq, hsN, ENat.toENNReal_coe]
  have h3 := (ENat.toENNReal_mono (encard_le_encard h1)).trans (encard_le_weight hθ g x t)
  rw [h2] at h3
  have h4 : ENNReal.ofReal (Real.exp (θ * t)) * weight θ g x ≤
      ENNReal.ofReal (Real.exp (θ * t)) * ⨆ g, weight θ g x := by
    gcongr
    exact le_iSup (fun g => weight θ g x) g
  exact absurd (h3.trans h4) (not_le.2 hN)

private lemma time_nonneg {x : Transmission} (hx : ∀ w j, 0 < (x w).2 j) (v : List ℕ) :
    0 ≤ time x v := by
  induction v with
  | nil => exact le_rfl
  | cons j v ih =>
    simp only [time]
    linarith [hx v j]

private lemma casesBy_eq_empty {x : Transmission} (hx : ∀ w j, 0 < (x w).2 j) {t : ℝ}
    (ht : t < 0) : casesBy x t = ∅ := by
  ext v
  simp only [mem_casesBy, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun _ => ht.trans_le (time_nonneg hx v)

private lemma cumulative_zero {x : Transmission} (hx : ∀ w j, 0 < (x w).2 j) :
    cumulative x 0 = 1 := by
  have he : casesBy x 0 = {[]} := by
    ext v
    rw [mem_casesBy, mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      cases v with
      | nil => rfl
      | cons j w =>
        simp only [time] at h
        linarith [time_nonneg hx w, hx w j]
    · rintro rfl
      exact ⟨mem_univ _, le_rfl⟩
  simp [cumulative, he]

private lemma lintegral_nbOffspring (hR : 0 ≤ R) (hk : 0 < k) :
    ∫⁻ j, (j : ℝ≥0∞) ∂nbOffspring R k = ENNReal.ofReal R := by
  have h := integrable_and_integral_negBinomialMeasure_of_hasSum hk hR
    (fun j => Nat.cast_nonneg j) (hasSum_mul_negBinomialReal hk hR)
  have h2 := ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun j => Nat.cast_nonneg j)
  rw [h.2] at h2
  rw [nbOffspring, h2]
  simp_rw [ENNReal.ofReal_natCast]

private lemma lintegral_sum_discount (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G]
    (θ : ℝ) :
    ∫⁻ a, ∑ j ∈ Finset.range a.1, ENNReal.ofReal (Real.exp (-(θ * a.2 j)))
        ∂((nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)) =
      ENNReal.ofReal R * ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G := by
  have hm : Measurable fun a : ℕ × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range a.1, ENNReal.ofReal (Real.exp (-(θ * a.2 j))) := by
    refine measurable_from_prod_countable_right fun m => ?_
    change Measurable fun d : ℕ → ℝ => ∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (-(θ * d j)))
    exact Finset.measurable_sum (Finset.range m) fun j _ => by fun_prop
  rw [lintegral_prod _ hm.aemeasurable]
  have hin (m : ℕ) : ∫⁻ d, ∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (-(θ * d j)))
      ∂(Measure.infinitePi fun _ : ℕ => G) =
        m * ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G := by
    rw [lintegral_finsetSum _ fun j _ => by fun_prop]
    have hj (j : ℕ) : ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d j)))
        ∂(Measure.infinitePi fun _ : ℕ => G) =
          ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => G) j).lintegral_comp
        (f := fun d => ENNReal.ofReal (Real.exp (-(θ * d)))) (by fun_prop)
    simp_rw [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (lintegral_congr fun m : ℕ => hin m).trans ?_
  rw [lintegral_mul_const _ measurable_from_nat, lintegral_nbOffspring hR hk]

private lemma lintegral_weight_succ (hR : 0 ≤ R) (hk : 0 < k) [IsProbabilityMeasure G]
    (θ : ℝ) (g : ℕ) :
    ∫⁻ x, weight θ (g + 1) x ∂transmissionLaw R k G =
      1 + (ENNReal.ofReal R * ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G) *
        ∫⁻ x, weight θ g x ∂transmissionLaw R k G := by
  have := isProb_mark (G := G) hR hk
  have := isProb_law (G := G) hR hk
  rw [← lintegral_sum_discount hR hk θ]
  set μ := transmissionLaw R k G
  set F : (ℕ × (ℕ → ℝ)) × (ℕ → Transmission) → ℝ≥0∞ := fun p =>
    1 + ∑ j ∈ Finset.range p.1.1,
      ENNReal.ofReal (Real.exp (-(θ * p.1.2 j))) * weight θ g (p.2 j) with hF
  have hFm : Measurable F := by
    have h : Measurable fun p : ((ℕ × (ℕ → ℝ)) × (ℕ → Transmission)) × ℕ =>
        ∑ j ∈ Finset.range p.2, ENNReal.ofReal (Real.exp (-(θ * p.1.1.2 j))) *
          weight θ g (p.1.2 j) := by
      refine measurable_from_prod_countable_left fun m => ?_
      change Measurable fun p : (ℕ × (ℕ → ℝ)) × (ℕ → Transmission) =>
        ∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (-(θ * p.1.2 j))) * weight θ g (p.2 j)
      exact Finset.measurable_sum (Finset.range m) fun j _ =>
        ((measurable_discount θ j).comp measurable_fst).mul
          ((measurable_weight θ g).comp ((measurable_pi_apply j).comp measurable_snd))
    exact measurable_const.add
      (h.comp (measurable_id.prodMk (measurable_fst.comp (measurable_fst.comp measurable_id))))
  have hΦ : Measurable fun x : Transmission => (x [], fun j => shift j x) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun j => measurable_shift j)
  have h1 : ∫⁻ x, weight θ (g + 1) x ∂μ = ∫⁻ x, F (x [], fun j => shift j x) ∂μ := rfl
  rw [h1, ← lintegral_map hFm hΦ, map_root_shifts_law hR hk, lintegral_prod _ hFm.aemeasurable]
  have hinner (a : ℕ × (ℕ → ℝ)) : ∫⁻ y, F (a, y) ∂(Measure.infinitePi fun _ : ℕ => μ) =
      1 + (∑ j ∈ Finset.range a.1, ENNReal.ofReal (Real.exp (-(θ * a.2 j)))) *
        ∫⁻ x, weight θ g x ∂μ := by
    simp only [hF]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _
        (f := fun j (y : ℕ → Transmission) =>
          ENNReal.ofReal (Real.exp (-(θ * a.2 j))) * weight θ g (y j))
        fun j _ => ((measurable_weight θ g).comp (measurable_pi_apply j)).const_mul _,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_const_mul _ (f := fun y : ℕ → Transmission => weight θ g (y j))
      ((measurable_weight θ g).comp (measurable_pi_apply j))]
    congr 1
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).lintegral_comp
      (measurable_weight θ g)
  refine (lintegral_congr fun a => hinner a).trans ?_
  have hS : Measurable fun a : ℕ × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range a.1, ENNReal.ofReal (Real.exp (-(θ * a.2 j))) := by
    refine measurable_from_prod_countable_right fun m => ?_
    change Measurable fun d : ℕ → ℝ => ∑ j ∈ Finset.range m, ENNReal.ofReal (Real.exp (-(θ * d j)))
    exact Finset.measurable_sum (Finset.range m) fun j _ => by fun_prop
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_mul_const _ hS]

private lemma exists_theta (hG : ∀ᵐ d ∂G, 0 < d) [IsProbabilityMeasure G] :
    ∃ θ : ℝ, 0 ≤ θ ∧ ENNReal.ofReal R * ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G < 1 := by
  have ht : Filter.Tendsto (fun n : ℕ => ∫⁻ d, ENNReal.ofReal (Real.exp (-((n : ℝ) * d))) ∂G)
      Filter.atTop (nhds 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := G) (fun _ => (1 : ℝ≥0∞))
      (F := fun (n : ℕ) d => ENNReal.ofReal (Real.exp (-((n : ℝ) * d)))) (f := fun _ => 0)
      (fun n => by fun_prop)
      (fun n => by
        filter_upwards [hG] with d hd
        exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
          (neg_nonpos.2 (mul_nonneg n.cast_nonneg hd.le))))
      (by simp)
      (by
        filter_upwards [hG] with d hd
        have h1 : Filter.Tendsto (fun n : ℕ => -((n : ℝ) * d)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
        simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1))
    simpa using h
  have hpos : (0 : ℝ≥0∞) < (ENNReal.ofReal R + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  calc ENNReal.ofReal R * ∫⁻ d, ENNReal.ofReal (Real.exp (-((n : ℝ) * d))) ∂G
      ≤ ENNReal.ofReal R * (ENNReal.ofReal R + 1)⁻¹ := by gcongr
    _ < 1 := by
      rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
      exact ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero

private lemma ae_good (hR : 0 ≤ R) (hk : 0 < k) (hG : ∀ᵐ d ∂G, 0 < d)
    [IsProbabilityMeasure G] :
    ∀ᵐ x ∂transmissionLaw R k G, (∀ w j, 0 < (x w).2 j) ∧ ∀ t, (casesBy x t).Finite := by
  have := isProb_mark (G := G) hR hk
  have := isProb_nb hR hk
  obtain ⟨θ, hθ, hr⟩ := exists_theta (R := R) hG
  set r := ENNReal.ofReal R * ∫⁻ d, ENNReal.ofReal (Real.exp (-(θ * d))) ∂G with hr_def
  have hbound (g : ℕ) :
      ∫⁻ x, weight θ g x ∂transmissionLaw R k G ≤ ∑ i ∈ Finset.range g, r ^ i := by
    induction g with
    | zero => simp [weight]
    | succ g ih =>
      rw [lintegral_weight_succ hR hk θ g, ← hr_def]
      calc 1 + r * ∫⁻ x, weight θ g x ∂transmissionLaw R k G
          ≤ 1 + r * ∑ i ∈ Finset.range g, r ^ i := by gcongr
        _ = ∑ i ∈ Finset.range (g + 1), r ^ i := by
          rw [Finset.mul_sum, Finset.sum_range_succ', pow_zero, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
  have hgeo : ∑' i, r ^ i ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
  have hsup : ∫⁻ x, ⨆ g, weight θ g x ∂transmissionLaw R k G ≠ ⊤ := by
    rw [lintegral_iSup (fun g => measurable_weight θ g)
      (monotone_nat_of_le_succ fun g x => weight_mono θ g x)]
    exact ne_top_of_le_ne_top hgeo (iSup_le fun g => (hbound g).trans (sum_le_tsum _))
  have hpos : ∀ᵐ x ∂transmissionLaw R k G, ∀ w j, 0 < (x w).2 j := by
    rw [ae_all_iff]
    intro w
    rw [ae_all_iff]
    intro j
    have hmp : MeasurePreserving (fun x : Transmission => (x w).2 j) (transmissionLaw R k G) G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => G) j).comp
        (measurePreserving_snd.comp (measurePreserving_eval_infinitePi
          (fun _ : List ℕ => (nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)) w))
    exact ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG)
  filter_upwards [hpos, ae_lt_top (Measurable.iSup fun g => measurable_weight θ g) hsup]
    with x h1 h2
  exact ⟨h1, finite_casesBy_of_weight hθ h2.ne⟩

/-! ### Total direct offspring of several founders -/

private lemma nbReal_scale {a : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (hk : 0 < k) (j : ℕ) :
    negBinomialReal (a * k) (a * R) j = negBinomialPMF (a * k) (k / (k + R)) j := by
  rw [negBinomialReal_eq_negBinomialPMF (mul_pos ha hk) (mul_nonneg ha.le hR), ← mul_add,
    mul_div_mul_left _ _ ha.ne']

private lemma conv_nbOffspring (hR : 0 ≤ R) (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nbOffspring (a * R) (a * k) ∗ nbOffspring (b * R) (b * k) =
      nbOffspring ((a + b) * R) ((a + b) * k) := by
  have hA := negBinomialReal_nonneg (mul_pos ha hk) (mul_nonneg ha.le hR)
  have hB := negBinomialReal_nonneg (mul_pos hb hk) (mul_nonneg hb.le hR)
  rw [Measure.ext_iff_singleton]
  intro m
  rw [Measure.conv, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  have hpre : (fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {m} = ↑(Finset.antidiagonal m) := by
    ext p
    simp
  rw [hpre, ← sum_measure_singleton, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [nbOffspring, negBinomialMeasure_singleton]
  rw [show (∑ x ∈ Finset.range (m + 1), ENNReal.ofReal (negBinomialReal (a * k) (a * R) x) *
      ENNReal.ofReal (negBinomialReal (b * k) (b * R) (m - x))) =
      ENNReal.ofReal (∑ x ∈ Finset.range (m + 1), negBinomialReal (a * k) (a * R) x *
        negBinomialReal (b * k) (b * R) (m - x)) from by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hA x) (hB _))]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hA x)).symm]
  congr 1
  simp_rw [nbReal_scale ha hR hk, nbReal_scale hb hR hk, nbReal_scale (add_pos ha hb) hR hk]
  rw [sum_negBinomialPMF_mul _ _ (div_pos hk (by linarith)), add_mul]

private lemma hasLaw_sum_offspring {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hR : 0 ≤ R) (hk : 0 < k) {ι : Type*} {Y : ι → Ω → ℕ}
    (hY : ∀ i, HasLaw (Y i) (nbOffspring R k) P) (hind : iIndepFun Y P) (s : Finset ι)
    (hs : s.Nonempty) :
    HasLaw (∑ i ∈ s, Y i) (nbOffspring ((s.card : ℝ) * R) ((s.card : ℝ) * k)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hY a
    · have hpos : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
      have := isProb_nb (mul_nonneg hpos.le hR) (mul_pos hpos hk)
      have := isProb_nb hR hk
      have h2 := (hind.indepFun_finsetSum_of_notMem₀ (fun i => (hY i).aemeasurable) ha).hasLaw_add
        (ih hne) (hY a)
      have h3 := conv_nbOffspring hR hk hpos one_pos
      simp only [one_mul] at h3
      rw [h3] at h2
      rw [add_comm, Nat.cast_add_one]
      exact h2

/-! ### Forests -/

private lemma forestCasesBy_eq {n : ℕ} (x : Fin n → Transmission) (T : Fin n → ℝ) (t : ℝ) :
    forestCasesBy n x T t = ⋃ i, (fun v => (i, v)) '' casesBy (x i) (t - T i) := by
  ext ⟨i, v⟩
  simp only [forestCasesBy, casesBy, mem_ofPred_eq, mem_iUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, hle⟩
    exact ⟨i, v, ⟨b, hb, by linarith⟩, rfl, rfl⟩
  · rintro ⟨i', v', ⟨b, hb, hle⟩, rfl, rfl⟩
    exact ⟨b, hb, by linarith⟩

private lemma forestCumulative_eq {n : ℕ} {x : Fin n → Transmission} (T : Fin n → ℝ)
    (h : ∀ i, (∀ w j, 0 < (x i w).2 j) ∧ ∀ t, (casesBy (x i) t).Finite) (t : ℝ) :
    forestCumulative n x T t = ∑ i, cumulative (x i) (t - T i) := by
  rw [forestCumulative, forestCasesBy_eq, ncard_iUnion_of_finite (fun i => ((h i).2 _).image _),
    finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ncard_image_of_injective _ (Prod.mk_right_injective i), cumulative]
    split_ifs with ht
    · rw [casesBy_eq_empty (h i).1 ht, ncard_empty]
    · rfl
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    exact hij (congrArg Prod.fst hw).symm

private lemma forestExtinct_iff {n : ℕ} (x : Fin n → Transmission) :
    forestExtinct n x ↔ ∀ i, {v | x i ∈ aliveSet v}.Finite := by
  have he : {p : Fin n × List ℕ | ∃ b, infectionTime (x p.1) p.2 = some b} =
      ⋃ i, (fun v => (i, v)) '' {v | x i ∈ aliveSet v} := by
    ext ⟨i, v⟩
    simp only [exists_infectionTime_iff, mem_ofPred_eq, mem_iUnion, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨i, v, h, rfl, rfl⟩
    · rintro ⟨i', v', h, rfl, rfl⟩
      exact h
  rw [forestExtinct, he]
  constructor
  · intro h i
    exact (h.subset (subset_iUnion (fun i => (fun v => (i, v)) '' {v | x i ∈ aliveSet v}) i)
      ).of_finite_image (Prod.mk_right_injective i).injOn
  · intro h
    exact finite_iUnion fun i => (h i).image _

end Law

/-- **Superposition of single-index-case branching epidemics.** With no susceptible depletion,
each case has independent negative-binomial offspring with mean `R ≥ 0` and dispersion `k > 0`,
and independent generation intervals with any probability law concentrated on `(0, ∞)`.
The raw forest law `hξ` specifies these independent marks before any epidemic counts are formed.
Introduction dates may be dependent among themselves; `hTξ` makes their entire vector independent
of transmission.

The single-founder process includes its index case at zero and is zero at negative times.
Finite-time counts are almost surely finite, explicitly preventing the infinite-set convention
of `ncard` from affecting incidence. The whole subtree processes are independent copies of this
process and independent of the introduction dates. Jointly with those dates, the combined process
has the law of their time-shifted sum. The founders' total direct offspring has negative-binomial
mean `n * R` and dispersion `n * k`; for `n = 0` its law is `dirac 0`. Genealogical extinction has
probability `q ^ n`, where `q` is the least fixed point of `nbPgf R k` in `[0, 1]`.

The offspring and extinction prerequisites are `nbOffspring`, `pgf_nbOffspring`,
`ProbabilityTheory.sum_negBinomialPMF_mul`, and `isLeast_extinctionProb_nbOffspring`.

Source: J. Riou and C. L. Althaus, "Pattern of early human-to-human transmission of Wuhan 2019
novel coronavirus (2019-nCoV), December 2019 to January 2020", Eurosurveillance 25(4) (2020),
2000058, section "Simulating early outbreak trajectories",
https://doi.org/10.2807/1560-7917.ES.2020.25.4.2000058. -/
public theorem branching_epidemic_superposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R k : ℝ) (hR : 0 ≤ R) (hk : 0 < k)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG : ∀ᵐ d ∂G, 0 < d)
    (n : ℕ) (ξ : Ω → Fin n → Transmission) (T : Ω → Fin n → ℝ)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin n => transmissionLaw R k G) P)
    (hT : Measurable T) (hTξ : IndepFun T ξ P) :
    (∀ᵐ x ∂transmissionLaw R k G,
      cumulative x 0 = 1 ∧ ∀ t : ℝ, (casesBy x t).Finite) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, (forestCasesBy n (ξ ω) (T ω) t).Finite) ∧
    iIndepFun (fun i : Fin n => fun ω => cumulative (ξ ω i)) P ∧
    (∀ i : Fin n, HasLaw (fun ω => cumulative (ξ ω i))
      (Measure.map cumulative (transmissionLaw R k G)) P) ∧
    IndepFun T (fun ω i => cumulative (ξ ω i)) P ∧
    IdentDistrib (fun ω => (T ω, forestCumulative n (ξ ω) (T ω)))
      (fun ω => (T ω, fun t : ℝ => ∑ i : Fin n, cumulative (ξ ω i) (t - T ω i))) P P ∧
    HasLaw (fun ω => ∑ i : Fin n, (ξ ω i []).1)
      (if n = 0 then Measure.dirac 0 else nbOffspring ((n : ℝ) * R) ((n : ℝ) * k)) P ∧
    IsLeast {s : ℝ | s ∈ Icc 0 1 ∧ nbPgf R k s = s} (extinctionProb (nbOffspring R k)) ∧
    P.real {ω | forestExtinct n (ξ ω)} = (extinctionProb (nbOffspring R k)) ^ n
    := by
  have := isProb_nb hR hk
  have := isProb_mark (G := G) hR hk
  have := isProb_law (G := G) hR hk
  have hcomp (i : Fin n) : HasLaw (fun ω => ξ ω i) (transmissionLaw R k G) P :=
    (measurePreserving_eval (μ := fun _ : Fin n => transmissionLaw R k G) i).comp_hasLaw hξ
  have hind : iIndepFun (fun i ω => ξ ω i) P := (iIndepFun_iff_hasLaw_pi_pi hcomp).2 hξ
  have hgood := ae_good hR hk hG
  have hgoodP : ∀ᵐ ω ∂P, ∀ i,
      (∀ w j, 0 < (ξ ω i w).2 j) ∧ ∀ t, (casesBy (ξ ω i) t).Finite := by
    rw [ae_all_iff]
    intro i
    exact ae_of_ae_map (hcomp i).aemeasurable (by rw [(hcomp i).map_eq]; exact hgood)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with x hx
    exact ⟨cumulative_zero hx.1, hx.2⟩
  · filter_upwards [hgoodP] with ω hω t
    rw [forestCasesBy_eq]
    exact finite_iUnion fun i => ((hω i).2 _).image _
  · exact hind.comp (fun _ x => cumulative x) (fun _ => measurable_cumulative)
  · intro i
    exact (hasLaw_map measurable_cumulative.aemeasurable).comp (hcomp i)
  · exact hTξ.comp measurable_id
      (Measurable.of_eval fun i => measurable_cumulative.comp (measurable_pi_apply i))
  · have hΨ : Measurable fun p : (Fin n → Transmission) × (Fin n → ℝ) =>
        (p.2, fun t : ℝ => ∑ i : Fin n, cumulative (p.1 i) (t - p.2 i)) := by
      refine measurable_snd.prodMk (Measurable.of_eval fun t => ?_)
      refine Finset.measurable_sum _ fun i _ => ?_
      have hc : Measurable fun c : (Fin n → Transmission) × (Fin n → ℝ) =>
          ((c.1 i, t - c.2 i) : Transmission × ℝ) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          (measurable_const.sub ((measurable_pi_apply i).comp measurable_snd))
      exact measurable_cumulative_uncurry.comp hc
    have hg : AEMeasurable
        (fun ω => (T ω, fun t : ℝ => ∑ i : Fin n, cumulative (ξ ω i) (t - T ω i))) P :=
      hΨ.comp_aemeasurable (hξ.aemeasurable.prodMk hT.aemeasurable)
    have heq : (fun ω => (T ω, forestCumulative n (ξ ω) (T ω))) =ᵐ[P]
        (fun ω => (T ω, fun t : ℝ => ∑ i : Fin n, cumulative (ξ ω i) (t - T ω i))) := by
      filter_upwards [hgoodP] with ω hω
      ext t
      · rfl
      · exact forestCumulative_eq (T ω) hω t
    exact IdentDistrib.of_ae_eq (hg.congr heq.symm) heq
  · have hY (i : Fin n) : HasLaw (fun ω => (ξ ω i []).1) (nbOffspring R k) P :=
      (measurePreserving_fst.comp (measurePreserving_eval_infinitePi
        (fun _ : List ℕ => (nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)) [])
        ).comp_hasLaw (hcomp i)
    have hindY : iIndepFun (fun i ω => (ξ ω i []).1) P :=
      hind.comp (fun _ x => (x []).1) (fun _ => measurable_fst.comp (measurable_pi_apply []))
    split_ifs with hn
    · subst hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ => rfl)
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn))
      have h := hasLaw_sum_offspring hR hk hY hindY Finset.univ hne
      simp only [Finset.card_univ, Fintype.card_fin] at h
      convert h using 1
      ext ω
      simp [Finset.sum_apply]
  · exact isLeast_extinctionProb_nbOffspring hk hR
  · have hFm : MeasurableSet {x : Transmission | {v | x ∈ aliveSet v}.Finite} := by
      have he : {x : Transmission | {v | x ∈ aliveSet v}.Finite} = ⋃ g, extinctBy g := by
        ext x
        simp [finite_alive_iff]
      rw [he]
      exact MeasurableSet.iUnion measurableSet_extinctBy
    have hset : {ω | forestExtinct n (ξ ω)} = {ω | ξ ω ∈
        Set.pi univ fun _ => {x : Transmission | {v | x ∈ aliveSet v}.Finite}} := by
      ext ω
      simp only [mem_ofPred_eq, mem_pi, mem_univ, true_imp_iff]
      exact forestExtinct_iff (ξ ω)
    rw [hset, hξ.measureReal_eq (p := fun x => x ∈
      Set.pi univ fun _ => {x : Transmission | {v | x ∈ aliveSet v}.Finite})
      (MeasurableSet.univ_pi fun _ => hFm), measureReal_def]
    simp only [ofPred_mem_eq]
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp_rw [measure_finite_alive hR hk, ENNReal.toReal_ofReal (extinctionProb_nonneg hR hk)]
    simp

end WantedExt.Biology.SuperpositionWanted
