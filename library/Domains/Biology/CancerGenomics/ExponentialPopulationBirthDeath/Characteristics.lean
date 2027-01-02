/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.CompactBounds

/-!
# Sums of random characteristics on a binary tree

A contribution at one individual may depend on the entire subtree below it.
The recursion splits only the contribution of its descendants. No independence
of the root contribution and the two recursive terms is required.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t R : ℝ} {ω : Noise} {u : PMF ℕ} {χ : ℝ → Noise → ℝ}

/-- Regularity at every potential individual, including the root. -/
@[expose] public def Good (a ν : ℝ) (ω : Noise) : Prop := ∀ c, Regular a ν (subtree c ω)

/-- The subtree at the root is the original realization. -/
@[simp] public lemma subtree_nil (ω : Noise) : subtree [] ω = ω := by
  ext e : 1
  simp [subtree]

/-- Successive shifts concatenate the addresses in reverse order. -/
public lemma subtree_shift (ω : Noise) (c e : Individual) :
    subtree e (subtree c ω) = subtree (e ++ c) ω := by
  ext i : 1
  simp [subtree, List.append_assoc]

/-- Regularity at the root of a good tree. -/
public lemma Good.root (h : Good a ν ω) : Regular a ν ω := by
  simpa using h []

/-- Every potential subtree of a good tree is good. -/
public lemma Good.shift (h : Good a ν ω) (c : Individual) : Good a ν (subtree c ω) := by
  intro e
  rw [subtree_shift]
  exact h _

/-- For positive rates and binary offspring almost every tree is good. -/
public theorem ae_good (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) :
    ∀ᵐ ω ∂noiseLaw u, Good a ν ω :=
  ae_all_iff.mpr fun c ↦ (measurePreserving_subtree u c).quasiMeasurePreserving.ae
    (ae_regular ha hν hu)

/-- Jointly measurable nonnegative contributions bounded on regular trees by
one plus the number of root marks before death. -/
public structure IsToll (a ν : ℝ) (χ : ℝ → Noise → ℝ) : Prop where
  measurable : Measurable (Function.uncurry χ)
  nonneg : ∀ t ω, 0 ≤ χ t ω
  bound : ∀ t ω, Regular a ν ω → χ t ω ≤ capacity a ν ω

/-- The contribution of one potential individual at absolute time `t`. -/
@[expose] public noncomputable def term (a : ℝ) (χ : ℝ → Noise → ℝ)
    (t : ℝ) (ω : Noise) (c : Individual) : ℝ := by
  classical
  exact if IsBorn ω c ∧ birthTime a ω c ≤ t then
    χ (t - birthTime a ω c) (subtree c ω) else 0

/-- Sum of the characteristic over all births up to and including `t`. -/
@[expose] public noncomputable def total (a : ℝ) (χ : ℝ → Noise → ℝ) (t : ℝ) (ω : Noise) : ℝ :=
  ∑' c, term a χ t ω c

/-- Birth at a fixed address is a measurable event. -/
public lemma measurableSet_isBorn (c : Individual) : MeasurableSet {ω | IsBorn ω c} := by
  induction c with
  | nil => simp [IsBorn]
  | cons k c ih =>
    simp only [IsBorn, Set.ofPred_and]
    exact ih.inter (measurableSet_lt measurable_const (by unfold offspring; fun_prop))

/-- Joint measurability of the tree sum for an admissible contribution. -/
public theorem IsToll.measurable_total (h : IsToll a ν χ) :
    Measurable (Function.uncurry (total a χ)) := by
  refine Measurable.tsum (fun c ↦ ?_)
  have hm : Measurable (subtree c) := Measurable.of_eval fun i ↦ measurable_pi_apply (i ++ c)
  have hb : Measurable (fun x : ℝ × Noise ↦ birthTime a x.2 c) :=
    (measurable_birthTime a c).comp measurable_snd
  exact Measurable.ite (((measurableSet_isBorn c).preimage measurable_snd).inter
    (measurableSet_le hb measurable_fst))
    (h.measurable.comp ((measurable_fst.sub hb).prodMk (hm.comp measurable_snd))) measurable_const

/-- Any finite set containing all births through `t` suffices to evaluate the sum. -/
public theorem total_eq_sum (a t : ℝ) (χ : ℝ → Noise → ℝ) (ω : Noise) (s : Finset Individual)
    (hs : ∀ c, IsBorn ω c → birthTime a ω c ≤ t → c ∈ s) :
    total a χ t ω = ∑ c ∈ s, term a χ t ω c := by
  apply tsum_eq_sum
  intro c hc
  exact ite_eq_right (fun h ↦ hc (hs c h.1 h.2))

/-- Nonnegativity of a sum of admissible contributions. -/
public lemma IsToll.total_nonneg (h : IsToll a ν χ) (t : ℝ) (ω : Noise) : 0 ≤ total a χ t ω := by
  classical
  exact tsum_nonneg fun _ ↦ ite_nonneg (h.nonneg ..) le_rfl

/-- On a good tree the same envelope applies simultaneously to all times through
`R` and all admissible contributions. -/
public theorem IsToll.total_le (h : IsToll a ν χ) (hw : Good a ν ω) (ht : t ≤ R) :
    total a χ t ω ≤ envelope a ν R ω := by
  let s := (hw.root.births t).toFinset
  have hs (c) : c ∈ s ↔ IsBorn ω c ∧ birthTime a ω c ≤ t := Set.Finite.mem_toFinset _
  rw [total_eq_sum a t χ ω s (fun c hc hct ↦ (hs c).2 ⟨hc, hct⟩)]
  refine le_trans (Finset.sum_le_sum fun c hc ↦ ?_) (hw.root.bound R s fun c hc ↦
    ⟨((hs c).mp hc).1, ((hs c).mp hc).2.trans ht⟩)
  rw [term, ite_eq_left ((hs c).mp hc)]
  exact h.bound _ _ (hw c)

private lemma term_child (hw : Good a ν ω) (χ : ℝ → Noise → ℝ) (t : ℝ)
    (k : ℕ) (hk : k < 2) (e : Individual) :
    term a χ t ω (e ++ [k]) =
      if offspring ω [] = 2 then term a χ (t - lifetime a ω []) (subtree [k] ω) e else 0 := by
  classical
  have he : IsBorn ω [k] ↔ offspring ω [] = 2 := by
    have := hw.root.binary []
    simp only [IsBorn, true_and]
    omega
  have hb := (isBorn_append ω [k] e).trans (and_congr_left' he)
  unfold term
  by_cases ho : offspring ω [] = 2
  · have hbe : IsBorn ω (e ++ [k]) ↔ IsBorn (subtree [k] ω) e := by simp [hb, ho]
    rw [propext hbe, birthTime_append, birthTime, birthTime, zero_add]
    rw [ite_eq_left ho, subtree_shift, ← sub_sub]
    apply if_congr _ rfl rfl
    rw [le_sub_iff_add_le']
  · have hbe : ¬IsBorn ω (e ++ [k]) := by simp [hb, ho]
    simp [hbe, ho]

/-- On a good tree at any nonnegative time, the tree sum is the root
contribution plus the two shifted sums if the root has two offspring,
and just the root contribution otherwise. -/
public theorem total_split (hw : Good a ν ω) (χ : ℝ → Noise → ℝ) (ht : 0 ≤ t) :
    total a χ t ω = χ t ω + if offspring ω [] = 2 then
      total a χ (t - lifetime a ω []) (subtree [0] ω) +
        total a χ (t - lifetime a ω []) (subtree [1] ω) else 0 := by
  let r := t - lifetime a ω []
  let B (k : ℕ) := ((hw [k]).births r).toFinset
  let s := B 0 ∪ B 1
  have hs (k : ℕ) (hk : k < 2) (e) (he : IsBorn (subtree [k] ω) e)
      (het : birthTime a (subtree [k] ω) e ≤ r) : e ∈ s := by
    have hem : e ∈ B k := (Set.Finite.mem_toFinset _).mpr ⟨he, het⟩
    interval_cases k
    · exact Finset.mem_union_left _ hem
    · exact Finset.mem_union_right _ hem
  have hb (c) (hc : IsBorn ω c) (hct : birthTime a ω c ≤ t) : c ∈ expand s := by
    induction c using List.reverseRecOn with
    | nil => simp [expand]
    | append_singleton e k _ =>
      obtain ⟨h₀, he⟩ := (isBorn_append ω [k] e).mp hc
      have hk : k < 2 := by
        have := hw.root.binary []
        simp only [IsBorn, true_and] at h₀
        omega
      rw [birthTime_append, birthTime, birthTime, zero_add, ← le_sub_iff_add_le'] at hct
      have hem := hs k hk e he hct
      interval_cases k <;> simp [expand, hem]
  rw [total_eq_sum a t χ ω _ hb, sum_expand,
    total_eq_sum a r χ _ _ (hs 0 (by decide)), total_eq_sum a r χ _ _ (hs 1 (by decide))]
  simp_rw [term_child hw χ t 0 (by decide), term_child hw χ t 1 (by decide)]
  have hr : term a χ t ω [] = χ t ω := by simp [term, IsBorn, birthTime, ht]
  by_cases h : offspring ω [] = 2 <;> simp [hr, h, r]

/-- For a positive lifetime parameter, there are no births at negative times. -/
public theorem total_of_neg (ha : 0 < a) (χ : ℝ → Noise → ℝ) (ω : Noise) (ht : t < 0) :
    total a χ t ω = 0 := by
  rw [total_eq_sum a t χ ω ∅ (fun c _ hc ↦ (ht.not_ge ((birthTime_nonneg ha ω c).trans hc)).elim),
    Finset.sum_empty]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
