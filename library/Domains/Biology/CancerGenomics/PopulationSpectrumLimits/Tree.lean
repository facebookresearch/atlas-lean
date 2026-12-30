/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Interpolation

/-!
# Relating generation sums to the labeled population

Appending an address moves a relative label into the corresponding subtree.
This gives finite sets at each depth and identifies characteristic totals with
ordinary finite sums on paths having finitely many births before each time.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {ω : Noise} {a q t : ℝ} {u : PMF ℕ}

/-- For every pair of labels, birth of the concatenation requires and suffices
for both ancestral birth and birth in the relative tree. Birth times of potential
labels add even in the absence of a birth. -/
public theorem append_data (a : ℝ) (ω : Noise) (v w : Individual) :
    (IsBorn ω (w ++ v) ↔ IsBorn ω v ∧ IsBorn (below v ω) w) ∧
    birthTime a ω (w ++ v) = birthTime a ω v + birthTime a (below v ω) w := by
  induction w with
  | nil => simp [IsBorn, birthTime]
  | cons i w ih =>
    simp only [List.cons_append, IsBorn, birthTime, ih.1, ih.2, and_assoc, add_assoc,
      offspring, lifetime, below, and_self]

/-- For a born individual, its clone size at any time is its subtree population
at the relative age, and its mark count is the root count at that age. -/
public theorem relative_counts {v : Individual} (hv : IsBorn ω v) (a ν t : ℝ) :
    cloneSize a ω t v = popSize a (below v ω) (t - birthTime a ω v) ∧
    mutationCount a ν ω t v =
      mutationCount a ν (below v ω) (t - birthTime a ω v) [] := by
  have h (w : Individual) : IsAlive a ω t (w ++ v) ↔
      IsAlive a (below v ω) (t - birthTime a ω v) w := by
    obtain ⟨hb, ht⟩ := append_data a ω v w
    simp only [IsAlive, hb, ht, hv, true_and, lifetime, below, le_sub_iff_add_le',
      sub_lt_iff_lt_add', add_assoc]
  have he : {d | IsAlive a ω t d ∧ v <:+ d} =
      (fun w ↦ w ++ v) '' {w | IsAlive a (below v ω) (t - birthTime a ω v) w} := by
    ext d
    constructor
    · rintro ⟨hd, w, rfl⟩
      exact ⟨w, (h w).mp hd, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(h w).mpr hw, w, rfl⟩
  constructor
  · unfold cloneSize popSize
    rw [he, Set.ncard_image_of_injective _ (fun _ _ h ↦ List.append_cancel_right h)]
  · simp [mutationCount, mutationAge, lifetime, below, birthTime, le_sub_iff_add_le']

/-- The finite set of born labels in a generation, irrespective of birth time. -/
@[expose] public def cohort : ℕ → Noise → Finset Individual
  | 0, _ => {[]}
  | n + 1, w => (Finset.range (offspring w [])).biUnion fun i ↦
      (cohort n (below [i] w)).image (fun v ↦ v ++ [i])

/-- A label is in the generation set exactly when it is born and has the
specified length. -/
public theorem mem_cohort (n : ℕ) (ω : Noise) (v : Individual) :
    v ∈ cohort n ω ↔ IsBorn ω v ∧ v.length = n := by
  induction n generalizing ω v with
  | zero =>
    rw [cohort, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨by simp [h, IsBorn], h⟩, And.right⟩
  | succ n ih =>
    rw [cohort, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hv⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [(append_data 0 ω [i] w).1]
      exact ⟨⟨by simpa [IsBorn] using Finset.mem_range.mp hi, ((ih _ _).mp hw).1⟩,
        by simp [((ih _ _).mp hw).2]⟩
    · induction v using List.reverseRecOn with
      | nil => simp
      | append_singleton w i _ =>
        rw [(append_data 0 ω [i] w).1]
        rintro ⟨⟨h, hw⟩, hl⟩
        refine ⟨i, Finset.mem_range.mpr (by simpa [IsBorn] using h), Finset.mem_image.mpr
          ⟨w, (ih _ _).mpr ⟨hw, by simpa using hl⟩, rfl⟩⟩

/-- The recursive generation sum equals the finite sum over all born labels of
that length, each evaluated on its own suffix subtree at time since birth. -/
public theorem generation_sum (a : ℝ) (V : ℝ → Noise → ℝ) (n : ℕ) (t : ℝ) (ω : Noise) :
    generation a V n t ω =
      ∑ v ∈ cohort n ω, V (t - birthTime a ω v) (below v ω) := by
  induction n generalizing t ω with
  | zero => simp [generation, cohort, birthTime, show below [] ω = ω by funext v; simp [below]]
  | succ n ih =>
    rw [cohort, Finset.sum_biUnion]
    · simp only [generation, childSum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih, Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h)]
      apply Finset.sum_congr rfl
      intro v _
      rw [(append_data a ω [i] v).2, sub_sub, show birthTime a ω [i] = lifetime a ω [] by
        simp [birthTime]]
      congr 1
      funext w
      simp [below]
    · intro i _ j _ h
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨x, _, he⟩ := Finset.mem_image.mp hj
      have he' := congrArg List.reverse he
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
        List.nil_append, List.cons.injEq] at he'
      exact h he'.1.symm

/-- A path with only finitely many births at or before each real time. -/
@[expose] public def LocalBirths (a : ℝ) (ω : Noise) : Prop :=
  ∀ t, {v | IsBorn ω v ∧ birthTime a ω v ≤ t}.Finite

/-- Summability over generations of birth weights at a nonnegative discount
implies finite births through every time simultaneously. -/
public theorem local_of_summable (hq : 0 ≤ q) (h : Summable fun n ↦ weight a q n ω) :
    LocalBirths a ω := by
  intro t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (weight_eventually_small h t)
  refine ((Finset.range N).biUnion (fun n ↦ cohort n ω)).finite_toSet.subset ?_
  rintro v ⟨hv, ht⟩
  have hv' := (mem_cohort v.length ω v).mpr ⟨hv, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨v.length, Finset.mem_range.mpr ?_, hv'⟩
  by_contra! hn
  have he := hN v.length hn
  rw [← generation_exp, generation_sum] at he
  exact he.not_ge ((one_le_exp_iff.mpr (mul_nonneg hq (sub_nonneg.mpr ht))).trans
    (Finset.single_le_sum (f := fun w ↦ exp (q * (t - birthTime a ω w)))
      (fun _ _ ↦ (exp_pos _).le) hv'))

/-- Positive lifetime rate, mean above one and square integrable offspring
imply almost surely finite births through each real time. -/
public theorem local_births (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∀ᵐ ω ∂noiseLaw u, LocalBirths a ω := by
  have hr : 0 < growthRate a u := mul_pos ha (sub_pos.mpr hm)
  exact (summable_weight ha hm hk (show growthRate a u < 2 * growthRate a u by linarith)).mono
    fun _ h ↦ local_of_summable (by positivity) h

/-- On a locally finite path, the characteristic total equals the sum over
individuals born through the observation time. -/
public theorem Characteristic.total_eq (χ : Characteristic u) (h : LocalBirths a ω) (t : ℝ) :
    χ.total a t ω =
      ∑ v ∈ (h t).toFinset, χ.value (t - birthTime a ω v) (below v ω) := by
  classical
  let S := (h t).toFinset
  let F (v : Individual) := χ.value (t - birthTime a ω v) (below v ω)
  have he (n : ℕ) : generation a χ.value n t ω = ∑ v ∈ S with v.length = n, F v := by
    rw [generation_sum]
    symm
    apply Finset.sum_subset
    · intro v hv
      obtain ⟨hv, hl⟩ := Finset.mem_filter.mp hv
      exact (mem_cohort ..).mpr ⟨((h t).mem_toFinset.mp hv).1, hl⟩
    · intro v hv hn
      obtain ⟨hb, hl⟩ := (mem_cohort ..).mp hv
      exact χ.before _ (sub_neg.mpr (lt_of_not_ge fun ht ↦ hn (Finset.mem_filter.mpr
        ⟨(h t).mem_toFinset.mpr ⟨hb, ht⟩, hl⟩))) _
  unfold total
  simp_rw [he]
  rw [tsum_eq_sum (s := S.image List.length)]
  · exact Finset.sum_fiberwise_of_maps_to (fun _ hv ↦ Finset.mem_image_of_mem _ hv) _
  · intro n hn
    exact Finset.sum_eq_zero fun v hv ↦ False.elim (hn
      (Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩))

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
