/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Descendants in the birth–death tree

An address records the youngest child first. Appending a fixed suffix therefore
identifies a fresh copy of the noise space inside the original one. The root and
the first two such copies have product law even when one or both children are
never born.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

/-- Noise in the subtree at the potential individual `c`, indexed from that individual. -/
@[expose] public def subtree (c : Individual) (ω : Noise) : Noise := fun e ↦ ω (e ++ c)

/-- An individual with suffix `c` is born exactly when `c` is born and its relative
address is born in the subtree at `c`. -/
public theorem isBorn_append (ω : Noise) (c e : Individual) :
    IsBorn ω (e ++ c) ↔ IsBorn ω c ∧ IsBorn (subtree c ω) e := by
  induction e with
  | nil => simp [IsBorn]
  | cons k e ih => simp only [List.cons_append, IsBorn, ih, and_assoc, offspring, subtree]

/-- The birth time of a potential descendant is the sum of the time at its ancestor
and the birth time in the corresponding subtree, for any lifetime parameter `a`. -/
public theorem birthTime_append (a : ℝ) (ω : Noise) (c e : Individual) :
    birthTime a ω (e ++ c) = birthTime a ω c + birthTime a (subtree c ω) e := by
  induction e with
  | nil => simp [birthTime]
  | cons k e ih => simp only [List.cons_append, birthTime, ih, lifetime, subtree, add_assoc]

/-- At time `t`, a descendant of `c` is alive exactly when `c` is born and the
relative individual is alive at time `t - birthTime a ω c` in that subtree. -/
public theorem isAlive_append (a t : ℝ) (ω : Noise) (c e : Individual) :
    IsAlive a ω t (e ++ c) ↔
      IsBorn ω c ∧ IsAlive a (subtree c ω) (t - birthTime a ω c) e := by
  simp only [IsAlive, isBorn_append, birthTime_append, lifetime, subtree, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [le_sub_iff_add_le', sub_lt_iff_lt_add', add_assoc]

/-- For a born individual `c`, appending `c` bijects the living population in its
subtree at relative time with its living descendants at time `t`. -/
public theorem descendants_bijOn {ω : Noise} {c : Individual} (hc : IsBorn ω c) (a t : ℝ) :
    Set.BijOn (fun e ↦ e ++ c)
      {e | IsAlive a (subtree c ω) (t - birthTime a ω c) e}
      {d | IsAlive a ω t d ∧ c <:+ d} := by
  refine ⟨fun e he ↦ ⟨(isAlive_append a t ω c e).2 ⟨hc, he⟩, e, rfl⟩,
    fun _ _ _ _ h ↦ List.append_cancel_right h, ?_⟩
  rintro _ ⟨hd, e, rfl⟩
  exact ⟨e, ((isAlive_append a t ω c e).1 hd).2, rfl⟩

/-- The clone size of a born individual is the population size in its subtree at
the time elapsed since its birth. This also holds for times before its birth. -/
public theorem cloneSize_eq_popSize {ω : Noise} {c : Individual} (hc : IsBorn ω c) (a t : ℝ) :
    cloneSize a ω t c = popSize a (subtree c ω) (t - birthTime a ω c) :=
  (descendants_bijOn hc a t).ncard_eq.symm

/-- Mutation counts at a potential individual are the counts at the root of its
subtree with the observation time translated by its birth time. -/
public theorem mutationCount_eq_subtree (a ν t : ℝ) (ω : Noise) (c : Individual) :
    mutationCount a ν ω t c =
      mutationCount a ν (subtree c ω) (t - birthTime a ω c) [] := by
  simp only [mutationCount, birthTime, mutationAge, lifetime, subtree, List.nil_append, zero_add,
    le_sub_iff_add_le']

/-- The coordinate projections are the identity specialization of
`iIndepFun_infinitePi` for the individual noise law. -/
private lemma independent (u : PMF ℕ) :
    iIndepFun (fun i : Individual ↦ fun ω : Noise ↦ ω i) (noiseLaw u) :=
  iIndepFun_infinitePi (P := fun _ : Individual ↦ individualLaw u)
    (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- For any offspring law `u`, the noise in a subtree at a fixed address has law
`noiseLaw u`, without conditioning on the individual being born. This follows
from `Measure.map_infinitePi_infinitePi_of_inj` by injectivity of appending `c`. -/
public theorem measurePreserving_subtree (u : PMF ℕ) (c : Individual) :
    MeasurePreserving (subtree c) (noiseLaw u) (noiseLaw u) := by
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i ++ c), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Individual ↦ individualLaw u)
    (f := fun i : Individual ↦ i ++ c) (fun _ _ h ↦ List.append_cancel_right h)

private lemma children_indep (u : PMF ℕ) :
    IndepFun (subtree [0]) (subtree [1]) (noiseLaw u) := by
  let S (k : ℕ) := Set.range (fun i : Individual ↦ i ++ [k])
  have hd : Disjoint (S 0) (S 1) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    simpa using congrArg List.reverse h
  let f (k : ℕ) (w : S k → IndividualNoise) : Noise := fun i ↦ w ⟨i ++ [k], i, rfl⟩
  have hm (k : ℕ) : Measurable (f k) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact ((independent u).indepFun_set _ _ hd measurable_pi_apply).comp (hm 0) (hm 1)

private lemma root_indep (u : PMF ℕ) :
    IndepFun (fun ω : Noise ↦ ω []) (fun ω ↦ (subtree [0] ω, subtree [1] ω)) (noiseLaw u) := by
  let S : Set Individual := {[]}
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  let T := Sᶜ
  let f (k : ℕ) (w : T → IndividualNoise) : Noise :=
    fun i ↦ w ⟨i ++ [k], by simp [T, S]⟩
  have hm (k : ℕ) : Measurable (f k) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact ((independent u).indepFun_set S Sᶜ hd measurable_pi_apply).comp
    (measurable_pi_apply (⟨[], rfl⟩ : S)) ((hm 0).prodMk (hm 1))

/-- For every offspring law `u`, the root coordinate and the full potential subtrees
at children zero and one have joint law `individualLaw u × noiseLaw u × noiseLaw u`. -/
public theorem measurePreserving_root_children (u : PMF ℕ) :
    MeasurePreserving (fun ω : Noise ↦ (ω [], subtree [0] ω, subtree [1] ω))
      (noiseLaw u) ((individualLaw u).prod ((noiseLaw u).prod (noiseLaw u))) := by
  have h₀ := measurePreserving_subtree u [0]
  have h₁ := measurePreserving_subtree u [1]
  have hm : Measurable (fun ω : Noise ↦ ω []) := measurable_pi_apply _
  have hc := h₀.measurable.prodMk h₁.measurable
  refine ⟨hm.prodMk hc, ?_⟩
  rw [(root_indep u).map_prod_eq_prod_map_map hm.aemeasurable hc.aemeasurable,
    (children_indep u).map_prod_eq_prod_map_map h₀.measurable.aemeasurable
      h₁.measurable.aemeasurable, h₀.map_eq, h₁.map_eq]
  exact congrArg (fun μ ↦ μ.prod ((noiseLaw u).prod (noiseLaw u)))
    (Measure.infinitePi_map_eval (fun _ : Individual ↦ individualLaw u) [])

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
