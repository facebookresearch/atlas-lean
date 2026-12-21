/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset MeasureTheory ProbabilityTheory Real

private lemma avoidBlocks {Ω I K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (ind : iIndepSet A μ)
    (B : K → Finset I) (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (s : Finset K) :
    let good := fun i => ⋂ j ∈ B i,A j
    μ.real (⋂ i ∈ s,(good i)ᶜ) = ∏ i ∈ s,(1-μ.real (good i)) := by
  classical
  intro good; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U : Set I := ↑(s.biUnion B); let V : Set I := ↑(B i)
    have dis : Disjoint V U := by
      apply Set.disjoint_left.mpr; intro x hx hu; obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (sep i j (fun e => hi (e ▸ hj))) hx xj
    have indep := ind.indep_generateFrom_of_disjoint hA V U dis
    have measurable {T : Set I} (k : K) (sub : ↑(B k) ⊆ T) :
        MeasurableSet[MeasurableSpace.generateFrom {t | ∃ j ∈ T, A j=t}] (good k) := by
      apply MeasurableSet.biInter (B k).countable_toSet; intro j hj
      exact MeasurableSpace.measurableSet_generateFrom ⟨j,sub hj,rfl⟩
    have left := (measurable (T := V) i (by rfl)).compl
    have right : MeasurableSet[MeasurableSpace.generateFrom {t | ∃ j ∈ U, A j=t}]
        (⋂ k∈s,(good k)ᶜ) := by
      apply MeasurableSet.biInter s.countable_toSet; intro k hk
      exact (measurable k (fun j hj => mem_biUnion.mpr ⟨k,hk,hj⟩)).compl
    have prod := (Indep_iff _ _ _).1 indep _ _ left right
    have mr := congrArg ENNReal.toReal prod
    rw [ENNReal.toReal_mul] at mr
    simp only [Finset.set_biInter_insert,prod_insert hi]
    rw [show μ.real ((good i)ᶜ ∩ ⋂ k∈s,(good k)ᶜ)=
      μ.real (good i)ᶜ * μ.real (⋂ k∈s,(good k)ᶜ) from mr,ih,probReal_compl_eq_one_sub]
    exact MeasurableSet.biInter (B i).countable_toSet (fun j _ => hA j)

/-- **Disjoint triples and cyclic starts bracket the critical bias for a run of three.**
For $n\ge3$ independent true bits of common probability $p$, let $R$ mean three cyclically
consecutive bits are true. Then $1-(1-p^3)^{\lfloor n/3\rfloor}\le P(R)\le np^3$.
Whenever $P(R)=1/2$, one has $np^3\ge1/2$ and $\lfloor n/3\rfloor p^3\le\ln 2$.
The cyclic order includes triples crossing from the final bit back to the first.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 10.45, p. 305, and Exercise 10.37, p. 322, which give and ask to
justify the critical-bias scale for a cyclic run of three true bits. The finite product-law
sandwich and its consequences for the critical bias are proved here; no junta distance claim is
made. -/
theorem cyclic_triple_run_threshold {n : ℕ} (hn : 3 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin n → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (ind : iIndepSet A μ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (mass : ∀ i, μ.real (A i) = p) :
    let triple := fun i : Fin n => (univ : Finset (Fin 3)).image fun j =>
      (⟨(i.val+j.val)%n,Nat.mod_lt _ (by omega)⟩ : Fin n)
    let R := ⋃ i,⋂ j∈triple i,A j
    1-(1-p^3)^(n/3) ≤ μ.real R ∧ μ.real R ≤ n*p^3 ∧
      (μ.real R=1/2 → 1/2 ≤ n*p^3 ∧ (n/3:ℕ)*p^3 ≤ log 2) := by
  classical
  intro triple R; let good i := ⋂ j∈triple i,A j
  have card i : (triple i).card=3 := by
    dsimp [triple]; rw [card_image_of_injective _]
    · simp
    intro a b eq; apply Fin.ext; have e := congrArg Fin.val eq
    change (i.val+a.val)%n=(i.val+b.val)%n at e
    have modEq : Nat.ModEq n (i.val+a.val) (i.val+b.val) := e
    have m := modEq.add_left_cancel' i.val
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (show a.val<n by omega),
      Nat.mod_eq_of_lt (show b.val<n by omega)] using m
  have prob i : μ.real (good i)=p^3 := by
    rw [measureReal_def,ind.meas_biInter]; simp [← measureReal_def,mass,card]
  let start (k : Fin (n/3)) : Fin n := ⟨3*k.val,by omega⟩
  let B k := triple (start k)
  have loc k {x} (h : x∈B k) : 3*k.val≤x.val ∧ x.val<3*k.val+3 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h; dsimp [start]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have dis i j (ne : i≠j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr; intro x hi hj; have a := loc i hi; have b := loc j hj
    apply ne; apply Fin.ext; omega
  have sub : Rᶜ ⊆ ⋂ k∈(univ : Finset (Fin (n/3))), (good (start k))ᶜ := by
    intro x hx; simp only [Set.mem_iInter,Set.mem_compl_iff]; intro k _ yes
    exact hx (Set.mem_iUnion.mpr ⟨start k,yes⟩)
  have measureR : MeasurableSet R := MeasurableSet.iUnion fun i =>
    MeasurableSet.biInter (triple i).countable_toSet fun j _ => hm j
  have missed := measureReal_mono (μ := μ) sub
  rw [probReal_compl_eq_one_sub measureR] at missed
  have e := avoidBlocks A hm ind B dis univ
  change μ.real (⋂ k∈(univ : Finset (Fin (n/3))), (good (start k))ᶜ)=_ at e
  rw [e] at missed; change _≤∏ k : Fin (n/3), (1-μ.real (good (start k))) at missed
  simp only [prob,prod_const,card_univ,Fintype.card_fin] at missed
  have ub := measureReal_iUnion_fintype_le (μ := μ) good
  change μ.real R≤_ at ub; simp only [prob,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
  refine ⟨by linarith only [missed],ub,?_⟩; intro crit; rw [crit] at ub missed; refine ⟨ub,?_⟩
  have pos := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2 (n := 3))) (n/3)
  have h := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2 (n := 3)))
      (one_sub_le_exp_neg (p^3)) (n/3)
  rw [← exp_nat_mul] at h; have hs : exp (-log 2) ≤ exp ((n/3:ℕ)* -(p^3)) := by
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; linarith only [missed,h]
  linarith only [exp_le_exp.mp hs]

end MathlibExt.Complexity
