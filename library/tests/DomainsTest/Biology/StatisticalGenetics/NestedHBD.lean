/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.NestedHBD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the nested HBD model

Asymmetric two-layer mixing, unequal allele frequencies, and three markers exercise
`WantedExt.Biology.NestedHBDWanted.nestedHBD_specification`, including every conditional
destination case, both homozygotes and a heterozygote, stationarity, realized fractions,
prior expectations, and a posterior identity for an observation with positive mass.
The one-layer specialization is tested separately.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.2, Eqs. (5)–(15) and Appendix
(stationarity), https://doi.org/10.1016/j.tpb.2022.03.001.
-/

namespace DomainsTest.Biology.StatisticalGenetics.NestedHBD

open ProbabilityTheory
open WantedExt.Biology.NestedHBDWanted
open WantedExt.Biology.SingleClassHBDWanted
open scoped BigOperators

private noncomputable def mixing (c : Fin 2) : unitInterval :=
  if c = 0 then ⟨1 / 3, by constructor <;> norm_num⟩
  else ⟨3 / 5, by constructor <;> norm_num⟩

private def rates (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 2 else 5

private noncomputable def gaps (j : ℕ) : ℝ := if j = 0 then 1 / 5 else 2 / 7

private noncomputable def alleles : PMF (Fin 2) := PMF.ofFintype
  (fun a => ENNReal.ofReal (if a = 0 then (2 / 3 : ℝ) else 1 / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (by
      intro a _
      split_ifs <;> norm_num)]
    norm_num [Fin.sum_univ_succ])

private abbrev specification := nestedHBD_specification (Fin 2) 2 (by decide)
  2 gaps (by intro j; fin_cases j <;> norm_num [gaps])
  rates (by norm_num [rates]) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [rates]; norm_num)
  mixing (by intro c; fin_cases c <;> norm_num [mixing])
  (by intro c; fin_cases c <;> norm_num [mixing]) (fun _ => alleles)

example : condDest 2 mixing 1 0 = 0 :=
  ((specification.1 (1 / 7) (by norm_num)).2.1 1 0).1 (by decide)

example : condDest 2 mixing 0 0 = 1 / 3 := by
  have h := ((specification.1 (1 / 7) (by norm_num)).2.1 0 0).2.1 (by decide)
  norm_num [mixing] at h ⊢
  exact h

example : condDest 2 mixing 0 1 = 2 / 5 := by
  have h := ((specification.1 (1 / 7) (by norm_num)).2.1 0 1).2.2.1 (by decide) (by decide)
  norm_num [Fin.prod_univ_succ, mixing] at h ⊢
  exact h

example : condDest 2 mixing 0 2 = 4 / 15 ∧ condDest 2 mixing 1 2 = 2 / 5 := by
  have h0 := ((specification.1 (1 / 7) (by norm_num)).2.1 0 2).2.2.2 (by decide)
  have h1 := ((specification.1 (1 / 7) (by norm_num)).2.1 1 2).2.2.2 (by decide)
  norm_num [Fin.prod_univ_succ, mixing] at h0 h1 ⊢
  exact ⟨h0, h1⟩

example : (∑ i : Fin 2, if i.val ≤ 0 then chiFirst 2 rates (1 / 7) i else 0) =
    1 - Real.exp (-2 * (1 / 7)) ∧
    (∑ i : Fin 2, if i.val ≤ 1 then chiFirst 2 rates (1 / 7) i else 0) =
      1 - Real.exp (-5 * (1 / 7)) := by
  have h := (specification.1 (1 / 7) (by norm_num)).1
  constructor
  · simpa [rates] using h 0
  · simpa [rates] using h 1

example : nestedTransition 2 rates mixing (1 / 7) 1 2 =
    (1 - Real.exp (-2 * (1 / 7))) * (4 / 15) +
      (Real.exp (-2 * (1 / 7)) - Real.exp (-5 * (1 / 7))) * (2 / 5) := by
  simp [nestedTransition, retainProb, firstChangeWeight, chiFirst, condDest,
    rates, mixing, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

example : ∀ s t : Fin 3, 0 ≤ nestedTransition 2 rates mixing (1 / 7) s t :=
  (specification.1 (1 / 7) (by norm_num)).2.2.2.1

example : ∀ s : Fin 3, ∑ t : Fin 3, nestedTransition 2 rates mixing (1 / 7) s t = 1 :=
  (specification.1 (1 / 7) (by norm_num)).2.2.2.2.1

example : (1 / 3) * nestedTransition 2 rates mixing (1 / 7) 0 1 +
    (2 / 5) * nestedTransition 2 rates mixing (1 / 7) 1 1 +
    (4 / 15) * nestedTransition 2 rates mixing (1 / 7) 2 1 = 2 / 5 := by
  have h := (specification.1 (1 / 7) (by norm_num)).2.2.2.2.2 1
  norm_num [initWeight, mixing, Fin.sum_univ_succ, Fin.prod_univ_succ] at h
  linarith

example : initWeight 2 mixing 0 = 1 / 3 ∧ initWeight 2 mixing 1 = 2 / 5 ∧
    initWeight 2 mixing 2 = 4 / 15 := by
  norm_num [initWeight, mixing, Fin.prod_univ_succ]

example : (∑ s : Fin 3, if s.val ≤ 1 then initWeight 2 mixing s else 0) = 11 / 15 := by
  have h := specification.2.2.1.2.2.2 1
  norm_num [mixing, Fin.prod_univ_succ] at h ⊢
  exact h

example : ∀ s : Fin 2,
    (nestedEmission 2 alleles s.castSucc (Sym2.mk (0 : Fin 2) 0)).toReal = 2 / 3 ∧
    (nestedEmission 2 alleles s.castSucc (Sym2.mk (1 : Fin 2) 1)).toReal = 1 / 3 ∧
    (nestedEmission 2 alleles s.castSucc (Sym2.mk (0 : Fin 2) 1)).toReal = 0 := by
  intro s
  have h0 := specification.2.1 0 s.castSucc 0 0
  have h1 := specification.2.1 0 s.castSucc 1 1
  have h2 := specification.2.1 0 s.castSucc 0 1
  norm_num [s.isLt, alleles, PMF.ofFintype_apply] at h0 h1 h2 ⊢
  exact ⟨h0, h1, h2⟩

example : (nestedEmission 2 alleles 2 (Sym2.mk (0 : Fin 2) 0)).toReal = 4 / 9 ∧
    (nestedEmission 2 alleles 2 (Sym2.mk (1 : Fin 2) 1)).toReal = 1 / 9 ∧
    (nestedEmission 2 alleles 2 (Sym2.mk (0 : Fin 2) 1)).toReal = 4 / 9 := by
  have h0 := specification.2.1 0 2 0 0
  have h1 := specification.2.1 0 2 1 1
  have h2 := specification.2.1 0 2 0 1
  norm_num [alleles, PMF.ofFintype_apply] at h0 h1 h2 ⊢
  exact ⟨h0, h1, h2⟩

private def genome (m : Fin 3) : Fin 3 := if m = 0 then 0 else if m = 1 then 1 else 2

example : realizedFraction 2 2 0 genome = 1 / 3 ∧ realizedFraction 2 2 1 genome = 2 / 3 := by
  simp only [realizedFraction, Fin.sum_univ_succ]
  norm_num [genome]

example : realizedFraction 2 0 0 (fun _ => 0) = 1 ∧
    realizedFraction 2 0 0 (fun _ => 2) = 0 := by
  norm_num [realizedFraction, Fin.sum_univ_succ]

private noncomputable def weights (m : Fin 3) : ℝ :=
  if m = 0 then 1 / 2 else if m = 1 then 1 / 3 else 1 / 6

example : ∃ Q : PMF (Fin 3 → Fin 3),
    (∀ s, (Q s).toReal = nestedPathMass 2 2 gaps rates mixing s) ∧
    ((Q.map (fun s => s 2)) 1).toReal = 2 / 5 ∧
    (∑ s, (Q s).toReal * ∑ m, weights m * (if s m = 1 then (1 : ℝ) else 0)) = 2 / 5 ∧
    (∑ s, (Q s).toReal * ∑ m, (3 : ℝ)⁻¹ * (if s m = 1 then (1 : ℝ) else 0)) = 2 / 5 ∧
    (∑ s, (Q s).toReal * realizedFraction 2 2 1 s) = 11 / 15 := by
  obtain ⟨Q, hQ, hm, hw, hu, hc, _⟩ := specification.2.2.2.2.1
  refine ⟨Q, hQ, ?_, ?_, ?_, ?_⟩
  · convert hm 2 1 using 1; norm_num [initWeight, mixing, Fin.prod_univ_succ]
  · have hn : ∀ m, 0 ≤ weights m := by intro m; fin_cases m <;> norm_num [weights]
    have ht : (∑ m, weights m) = 1 := by norm_num [weights, Fin.sum_univ_succ]
    convert hw weights hn ht 1 using 1; norm_num [initWeight, mixing, Fin.prod_univ_succ]
  · convert hu 1 using 1 <;> norm_num [initWeight, mixing, Fin.prod_univ_succ]
  · have h := hc 1
    norm_num [mixing, Fin.prod_univ_succ] at h
    exact h

private lemma same_state_positive (x : ℝ) : 0 < nestedTransition 2 rates mixing x 0 0 := by
  have he := Real.exp_pos (-(2 * x))
  norm_num [nestedTransition, retainProb, stateRate, firstChangeWeight, chiFirst, condDest,
    rates, mixing, Fin.sum_univ_succ]
  linarith

example : ∃ (Q : PMF (Fin 3 → Fin 3)) (O : PMF (Fin 3 → Sym2 (Fin 2))),
    0 < (O (fun _ => Sym2.mk (0 : Fin 2) 0)).toReal ∧
    (∀ g : ℕ → Sym2 (Fin 2), (O (fun m => g m)).toReal =
      ∑ s, (Q s).toReal * ∏ m : Fin 3, (nestedEmission 2 alleles (s m) (g m)).toReal) ∧
    (∑ s, posteriorWeight 2 2 (fun _ => alleles) Q O (fun _ => Sym2.mk (0 : Fin 2) 0) s *
      realizedFraction 2 2 1 s) = (3 : ℝ)⁻¹ * ∑ m : Fin 3,
        ∑ s, if (s m).val ≤ 1 then
          posteriorWeight 2 2 (fun _ => alleles) Q O (fun _ => Sym2.mk (0 : Fin 2) 0) s else 0 := by
  obtain ⟨Q, hQ, _, _, _, _, O, hO, hp⟩ := specification.2.2.2.2.1
  have hpos : 0 < (O (fun _ => Sym2.mk (0 : Fin 2) 0)).toReal := by
    rw [hO (fun _ => Sym2.mk (0 : Fin 2) 0)]
    apply Finset.sum_pos'
    · intro s _
      exact mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    · refine ⟨fun _ => 0, Finset.mem_univ _, mul_pos ?_ ?_⟩
      · rw [hQ]
        unfold nestedPathMass
        apply mul_pos
        · norm_num [initWeight, mixing, Fin.prod_univ_succ]
        · exact Finset.prod_pos fun j _ => same_state_positive (gaps j)
      · apply Finset.prod_pos
        intro m _
        have he := specification.2.1 m 0 0 0
        norm_num [alleles, PMF.ofFintype_apply] at he
        have hh : (nestedEmission 2 alleles 0 (Sym2.mk (0 : Fin 2) 0)).toReal = 2 / 3 := he
        change 0 < (nestedEmission 2 alleles 0 (Sym2.mk (0 : Fin 2) 0)).toReal
        rw [hh]
        norm_num
  refine ⟨Q, O, hpos, hO, ?_⟩
  convert hp (fun _ => Sym2.mk (0 : Fin 2) 0) (ne_of_gt hpos) 1 using 1; norm_num

example : nestedTransition 1 (fun i => if i.val = 0 then 0 else 7)
    (fun _ => (⟨3 / 5, by constructor <;> norm_num⟩ : unitInterval)) (2 / 7) 0 1 =
      (1 - Real.exp (-7 * (2 / 7))) * (2 / 5) := by
  have h := (specification.2.2.2.2.2 7 ⟨3 / 5, by constructor <;> norm_num⟩
    (2 / 7) (by norm_num)).1 0 1
  simpa [transition, stateMass, show (1 - (3 / 5 : ℝ)) = 2 / 5 by norm_num] using h

example : initWeight 1 (fun _ => (⟨3 / 5, by constructor <;> norm_num⟩ : unitInterval)) 0 =
    3 / 5 ∧
    nestedEmission 1 alleles 1 = emission alleles false := by
  have h := specification.2.2.2.2.2 7 ⟨3 / 5, by constructor <;> norm_num⟩ (2 / 7) (by norm_num)
  constructor
  · simpa [stateMass] using h.2.1 0
  · exact h.2.2 alleles 1

end DomainsTest.Biology.StatisticalGenetics.NestedHBD
