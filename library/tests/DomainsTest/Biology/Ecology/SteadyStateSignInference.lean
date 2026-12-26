/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Ecology.SteadyStateSignInference

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for sign-pattern and Lotka–Volterra inference

A two-taxon Lotka–Volterra community with growth rates $r = (1, 1)$ and interactions
$a_{11} = a_{22} = -1$, $a_{12} = 1/2$, $a_{21} = -1/2$: taxon 2 promotes taxon 1 and taxon 1
inhibits taxon 2. Its samples are the monocultures $(1, 0)$ and $(0, 1)$ and the coexistence point
$(6/5, 2/5)$. The tests check:
* that the three samples are equilibria, and the carrying capacity $K_1 = 1$ and its invariance
  under scaling by $3$;
* that the admissible patterns of taxon 1 lie in $\{(-, +), 0, (+, -)\}$ and include $(-, +)$, and
  that an admissible pattern $t$ with $t_1 = -$ is $(-, +)$;
* that a solution $(b, d)$ of the equations of the two samples containing taxon 1 with $b_1 = -1$
  is $b = (-1, 1/2)$, $d = 1$;
* that for each taxon $i$ the sign pattern of the $i$-th row of the interaction matrix lies in
  $\hat S_i$.
-/

open Domains.Biology.Ecology.SteadyStateSignInference
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra

namespace DomainsTest.Biology.Ecology.SteadyStateSignInference

/-- The interaction matrix of the test community. -/
private noncomputable def inter : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1 / 2; -1 / 2, -1]

/-- The samples: the two monocultures and the coexistence point. -/
private noncomputable def samples : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1], ![6 / 5, 2 / 5]}

example : lvField 1 inter ![1, 0] = 0 ∧ lvField 1 inter ![0, 1] = 0 ∧
    lvField 1 inter ![6 / 5, 2 / 5] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;>
    norm_num [lvField, inter, Fin.sum_univ_two]

example : carryingCapacity 1 inter 0 = 1 ∧
    carryingCapacity ((3 : ℝ) • (1 : Fin 2 → ℝ)) ((3 : ℝ) • inter) 0 = 1 := by
  rw [carryingCapacity_smul _ _ _ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num [carryingCapacity, inter]

/-- The difference of the two samples containing taxon 1 is $(1/5, 2/5)$, and every sign pattern of
a vector orthogonal to it is $0$, $(-, +)$ or $(+, -)$. -/
private theorem orthogonal_of_diff {s : Fin 2 → SignType}
    (hs : s ∈ orthogonalSignPatterns (![6 / 5, 2 / 5] - ![1, 0] : Fin 2 → ℝ)) :
    s = 0 ∨ s = ![-1, 1] ∨ s = ![1, -1] := by
  rw [mem_orthogonalSignPatterns_iff] at hs
  have h0 : (![6 / 5, 2 / 5] - ![1, 0] : Fin 2 → ℝ) 0 = 1 / 5 := by norm_num
  have h1 : (![6 / 5, 2 / 5] - ![1, 0] : Fin 2 → ℝ) 1 = 2 / 5 := by norm_num
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, h0, h1] at hs
  have key : ∀ a b : SignType, ((a : ℝ) * (1 / 5) = 0 ∧ (b : ℝ) * (2 / 5) = 0) ∨
      ((0 < (a : ℝ) * (1 / 5) ∨ 0 < (b : ℝ) * (2 / 5)) ∧
        ((a : ℝ) * (1 / 5) < 0 ∨ (b : ℝ) * (2 / 5) < 0)) →
      (a = 0 ∧ b = 0) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1) := by
    intro a b
    cases a <;> cases b <;> norm_num
  rcases key (s 0) (s 1) hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; funext k; fin_cases k <;> simp [ha, hb]
  · right; left; funext k; fin_cases k <;> simp [ha, hb]
  · right; right; funext k; fin_cases k <;> simp [ha, hb]

/-- The admissible patterns of taxon 1 lie in $\{-(-, +), 0, (-, +)\}$. -/
private theorem admissible_subset :
    admissibleSignPatterns samples 0 ⊆ {-![-1, 1], 0, ![-1, 1]} := by
  intro s hs
  have h := orthogonal_of_diff (hs ![1, 0] (by simp [samples]) ![6 / 5, 2 / 5]
    (by simp [samples]) (by norm_num) (by norm_num))
  rcases h with rfl | rfl | rfl
  · simp
  · simp
  · left; funext k; fin_cases k <;> rfl

/-- The pattern $(-, +)$ is admissible for taxon 1: for every difference of two samples containing
taxon 1, some vector orthogonal to it has the sign pattern $(-, +)$. -/
private theorem row_admissible :
    (![-1, 1] : Fin 2 → SignType) ∈ admissibleSignPatterns samples 0 := by
  intro x hx x' hx' hxi hx'i
  simp only [samples, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
  rcases hx with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
    first
      | (exfalso; norm_num at hxi; done)
      | (exfalso; norm_num at hx'i; done)
      | (rw [mem_orthogonalSignPatterns_iff]; left; intro j; fin_cases j <;> norm_num; done)
      | (rw [mem_orthogonalSignPatterns_iff]; right; refine ⟨⟨1, ?_⟩, 0, ?_⟩ <;> norm_num; done)
      | (rw [mem_orthogonalSignPatterns_iff]; right; refine ⟨⟨0, ?_⟩, 1, ?_⟩ <;> norm_num)

/-- An admissible pattern $t$ of taxon 1 with $t_1 = -$ is $(-, +)$. -/
example {t : Fin 2 → SignType} (ht : t ∈ admissibleSignPatterns samples 0) (ht0 : t 0 = -1) :
    t = ![-1, 1] :=
  eq_of_mem_admissibleSignPatterns admissible_subset row_admissible ht (j := 0) (by decide)
    (by simpa using ht0)

/-- A solution $(b, d)$ of the equations at the two samples containing taxon 1 with $b_1 = -1$ is
$b = (-1, 1/2)$, $d = 1$. -/
example {b : Fin 2 → ℝ} {d : ℝ}
    (hb : ∀ k, d + ∑ j, b j * (![![1, 0], ![6 / 5, 2 / 5]] : Fin 2 → Fin 2 → ℝ) k j = 0)
    (hb0 : b 0 = -1) : b = ![-1, 1 / 2] ∧ d = 1 := by
  have hp : AffineIndependent ℝ (![![1, 0], ![6 / 5, 2 / 5]] : Fin 2 → Fin 2 → ℝ) :=
    affineIndependent_of_ne ℝ (by
      intro h
      have := congrFun h 0
      norm_num at this)
  have heq : ∀ k, lvField 1 inter ((![![1, 0], ![6 / 5, 2 / 5]] : Fin 2 → Fin 2 → ℝ) k) = 0 := by
    intro k
    fin_cases k <;> funext m <;> fin_cases m <;>
      norm_num [lvField, inter, Fin.sum_univ_two]
  have hpres : ∀ k, (![![1, 0], ![6 / 5, 2 / 5]] : Fin 2 → Fin 2 → ℝ) k 0 ≠ 0 := by
    intro k
    fin_cases k <;> norm_num
  have hrow : inter 0 ≠ 0 ∨ (1 : Fin 2 → ℝ) 0 ≠ 0 := Or.inr (by norm_num)
  obtain ⟨-, hfix⟩ := glv_row_unique_up_to_scale hrow hp le_rfl heq hpres hb
  obtain ⟨h1, h2⟩ := hfix (Or.inl ⟨0, by rw [hb0]; norm_num [inter], by norm_num [inter]⟩)
  refine ⟨?_, ?_⟩
  · rw [h1]
    funext k
    fin_cases k <;> norm_num [inter]
  · rw [h2]
    norm_num

/-- For each taxon $i$ of the test community, the sign pattern of the $i$-th row of its interaction
matrix lies in the set $\hat S_i$ of admissible patterns of the three samples. -/
example (i : Fin 2) : (fun j => SignType.sign (inter i j)) ∈ admissibleSignPatterns samples i := by
  have hf : ∀ k, ContDiff ℝ 1 (glvRates 1 inter k) := fun k => by
    unfold glvRates
    fun_prop
  have hX : ∀ x ∈ samples, 0 ≤ x ∧ IsSteadyState (glvRates 1 inter) x := by
    intro x hx
    simp only [samples, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [isSteadyState_glvRates_iff]
    rcases hx with rfl | rfl | rfl <;> refine ⟨fun k => ?_, ?_⟩ <;>
      first
        | (fin_cases k <;> norm_num)
        | (funext k; fin_cases k <;> norm_num [lvField, inter, Fin.sum_univ_two])
  exact sign_mem_admissibleSignPatterns (s := fun a b => SignType.sign (inter a b)) hf
    (fun x _ a b => by rw [jacobian_glvRates]) hX i

end DomainsTest.Biology.Ecology.SteadyStateSignInference
