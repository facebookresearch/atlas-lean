/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Wright–Fisher model with a geometric seed bank

* With $c = 0$, after a generation the dormant individuals keep their types.
* A type configuration in which all individuals have the same type stays unchanged after a
  generation.
* With one active individual, one dormant individual and $c = 1$, a generation swaps their types.
* With two active and three dormant individuals, the allele frequencies of a type configuration,
  their membership in $I^2 \times I^3$, a number outside $I^2$, and the equality of the
  allele-frequency processes started from two type configurations with the same allele
  frequencies.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher

open Domains.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher Finset

/-- With $c = 0$, after a generation the dormant individuals keep their types. -/
example (P : Params) (hc : P.c = 0) {E : Type*} (z : Config P E) :
    (step P z).map Prod.snd = PMF.pure z.2 := by
  have hD : ∀ (μ : Fin P.N → ℕ) (g : Fin P.c ↪ Fin P.M), nextDormant P z.1 z.2 μ g = z.2 := by
    intro μ g
    funext s
    rw [nextDormant_def]
    exact Function.extend_apply' _ _ _ fun ⟨j, _⟩ => absurd j.2 (by omega)
  rw [step_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hD]
  simp only [show ∀ x : Fin P.M → E,
    (germination P).map (fun _ => x) = PMF.pure x from fun x => PMF.map_const _ x,
    PMF.bind_const]

/-- A type configuration in which every active and every dormant individual has type $a$ stays
unchanged after a generation. -/
example (P : Params) {E : Type*} (a : E) :
    step P ((fun _ => a, fun _ => a) : Config P E) = PMF.pure (fun _ => a, fun _ => a) := by
  have hL : ∀ L : List E, (∀ x ∈ L, x = a) → ∀ k : ℕ, L.getD k a = a := by
    intro L hL k
    rw [List.getD_eq_getElem?_getD]
    cases h : L[k]? with
    | none => rfl
    | some x => exact hL x (List.mem_of_getElem? h)
  have hO : ∀ ν : Fin P.N → ℕ, ∀ x ∈ offspringTypes (fun _ : Fin P.N => a) ν, x = a := by
    intro ν x hx
    rw [offspringTypes_def] at hx
    simp only [List.mem_flatMap, List.mem_replicate] at hx
    obtain ⟨_, _, _, rfl⟩ := hx
    rfl
  have hA : ∀ (ν : Fin P.N → ℕ) (g : Fin P.c ↪ Fin P.M),
      nextActive P (fun _ => a) (fun _ => a) ν g = fun _ => a := by
    intro ν g
    funext k
    rw [nextActive_apply]
    refine hL _ (fun x hx => ?_) k
    rcases List.mem_append.1 hx with hx | hx
    · exact hO ν x hx
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      rfl
  have hD : ∀ (μ : Fin P.N → ℕ) (g : Fin P.c ↪ Fin P.M),
      nextDormant P (fun _ => a) (fun _ => a) μ g = fun _ => a := by
    intro μ g
    funext s
    rw [nextDormant_def]
    by_cases hs : ∃ j, g j = s
    · obtain ⟨j, rfl⟩ := hs
      rw [g.injective.extend_apply]
      exact hL _ (hO μ) j
    · exact Function.extend_apply' _ _ _ hs
  rw [step_def]
  simp only [hA, hD]
  simp only [show ∀ x : Config P E,
    (germination P).map (fun _ => x) = PMF.pure x from fun x => PMF.map_const _ x,
    PMF.bind_const]

/-- The parameters with one active individual, one dormant individual and $c = 1$. -/
abbrev swapParams : Params := ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, le_rfl, le_rfl⟩

/-- With one active individual, one dormant individual and $c = 1$, a generation swaps their
types. -/
example {E : Type*} (ξ η : Fin 1 → E) :
    step swapParams ((ξ, η) : Config swapParams E) = PMF.pure (η, ξ) := by
  have hinner : ∀ ν ∈ (parentalSampling swapParams (swapParams.N - swapParams.c)).support,
      ∀ μ ∈ (parentalSampling swapParams swapParams.c).support,
      (germination swapParams).map (fun g =>
        (nextActive swapParams ξ η ν g, nextDormant swapParams ξ η μ g)) = PMF.pure (η, ξ) := by
    intro ν hν μ hμ
    have hν0 : ν 0 = 0 := by simpa using sum_eq_of_mem_support_parentalSampling hν
    have hμ1 : μ 0 = 1 := by simpa using sum_eq_of_mem_support_parentalSampling hμ
    have hnext : ∀ g : Fin swapParams.c ↪ Fin swapParams.M,
        (nextActive swapParams ξ η ν g, nextDormant swapParams ξ η μ g) = (η, ξ) := by
      intro g
      have hg0 : g 0 = 0 := Subsingleton.elim _ _
      refine Prod.ext ?_ ?_
      · funext k
        obtain rfl : k = 0 := Subsingleton.elim _ _
        show nextActive swapParams ξ η ν g 0 = η 0
        rw [nextActive_apply, offspringTypes_def]
        simp [List.finRange_succ, hν0, hg0]
      · funext s
        obtain rfl : s = g 0 := Subsingleton.elim _ _
        show nextDormant swapParams ξ η μ g (g 0) = ξ (g 0)
        rw [nextDormant_def, g.injective.extend_apply, offspringTypes_def]
        simp [List.finRange_succ, hμ1, hg0]
    simp only [hnext]
    exact PMF.map_const _ _
  have hcongr : ∀ (p : PMF (Fin swapParams.N → ℕ))
      {f g : (Fin swapParams.N → ℕ) → PMF (Config swapParams E)},
      (∀ a ∈ p.support, f a = g a) → p.bind f = p.bind g := fun p f g h => by
    rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    exact congrArg p.bindOnSupport (funext fun a => funext fun ha => h a ha)
  rw [step_def]
  dsimp only
  calc _ = (parentalSampling swapParams (swapParams.N - swapParams.c)).bind fun _ =>
        (parentalSampling swapParams swapParams.c).bind fun _ => PMF.pure (η, ξ) :=
        hcongr _ fun ν hν => hcongr _ fun μ hμ => hinner ν hν μ hμ
    _ = PMF.pure (η, ξ) := by simp only [PMF.bind_const]

/-- The parameters with two active individuals, three dormant individuals and $c = 1$. -/
abbrev smallParams : Params := ⟨2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The allele frequencies of `true` in the type configuration with active types `true, false`
and dormant types `true, true, false` are $(1/2, 2/3)$. -/
example :
    alleleFrequencies smallParams true
      ((![true, false], ![true, true, false]) : Config smallParams Bool) = (1 / 2, 2 / 3) := by
  have h1 : #{i | (![true, false] : Fin 2 → Bool) i = true} = 1 := by decide
  have h2 : #{j | (![true, true, false] : Fin 3 → Bool) j = true} = 2 := by decide
  rw [alleleFrequencies_def]
  show (((#{i | (![true, false] : Fin 2 → Bool) i = true} : ℕ) : ℝ) / (2 : ℕ),
    ((#{j | (![true, true, false] : Fin 3 → Bool) j = true} : ℕ) : ℝ) / (3 : ℕ)) = (1 / 2, 2 / 3)
  rw [h1, h2]
  norm_num

/-- The allele frequencies $(1/2, 2/3)$ lie in $I^2 \times I^3$. -/
example : ((1 / 2 : ℝ), (2 / 3 : ℝ)) ∈ frequencyGrid 2 ×ˢ frequencyGrid 3 :=
  ⟨mem_frequencyGrid_iff.2 ⟨1, by norm_num, by norm_num⟩,
    mem_frequencyGrid_iff.2 ⟨2, by norm_num, by norm_num⟩⟩

/-- The number $1/3$ does not lie in $I^2$. -/
example : (1 / 3 : ℝ) ∉ frequencyGrid 2 := by
  rw [mem_frequencyGrid_iff]
  rintro ⟨k, hk, h⟩
  interval_cases k <;> norm_num at h

/-- The allele-frequency processes of `true` started from the type configurations with active
types `true, false` and `false, true`, both with dormant types `true, true, false`, are equal. -/
example (n : ℕ) :
    alleleFrequencyProcess smallParams true
        ((![true, false], ![true, true, false]) : Config smallParams Bool) n =
      alleleFrequencyProcess smallParams true
        ((![false, true], ![true, true, false]) : Config smallParams Bool) n := by
  have h1 : #{i | (![true, false] : Fin 2 → Bool) i = true} =
      #{i | (![false, true] : Fin 2 → Bool) i = true} := by decide
  have h : alleleFrequencies smallParams true
        ((![true, false], ![true, true, false]) : Config smallParams Bool) =
      alleleFrequencies smallParams true
        ((![false, true], ![true, true, false]) : Config smallParams Bool) := by
    rw [alleleFrequencies_def, alleleFrequencies_def]
    exact congrArg (fun k : ℕ => ((k : ℝ) / smallParams.N,
      ((#{j | (![true, true, false] : Fin 3 → Bool) j = true} : ℕ) : ℝ) / smallParams.M)) h1
  rw [alleleFrequencyProcess_eq_frequencyLaw, alleleFrequencyProcess_eq_frequencyLaw, h]

end DomainsTest.Biology.PopulationGenetics.Coalescent.SeedBankWrightFisher
