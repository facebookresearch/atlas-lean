/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
import Mathlib.Tactic.NormNum

/-!
# Tests for genealogies of resampling particle systems

* One generation: for the parent map `![0, 0, 1]` of three children (offspring counts
  `(2, 1, 0)`), `c_N = 2 / 6 = 1 / 3` and `D_N = 2 (2 + 1 / 3) / 18 = 7 / 27`; when every child has
  parent `0`, `c_N = D_N = 1`; when every child is its own parent, `c_N = 0`.
* The time change: when every child has parent `0`, the pair mergers accumulate one unit per
  generation, so `τ_N(5 / 2) = 3` and `τ_N(t) = 1` for `t ≤ 0`; when every child is its own parent
  they never accumulate, and `τ_N(t) = ⊤` for `t > 0`. For parent maps that do not depend on the
  outcome, the time change is a stopping time of every filtration.
* The genealogy merges two particles exactly when their ancestors meet, and stays the partition
  into singletons when every child is its own parent.
* Window sums: `windowSum 1 2 5 = 3`, and an infinite window of ones has an infinite sum.
* Random assignment holds when every child has parent `0` (no other parent map has these
  offspring counts), under any probability measure, so the standing assumption is satisfiable; it
  fails when every child is its own parent, as `id` and the transposition of `Fin 2` have the same
  offspring counts but only `id` occurs.
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy

open Finset MeasureTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy

/-! ### One generation -/

/-- Three children: the first two have parent `0`, the third has parent `1`. -/
def f₀ : Fin 3 → Fin 3 := ![0, 0, 1]

theorem offspring_f₀ : CanningsModel.offspring f₀ = ![2, 1, 0] := by decide

-- `c_N = ((2)_2 + (1)_2 + (0)_2) / (3)_2 = 2 / 6`.
example : pairMergerProb f₀ = 1 / 3 := by
  simp only [pairMergerProb, CanningsModel.pairCount, offspring_f₀, Fin.sum_univ_three]
  norm_num [Nat.descFactorial]

-- `D_N = (3 · 6)⁻¹ · (2 · (2 + (1² + 0²) / 3) + 0 + 0) = 7 / 27`.
example : multipleMergerBound f₀ = 7 / 27 := by
  simp only [multipleMergerBound, offspring_f₀, Fin.sum_univ_three,
    sum_erase_eq_sub (mem_univ _)]
  norm_num [Nat.descFactorial]

-- The bounds `D_N ≤ c_N ≤ 1` of the source.
example : multipleMergerBound f₀ ≤ pairMergerProb f₀ ∧ pairMergerProb f₀ ≤ 1 :=
  ⟨multipleMergerBound_le_pairMergerProb f₀, pairMergerProb_le_one f₀⟩

/-- Every child has parent `0`. -/
def allZero : Fin 3 → Fin 3 := fun _ => 0

theorem offspring_allZero : CanningsModel.offspring allZero = ![3, 0, 0] := by decide

theorem pairMergerProb_allZero : pairMergerProb allZero = 1 := by
  simp only [pairMergerProb, CanningsModel.pairCount, offspring_allZero, Fin.sum_univ_three]
  norm_num [Nat.descFactorial]

-- `D_N = (3 · 6)⁻¹ · 6 · 3 = 1`: three lineages always merge at once.
example : multipleMergerBound allZero = 1 := by
  simp only [multipleMergerBound, offspring_allZero, Fin.sum_univ_three,
    sum_erase_eq_sub (mem_univ _)]
  norm_num [Nat.descFactorial]

theorem offspring_id : CanningsModel.offspring (id : Fin 3 → Fin 3) = ![1, 1, 1] := by decide

theorem pairMergerProb_id : pairMergerProb (id : Fin 3 → Fin 3) = 0 := by
  simp only [pairMergerProb, CanningsModel.pairCount, offspring_id, Fin.sum_univ_three]
  norm_num [Nat.descFactorial]

/-! ### The time change -/

-- One unit of pair mergers per generation: `τ_N(5 / 2) = 3`, the least `s ≥ 1` with `5 / 2 ≤ s`.
example : timeChange (fun _ => allZero) (5 / 2) = 3 := by
  have hsum : ∀ s, ∑ r ∈ range s, pairMergerProb ((fun _ => allZero) r) = s := by
    simp [pairMergerProb_allZero]
  have h3 : timeChange (fun _ => allZero) (5 / 2) ≤ (3 : ℕ) :=
    MeasureTheory.hittingAfter_le_iff.2 ⟨3, ⟨by norm_num, le_rfl⟩, by rw [hsum]; norm_num⟩
  have h2 : ¬timeChange (fun _ => allZero) (5 / 2) ≤ (2 : ℕ) := by
    intro h
    obtain ⟨j, hj, hle⟩ := MeasureTheory.hittingAfter_le_iff.1 h
    rw [hsum, Set.mem_Ici] at hle
    have : (j : ℝ) ≤ 2 := by exact_mod_cast hj.2
    linarith
  refine le_antisymm (by exact_mod_cast h3) ?_
  have h := Order.add_one_le_of_lt (not_le.1 h2)
  exact_mod_cast h

example (A : ℕ → Fin 3 → Fin 3) : timeChange A 0 = 1 := timeChange_of_nonpos A le_rfl

-- No pair mergers at all: the time change is infinite at every positive time.
example {t : ℝ} (ht : 0 < t) : timeChange (fun _ => (id : Fin 3 → Fin 3)) t = ⊤ :=
  (timeChange_eq_top_iff _ t).2 fun _ _ => by simpa [pairMergerProb_id] using ht

-- Parent maps that do not depend on the outcome: the partial sums are constant, so adapted to
-- every filtration, and the time change is a stopping time.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} (f : Filtration ℕ mΩ) (t : ℝ) :
    IsStoppingTime f fun _ : Ω => timeChange (fun _ => allZero) t :=
  isStoppingTime_timeChange (A := fun _ _ => allZero) (fun _ => measurable_const) t

/-! ### The genealogy -/

/-- Four particles per generation: in the first step the particles `0` and `1` have parent `0` and
particle `2` has parent `1`; in the second step every particle has parent `3`. -/
def A₀ : ℕ → Fin 4 → Fin 4 := fun r => if r = 0 then ![0, 0, 1, 2] else fun _ => 3

-- After one step, the first two particles of the sample of three share an ancestor, the third
-- does not.
example : 1 ∈ (genealogy 3 A₀ 1).part 0 ∧ 2 ∉ (genealogy 3 A₀ 1).part 0 := by
  rw [mem_part_genealogy A₀ 1 (by norm_num), mem_part_genealogy A₀ 1 (by norm_num)]
  decide

-- After two steps the whole sample has a common ancestor.
example (i j : Fin 3) : j ∈ (genealogy 3 A₀ 2).part i := by
  rw [mem_part_genealogy A₀ 2 (by norm_num)]
  revert i j
  decide

-- At generation `0` the genealogy is the partition into singletons.
example : genealogy 3 A₀ 0 = ⊥ := genealogy_zero A₀

theorem ancestor_id (m : ℕ) : ancestor (fun _ => (id : Fin 3 → Fin 3)) m = id := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ancestor_succ, ih]; rfl

-- When every child is its own parent, no two particles ever share an ancestor.
example (m : ℕ) (i j : Fin 3) :
    j ∈ (genealogy 3 (fun _ => (id : Fin 3 → Fin 3)) m).part i ↔ i = j := by
  rw [mem_part_genealogy _ m le_rfl, ancestor_id, id, id, (Fin.castLE_injective le_rfl).eq_iff]

/-! ### Window sums -/

-- The steps `2, 3, 4`, from generation `2` to generation `5`.
example : windowSum (fun _ => 1) 2 5 = 3 := by
  rw [show ((2 : ℕ∞) = (2 : ℕ)) by rfl, show ((5 : ℕ∞) = (5 : ℕ)) by rfl, windowSum_coe]
  simp

-- An infinite window of ones.
example : windowSum (fun _ => 1) 0 ⊤ = ⊤ := by
  simp only [windowSum, zero_le, ENat.natCast_lt_top, and_self, ↓reduceIte]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### Random assignment -/

/-- Every child has parent `0`, in a population of `N + 1`. -/
def constZero (N : ℕ) : Fin (N + 1) → Fin (N + 1) := fun _ => 0

/-- `constZero N` is the only parent map with its offspring counts. -/
theorem offspring_eq_constZero_iff {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) :
    CanningsModel.offspring f = CanningsModel.offspring (constZero N) ↔ f = constZero N := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h0 := congrFun h 0
  have hall : (univ.filter fun c => f c = 0) = univ := by
    refine eq_univ_of_card _ ?_
    simpa [CanningsModel.offspring, constZero] using h0
  funext c
  have hc := mem_univ c
  rw [← hall, mem_filter] at hc
  exact hc.2

/-- The model in which every child of every generation has parent `0` satisfies the standing
assumption under every probability measure. -/
theorem randomAssignment_constZero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) :
    RandomAssignment μ (fun (_ : Ω) (_ : ℕ) => constZero N) := by
  classical
  intro s b
  set c : ℝ := if ∀ r ∈ s, constZero N = b r then 1 else 0
  have hind : ({ω : Ω | ∀ r ∈ s, constZero N = b r}.indicator fun _ => (1 : ℝ)) =
      fun _ => c := by
    funext ω
    by_cases h : ∀ r ∈ s, constZero N = b r
    · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | ∀ r ∈ s, constZero N = b r} from h)]
      exact (ite_eq_left h).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | ∀ r ∈ s, constZero N = b r} from h)]
      exact (ite_eq_right h).symm
  rw [hind, condExp_const measurable_const.comap_le c]
  refine Filter.Eventually.of_forall fun _ => ?_
  have hfac : ∀ r ∈ s,
      (if CanningsModel.offspring (constZero N) = CanningsModel.offspring (b r) then
        ((#{f : Fin (N + 1) → Fin (N + 1) |
            CanningsModel.offspring f = CanningsModel.offspring (b r)} : ℕ) : ℝ)⁻¹
      else 0) = if constZero N = b r then 1 else 0 := by
    intro r _
    by_cases hb : constZero N = b r
    · have hcard : #{f : Fin (N + 1) → Fin (N + 1) |
          CanningsModel.offspring f = CanningsModel.offspring (b r)} = 1 := by
        rw [card_eq_one]
        refine ⟨constZero N, ?_⟩
        ext f
        simp [← hb, offspring_eq_constZero_iff]
      simp [hb, hcard]
    · have hne : CanningsModel.offspring (constZero N) ≠ CanningsModel.offspring (b r) :=
        fun h => hb ((offspring_eq_constZero_iff (b r)).1 h.symm).symm
      simp [hb, hne]
  simp only [c]
  rw [prod_congr rfl hfac, prod_boole]

/-- Every child is its own parent: the identity and the transposition of `Fin 2` have the same
offspring counts, but only the identity occurs, so this model is not a random assignment. -/
theorem not_randomAssignment_id {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬RandomAssignment μ (fun (_ : Ω) (_ : ℕ) => (id : Fin 2 → Fin 2)) := by
  intro h
  have h1 := h {0} fun _ => ![1, 0]
  have hne : (id : Fin 2 → Fin 2) ≠ ![1, 0] := by decide
  have hoff : CanningsModel.offspring (id : Fin 2 → Fin 2) = CanningsModel.offspring ![1, 0] := by
    decide
  have hcard : #{f : Fin 2 → Fin 2 | CanningsModel.offspring f = CanningsModel.offspring ![1, 0]}
      = 2 := by
    decide
  simp only [mem_singleton, forall_eq, hne, Set.ofPred_false, Set.indicator_empty,
    prod_singleton, hoff, ↓reduceIte, hcard] at h1
  obtain ⟨ω, hω⟩ := h1.exists
  norm_num at hω

end DomainsTest.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
