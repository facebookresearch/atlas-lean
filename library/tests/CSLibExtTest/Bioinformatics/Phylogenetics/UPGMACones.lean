/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.UPGMACones
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for UPGMA cones

On three taxa `Fin 3` the three maximal chains merge first `{0}` and `{1}`, `{0}` and `{2}`, or
`{1}` and `{2}`, and each UPGMA cone is the set of dissimilarity maps satisfying two inequalities
(`mem_upgmaCone_chain₀₁_iff` and its two companions). A map with a tie, `d 0 1 = d 0 2 < d 1 2`,
lies in two cones; UPGMA can still follow either chain on it, but it does not return the first,
since another tie-breaking merges `{0}` and `{2}` first: the closure in the definition of the cone
matters. A traversal of `{0, 1} | {2}` and its induced vector, the clusters of a chain and its
UPGMA region, and a maximal chain on four taxa that is not a comb chain complete the checks.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Phylogenetics.UPGMACones

open Cslib.Bioinformatics.Phylogenetics.Splits Cslib.Bioinformatics.Phylogenetics.UPGMACones

/-! ### The three maximal chains on three taxa -/

/-- The maximal chain on three taxa merging `{0}` and `{1}` first. -/
def chain₀₁ : ℕ → Finset (Finset (Fin 3)) := fun i =>
  if i = 2 then {{0, 1}, {2}} else if i = 1 then {Finset.univ} else Finset.univ.image ({·})

/-- The maximal chain on three taxa merging `{0}` and `{2}` first. -/
def chain₀₂ : ℕ → Finset (Finset (Fin 3)) := fun i =>
  if i = 2 then {{0, 2}, {1}} else if i = 1 then {Finset.univ} else Finset.univ.image ({·})

/-- The maximal chain on three taxa merging `{1}` and `{2}` first. -/
def chain₁₂ : ℕ → Finset (Finset (Fin 3)) := fun i =>
  if i = 2 then {{1, 2}, {0}} else if i = 1 then {Finset.univ} else Finset.univ.image ({·})

theorem isMaximalChain_chain₀₁ : IsMaximalChain chain₀₁ := by
  refine ⟨by decide, fun i hi hin => ?_⟩
  rw [Fintype.card_fin] at hin
  interval_cases i <;> decide

theorem isMaximalChain_chain₀₂ : IsMaximalChain chain₀₂ := by
  refine ⟨by decide, fun i hi hin => ?_⟩
  rw [Fintype.card_fin] at hin
  interval_cases i <;> decide

theorem isMaximalChain_chain₁₂ : IsMaximalChain chain₁₂ := by
  refine ⟨by decide, fun i hi hin => ?_⟩
  rw [Fintype.card_fin] at hin
  interval_cases i <;> decide

/-- On three taxa every maximal chain is a comb chain. -/
example : IsCombChain chain₀₁ := by
  intro s hs hsn
  rw [Fintype.card_fin] at hsn
  interval_cases s <;> decide

/-- The clusters of `chain₀₁`: the singletons, `{0, 1}` and all three taxa. -/
example : chainClusters chain₀₁ = {{0}, {1}, {2}, {0, 1}, Finset.univ} := by decide

/-! ### Each cone is cut out by two inequalities -/

/-- The average linkage of two singletons is their dissimilarity. -/
theorem avgDist_singleton {α : Type} (d : α → α → ℝ) (a b : α) :
    avgDist d {a} {b} = d a b := by
  simp [avgDist]

/-- For a symmetric `d` the average linkage does not depend on the order of the two clusters. -/
theorem avgDist_swap (d : Fin 3 → Fin 3 → ℝ) (hd : ∀ x y, d x y = d y x)
    (A B : Finset (Fin 3)) : avgDist d A B = avgDist d B A := by
  unfold avgDist
  rw [Finset.sum_comm, mul_comm]
  simp_rw [hd]

/-- The UPGMA cone of `chain₀₁`: `d 0 1` is the least of the three dissimilarities. -/
theorem mem_upgmaCone_chain₀₁_iff (d : Fin 3 → Fin 3 → ℝ) :
    d ∈ upgmaCone chain₀₁ ↔
      IsDissimilarityMap d ∧ d 0 1 ≤ d 0 2 ∧ d 0 1 ≤ d 1 2 := by
  rw [(upgmaCone_polyhedral isMaximalChain_chain₀₁).1, Set.mem_ofPred_eq]
  refine and_congr_right fun hd => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {0} (by decide) {1} (by decide)
      (by decide) (by decide) {0} (by decide) {2} (by decide) (by decide)
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {0} (by decide) {1} (by decide)
      (by decide) (by decide) {1} (by decide) {2} (by decide) (by decide)
  · obtain ⟨hsym, -, -⟩ := hd
    intro i hi hin A hA B hB hAB hABi E hE F hF hEF
    rw [Fintype.card_fin] at hin
    interval_cases i
    · rw [show chain₀₁ (1 + 1) = {{0, 1}, {2}} from rfl] at hA hB hE hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hE with rfl | rfl <;>
        rcases hF with rfl | rfl <;> first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact le_rfl
        | exact (avgDist_swap d hsym _ _).le
    · rw [show chain₀₁ (2 + 1) = {{0}, {1}, {2}} by decide] at hA hB hE hF
      rw [show chain₀₁ 2 = {{0, 1}, {2}} from rfl] at hABi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        rcases hE with rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact absurd hABi (by decide)
        | (simp only [avgDist_singleton]
           linarith [hsym 1 0, hsym 2 0, hsym 2 1, h.1, h.2])

/-- The UPGMA cone of `chain₀₂`: `d 0 2` is the least of the three dissimilarities. -/
theorem mem_upgmaCone_chain₀₂_iff (d : Fin 3 → Fin 3 → ℝ) :
    d ∈ upgmaCone chain₀₂ ↔
      IsDissimilarityMap d ∧ d 0 2 ≤ d 0 1 ∧ d 0 2 ≤ d 1 2 := by
  rw [(upgmaCone_polyhedral isMaximalChain_chain₀₂).1, Set.mem_ofPred_eq]
  refine and_congr_right fun hd => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {0} (by decide) {2} (by decide)
      (by decide) (by decide) {0} (by decide) {1} (by decide) (by decide)
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {0} (by decide) {2} (by decide)
      (by decide) (by decide) {1} (by decide) {2} (by decide) (by decide)
  · obtain ⟨hsym, -, -⟩ := hd
    intro i hi hin A hA B hB hAB hABi E hE F hF hEF
    rw [Fintype.card_fin] at hin
    interval_cases i
    · rw [show chain₀₂ (1 + 1) = {{0, 2}, {1}} from rfl] at hA hB hE hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hE with rfl | rfl <;>
        rcases hF with rfl | rfl <;> first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact le_rfl
        | exact (avgDist_swap d hsym _ _).le
    · rw [show chain₀₂ (2 + 1) = {{0}, {1}, {2}} by decide] at hA hB hE hF
      rw [show chain₀₂ 2 = {{0, 2}, {1}} from rfl] at hABi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        rcases hE with rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact absurd hABi (by decide)
        | (simp only [avgDist_singleton]
           linarith [hsym 1 0, hsym 2 0, hsym 2 1, h.1, h.2])

/-- The UPGMA cone of `chain₁₂`: `d 1 2` is the least of the three dissimilarities. -/
theorem mem_upgmaCone_chain₁₂_iff (d : Fin 3 → Fin 3 → ℝ) :
    d ∈ upgmaCone chain₁₂ ↔
      IsDissimilarityMap d ∧ d 1 2 ≤ d 0 1 ∧ d 1 2 ≤ d 0 2 := by
  rw [(upgmaCone_polyhedral isMaximalChain_chain₁₂).1, Set.mem_ofPred_eq]
  refine and_congr_right fun hd => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {1} (by decide) {2} (by decide)
      (by decide) (by decide) {0} (by decide) {1} (by decide) (by decide)
  · simpa [avgDist_singleton] using h 2 (by norm_num) (by simp) {1} (by decide) {2} (by decide)
      (by decide) (by decide) {0} (by decide) {2} (by decide) (by decide)
  · obtain ⟨hsym, -, -⟩ := hd
    intro i hi hin A hA B hB hAB hABi E hE F hF hEF
    rw [Fintype.card_fin] at hin
    interval_cases i
    · rw [show chain₁₂ (1 + 1) = {{1, 2}, {0}} from rfl] at hA hB hE hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hE with rfl | rfl <;>
        rcases hF with rfl | rfl <;> first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact le_rfl
        | exact (avgDist_swap d hsym _ _).le
    · rw [show chain₁₂ (2 + 1) = {{0}, {1}, {2}} by decide] at hA hB hE hF
      rw [show chain₁₂ 2 = {{1, 2}, {0}} from rfl] at hABi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hE hF
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        rcases hE with rfl | rfl | rfl <;> rcases hF with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hAB
        | exact absurd rfl hEF
        | exact absurd hABi (by decide)
        | (simp only [avgDist_singleton]
           linarith [hsym 1 0, hsym 2 0, hsym 2 1, h.1, h.2])

/-! ### A map in one cone, and a map with a tie -/

/-- A dissimilarity map with `d 0 1 = 1 < d 0 2 = 2 < d 1 2 = 3`. -/
def d₁ : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else ((x : ℕ) + (y : ℕ) : ℝ)

theorem isDissimilarityMap_d₁ : IsDissimilarityMap d₁ := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_⟩ <;> fin_cases x <;>
    (try fin_cases y) <;> norm_num [d₁]

theorem d₁_mem_upgmaCone_chain₀₁ : d₁ ∈ upgmaCone chain₀₁ :=
  (mem_upgmaCone_chain₀₁_iff d₁).mpr ⟨isDissimilarityMap_d₁, by norm_num [d₁], by norm_num [d₁]⟩

example : d₁ ∉ upgmaCone chain₀₂ := fun h => by
  have := ((mem_upgmaCone_chain₀₂_iff d₁).mp h).2.1
  norm_num [d₁] at this

example : d₁ ∉ upgmaCone chain₁₂ := fun h => by
  have := ((mem_upgmaCone_chain₁₂_iff d₁).mp h).2.1
  norm_num [d₁] at this

/-- `d₁` lies in the UPGMA region of the tree of `chain₀₁`. -/
example : d₁ ∈ upgmaRegion (chainClusters chain₀₁) :=
  Set.mem_iUnion₂.mpr ⟨chain₀₁, ⟨isMaximalChain_chain₀₁, rfl⟩, d₁_mem_upgmaCone_chain₀₁⟩

/-- A dissimilarity map with the tie `d 0 1 = d 0 2 = 1 < d 1 2 = 2`. -/
def d₂ : Fin 3 → Fin 3 → ℝ := fun x y =>
  if x = y then 0 else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 2 else 1

theorem isDissimilarityMap_d₂ : IsDissimilarityMap d₂ := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_⟩ <;> fin_cases x <;>
    (try fin_cases y) <;> norm_num [d₂]

theorem d₂_mem_upgmaCone_chain₀₁ : d₂ ∈ upgmaCone chain₀₁ :=
  (mem_upgmaCone_chain₀₁_iff d₂).mpr ⟨isDissimilarityMap_d₂, by norm_num [d₂], by norm_num [d₂]⟩

/-- The tie puts `d₂` on the common boundary of two cones. -/
example : d₂ ∈ upgmaCone chain₀₂ :=
  (mem_upgmaCone_chain₀₂_iff d₂).mpr ⟨isDissimilarityMap_d₂, by norm_num [d₂], by norm_num [d₂]⟩

/-- On `d₂` some run of UPGMA follows `chain₀₁`: it reaches `{0, 1} | {2}`. -/
example : ∃ c, UpgmaReaches d₂ (chain₀₁ 2) c :=
  upgmaReaches_of_mem_upgmaCone isMaximalChain_chain₀₁ d₂_mem_upgmaCone_chain₀₁ (by norm_num)
    (by simp)

/-- But UPGMA does not return `chain₀₁` on `d₂`: breaking the tie the other way merges `{0}` and
`{2}` first, so `d₂` lies in the cone only through the closure. -/
example : ¬ UpgmaReturns d₂ chain₀₁ := by
  intro h
  have hstep := UpgmaReaches.step (d := d₂) (C := {0}) (D := {2}) UpgmaReaches.init
    (by decide) (by decide) (by decide) (by
      intro E hE F hF hEF
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hF
      have hef : e ≠ f := fun h => hEF (by rw [h])
      simp only [avgDist_singleton]
      fin_cases e <;> fin_cases f <;> first | exact absurd rfl hef | norm_num [d₂])
  have := h _ _ hstep
  revert this
  decide

/-! ### Traversals and comb chains -/

/-- A traversal of `{0, 1} | {2}`: the single pair `{0, 2}`. -/
example : IsTraversal ({{0, 1}, {2}} : Finset (Finset (Fin 3))) {s(0, 2)} := by
  refine ⟨by decide, fun z hz => ?_, fun B hB B' hB' hBB' => ?_⟩
  · rw [Finset.mem_singleton] at hz
    exact ⟨{0, 1}, by decide, {2}, by decide, by decide, 0, by decide, 2, by decide, hz⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hB hB'
    rcases hB with rfl | rfl <;> rcases hB' with rfl | rfl
    · exact absurd rfl hBB'
    · exact ⟨s(0, 2), ⟨Finset.mem_singleton_self _, 0, by decide, 2, by decide, rfl⟩,
        fun z hz => Finset.mem_singleton.mp hz.1⟩
    · exact ⟨s(0, 2), ⟨Finset.mem_singleton_self _, 2, by decide, 0, by decide, Sym2.eq_swap⟩,
        fun z hz => Finset.mem_singleton.mp hz.1⟩
    · exact absurd rfl hBB'

/-- Its induced vector is `|{0, 1}| * |{2}| = 2` at the pair `{0, 2}`, in both orders. -/
example : inducedVector ({{0, 1}, {2}} : Finset (Finset (Fin 3))) {s(0, 2)} 0 2 = 2 ∧
    inducedVector ({{0, 1}, {2}} : Finset (Finset (Fin 3))) {s(0, 2)} 2 0 = 2 := by
  have h0 : (∑ B ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3))) with 0 ∈ B, B.card) = 2 := by
    decide
  have h2 : (∑ B ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3))) with 2 ∈ B, B.card) = 1 := by
    decide
  have h02 : s(0, 2) ∈ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  have h20 : s(2, 0) ∈ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  refine ⟨?_, ?_⟩ <;> simp only [inducedVector, h02, h20, h0, h2, ite_true] <;> norm_num

/-- It vanishes off the traversal. -/
example : inducedVector ({{0, 1}, {2}} : Finset (Finset (Fin 3))) {s(0, 2)} 0 1 = 0 := by
  have h01 : s(0, 1) ∉ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  simp only [inducedVector, h01, ite_false]

/-- A maximal chain on four taxa building the balanced tree `((0, 1), (2, 3))`. -/
def chainBalanced : ℕ → Finset (Finset (Fin 4)) := fun i =>
  if i = 3 then {{0, 1}, {2}, {3}} else if i = 2 then {{0, 1}, {2, 3}}
  else if i = 1 then {Finset.univ} else Finset.univ.image ({·})

example : IsMaximalChain chainBalanced := by
  refine ⟨by decide, fun i hi hin => ?_⟩
  rw [Fintype.card_fin] at hin
  interval_cases i <;> decide

/-- It is not a comb chain: `{0, 1} | {2, 3}` has two blocks with two taxa. -/
example : ¬ IsCombChain chainBalanced := fun h =>
  absurd (h 2 (by norm_num) (by simp)) (by decide)

end CSLibExtTest.Bioinformatics.Phylogenetics.UPGMACones
