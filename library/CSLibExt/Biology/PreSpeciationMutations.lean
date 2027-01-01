/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Expected pre-speciation mutations on a duplication–speciation tree

Set-valued Fitch scores and uniform averages of complete optimal labelings on the F-tree.

Source: M. Belcaid, A. Bergeron and G. Poisson, "The evolution of the tape measure protein:
units, duplications and losses", BMC Bioinformatics 12(Suppl 9), S10 (2011), Definition 1,
Problem 1 and Lemmas 1–3, https://doi.org/10.1186/1471-2105-12-s9-s10;
W. M. Fitch (1971) and J. A. Hartigan (1973), for set-valued parsimony.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PreSpeciationMutationsWanted

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.Parsimony
open Tree

/-- The four DNA nucleotides, encoded as `0 = a`, `1 = c`, `2 = g`, `3 = t`. -/
abbrev Nucleotide := Fin 4

/-- The F-tree: motif positions are `A, B, C, D`, and sister leaves are `A, C` and `B, D`.
The root is duplication, and its two children are the speciation vertices. -/
def fTree : Tree (Fin 4) Nucleotide Cost :=
  node unitCost (node unitCost (leaf 0) unitCost (leaf 2))
    unitCost (node unitCost (leaf 1) unitCost (leaf 3))

/-- Allowed leaf states in motif order `x₁, y₁, x₂, y₂`. -/
def leafSets (A B C D : Finset Nucleotide) : Fin 4 → Finset Nucleotide := ![A, B, C, D]

/-- The set-valued Fitch merge, together with the accumulated number of unions. -/
def merge (p q : Finset Nucleotide × ℕ) : Finset Nucleotide × ℕ :=
  if (p.1 ∩ q.1).Nonempty then (p.1 ∩ q.1, p.2 + q.2)
  else (p.1 ∪ q.1, p.2 + q.2 + 1)

/-- Fitch's set-valued calculation on the F-tree; the intermediate sets are `L` and `R`,
and the resulting set is `X`. Singleton leaves are compared with the existing `fitch`. -/
def fitchData (A B C D : Finset Nucleotide) : Finset Nucleotide × ℕ :=
  merge (merge (A, 0) (C, 0)) (merge (B, 0) (D, 0))

/-- The number of union operations in the ambiguous-leaf Fitch calculation. -/
def mutationScore (A B C D : Finset Nucleotide) : ℕ := (fitchData A B C D).2

/-- A complete labeling includes the root, which is absent from `Labeling fTree`. -/
abbrev CompleteLabeling := Nucleotide × Labeling fTree

/-- The four leaf states extracted in motif order from a complete tree labeling. -/
def leafStates (z : CompleteLabeling) : Fin 4 → Nucleotide :=
  ![z.2.1.2.1.1, z.2.2.2.1.1, z.2.1.2.2.1, z.2.2.2.2.1]

/-- Every leaf receives a state from its allowed set; internal states are unrestricted. -/
def Allowed (A B C D : Finset Nucleotide) (z : CompleteLabeling) : Prop :=
  ∀ i, leafStates z i ∈ leafSets A B C D i

/-- Agreement with the finite allowed leaf sets is decidable. -/
instance (A B C D : Finset Nucleotide) (z : CompleteLabeling) :
    Decidable (Allowed A B C D z) :=
  inferInstanceAs (Decidable (∀ i, leafStates z i ∈ leafSets A B C D i))

/-- The number of changes on the two edges from duplication to speciation. -/
def beforeMutations (z : CompleteLabeling) : ℕ :=
  (if z.1 = z.2.1.1 then 0 else 1) + (if z.1 = z.2.2.1 then 0 else 1)

/-- The number of changes on the four edges from speciation to the leaves. -/
def afterMutations (z : CompleteLabeling) : ℕ :=
  (if z.2.1.1 = leafStates z 0 then 0 else 1) +
    (if z.2.2.1 = leafStates z 1 then 0 else 1) +
    (if z.2.1.1 = leafStates z 2 then 0 else 1) +
    (if z.2.2.1 = leafStates z 3 then 0 else 1)

/-- All allowed complete labelings with exactly the Fitch union count in edge changes. -/
def optimalLabelings (A B C D : Finset Nucleotide) : Finset CompleteLabeling :=
  Finset.univ.filter fun z => Allowed A B C D z ∧
    edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ)

/-- `N_b`: for nonempty allowed sets, the uniform average of pre-speciation changes over complete
optimal labelings. If there is no optimal labeling, the value is `0` by totalized division. -/
def expectedBefore (A B C D : Finset Nucleotide) : ℚ :=
  (∑ z ∈ optimalLabelings A B C D, (beforeMutations z : ℚ)) /
    (optimalLabelings A B C D).card

/-- `N_a = N - N_b`: for nonempty allowed sets, the expected number of post-speciation changes. -/
def expectedAfter (A B C D : Finset Nucleotide) : ℚ :=
  (mutationScore A B C D : ℚ) - expectedBefore A B C D

/-- The seven equality-pattern classes, named by their representative motifs. -/
inductive MotifClass where
  | aaaa | aaat | atta | caat | tata | acat | actg
  deriving DecidableEq, Repr

/-- The class of a motif `(x₁, y₁, x₂, y₂)` (leaf positions `0, 1, 2, 3`; sister pairs `(0, 2)` and
`(1, 3)`): `aaaa` if all four states are equal; with two distinct states, `tata` if `x₁ = x₂` and
`y₁ = y₂`, `atta` if `x₁ = y₁` and `x₂ = y₂` or `x₁ = y₂` and `y₁ = x₂`, and `aaat` otherwise; with
three distinct states, `acat` if `x₁ = x₂` or `y₁ = y₂`, and `caat` otherwise; `actg` if all four
states differ. -/
def motifClass (σ : Fin 4 → Nucleotide) : MotifClass :=
  let a := σ 0
  let b := σ 1
  let c := σ 2
  let d := σ 3
  match ({a, b, c, d} : Finset Nucleotide).card with
  | 1 => .aaaa
  | 2 => if a = c ∧ b = d then .tata
    else if (a = b ∧ c = d) ∨ (a = d ∧ b = c) then .atta else .aaat
  | 3 => if a = c ∨ b = d then .acat else .caat
  | _ => .actg

/-- Minimum mutation counts for the seven singleton motif classes. -/
def classScore : MotifClass → ℕ
  | .aaaa => 0
  | .aaat | .tata => 1
  | .atta | .caat | .acat => 2
  | .actg => 3

/-- Numbers of complete optimal labelings for singleton motifs. -/
def classLabelingCount : MotifClass → ℕ
  | .aaaa | .aaat | .caat => 1
  | .atta | .tata => 2
  | .acat => 5
  | .actg => 12

/-- The singleton-class expectations on the two pre-speciation edges. -/
def classExpectedBefore : MotifClass → ℚ
  | .aaaa | .aaat | .atta | .caat => 0
  | .tata => 1
  | .acat => 4 / 5
  | .actg => 2 / 3

/-- The number of allowed leaf assignments in a motif class whose fixed-leaf minimum
mutation count, computed by the existing `fitch`, equals the global ambiguous-leaf minimum. -/
def motifCount (A B C D : Finset Nucleotide) (k : MotifClass) : ℕ :=
  (Finset.univ.filter fun σ : Fin 4 → Nucleotide =>
    (∀ i, σ i ∈ leafSets A B C D i) ∧ motifClass σ = k ∧
      (fitch σ fTree).2 = mutationScore A B C D).card

private def changeCost (a b : Nucleotide) : ℕ := if a = b then 0 else 1

private lemma edgeCost_split (z : CompleteLabeling) :
    edgeCost fTree z.1 z.2 = ((beforeMutations z + afterMutations z : ℕ) : WithTop ℕ) := by
  simp only [fTree, edgeCost, unitCost, MinTropical.untrop_trop, beforeMutations,
    afterMutations, leafStates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> simp_all <;> norm_num

private lemma pair_lower (A C : Finset Nucleotide) (s a c : Nucleotide)
    (ha : a ∈ A) (hc : c ∈ C) :
    (merge (A, 0) (C, 0)).2 +
      (if s ∈ (merge (A, 0) (C, 0)).1 then 0 else 1) ≤
      changeCost s a + changeCost s c := by
  by_cases hi : (A ∩ C).Nonempty
  · simp only [merge, hi, ite_true, zero_add]
    by_cases hs : s ∈ A ∩ C
    · simp [hs]
    · have hh : s ≠ a ∨ s ≠ c := by
        by_contra h
        push Not at h
        exact hs (Finset.mem_inter.mpr ⟨h.1 ▸ ha, h.2 ▸ hc⟩)
      simp only [hs, ite_false, changeCost]
      rcases hh with hsa | hsc
      · simp only [hsa, ite_false]
        omega
      · simp only [hsc, ite_false]
        omega
  · simp only [merge, hi, ite_false, zero_add]
    by_cases hs : s ∈ A ∪ C
    · have hh : s ≠ a ∨ s ≠ c := by
        by_contra h
        push Not at h
        exact hi ⟨s, Finset.mem_inter.mpr ⟨h.1 ▸ ha, h.2 ▸ hc⟩⟩
      simp only [hs, ite_true, changeCost]
      rcases hh with hsa | hsc
      · simp only [hsa, ite_false]
        omega
      · simp only [hsc, ite_false]
        omega
    · have hsa : s ≠ a := fun h => hs (Finset.mem_union_left C (h ▸ ha))
      have hsc : s ≠ c := fun h => hs (Finset.mem_union_right A (h ▸ hc))
      simp [hs, changeCost, hsa, hsc]

private lemma transfer_lower (F : Finset Nucleotide) (r s : Nucleotide) :
    (if r ∈ F then 0 else 1) ≤ changeCost r s + (if s ∈ F then 0 else 1) := by
  by_cases hrs : r = s
  · subst s
    simp [changeCost]
  · simp only [changeCost, hrs, ite_false]
    split_ifs <;> omega

private lemma merge_lower (p q : Finset Nucleotide × ℕ) (s : Nucleotide) :
    (merge p q).2 ≤ p.2 + q.2 +
      (if s ∈ p.1 then 0 else 1) + (if s ∈ q.1 then 0 else 1) := by
  by_cases hi : (p.1 ∩ q.1).Nonempty
  · simp only [merge, hi, ite_true]
    split_ifs <;> omega
  · have hh : ¬(s ∈ p.1 ∧ s ∈ q.1) := fun h =>
      hi ⟨s, Finset.mem_inter.mpr h⟩
    simp only [merge, hi, ite_false]
    by_cases hp : s ∈ p.1 <;> by_cases hq : s ∈ q.1 <;>
      simp only [hp, hq, ite_true, ite_false] <;> simp_all

private lemma score_lower (A B C D : Finset Nucleotide) (z : CompleteLabeling)
    (hz : Allowed A B C D z) :
    (mutationScore A B C D : WithTop ℕ) ≤ edgeCost fTree z.1 z.2 := by
  have hA := hz 0
  have hB := hz 1
  have hC := hz 2
  have hD := hz 3
  simp only [leafSets, leafStates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hA hB hC hD
  have hl := pair_lower A C z.2.1.1 z.2.1.2.1.1 z.2.1.2.2.1 hA hC
  have hr := pair_lower B D z.2.2.1 z.2.2.2.1.1 z.2.2.2.2.1 hB hD
  have htl := transfer_lower (merge (A, 0) (C, 0)).1 z.1 z.2.1.1
  have htr := transfer_lower (merge (B, 0) (D, 0)).1 z.1 z.2.2.1
  have hm := merge_lower (merge (A, 0) (C, 0)) (merge (B, 0) (D, 0)) z.1
  rw [edgeCost_split]
  suffices h : mutationScore A B C D ≤ beforeMutations z + afterMutations z by
    exact WithTop.coe_le_coe.mpr h
  change (merge (merge (A, 0) (C, 0)) (merge (B, 0) (D, 0))).2 ≤
    (changeCost z.1 z.2.1.1 + changeCost z.1 z.2.2.1) +
      (changeCost z.2.1.1 z.2.1.2.1.1 + changeCost z.2.2.1 z.2.2.2.1.1 +
        changeCost z.2.1.1 z.2.1.2.2.1 + changeCost z.2.2.1 z.2.2.2.2.1)
  omega

private lemma merge_nonempty (A C : Finset Nucleotide) (hA : A.Nonempty) :
    (merge (A, 0) (C, 0)).1.Nonempty := by
  by_cases hi : (A ∩ C).Nonempty
  · simp [merge, hi]
  · simpa [merge, hi] using hA.mono (Finset.subset_union_left)

private lemma pair_attains (A C : Finset Nucleotide) (hA : A.Nonempty)
    (hC : C.Nonempty) (s : Nucleotide) (hs : s ∈ (merge (A, 0) (C, 0)).1) :
    ∃ a ∈ A, ∃ c ∈ C, changeCost s a + changeCost s c = (merge (A, 0) (C, 0)).2 := by
  by_cases hi : (A ∩ C).Nonempty
  · simp only [merge, hi, ite_true] at hs ⊢
    obtain ⟨ha, hc⟩ := Finset.mem_inter.mp hs
    exact ⟨s, ha, s, hc, by simp [changeCost]⟩
  · simp only [merge, hi, ite_false] at hs ⊢
    rcases Finset.mem_union.mp hs with ha | hc
    · obtain ⟨c, hc⟩ := hC
      have hsc : s ≠ c := fun h => hi ⟨s, Finset.mem_inter.mpr ⟨ha, h ▸ hc⟩⟩
      exact ⟨s, ha, c, hc, by simp [changeCost, hsc]⟩
    · obtain ⟨a, ha⟩ := hA
      have hsa : s ≠ a := fun h => hi ⟨s, Finset.mem_inter.mpr ⟨h ▸ ha, hc⟩⟩
      exact ⟨a, ha, s, hc, by simp [changeCost, hsa]⟩

private lemma merge_score (p q : Finset Nucleotide × ℕ) :
    (merge p q).2 = p.2 + q.2 + (merge (p.1, 0) (q.1, 0)).2 := by
  by_cases hi : (p.1 ∩ q.1).Nonempty <;> simp [merge, hi]

private lemma optimal_nonempty (A B C D : Finset Nucleotide)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) :
    (optimalLabelings A B C D).Nonempty := by
  let p := merge (A, 0) (C, 0)
  let q := merge (B, 0) (D, 0)
  have hp : p.1.Nonempty := merge_nonempty A C hA
  have hq : q.1.Nonempty := merge_nonempty B D hB
  obtain ⟨r, hr⟩ := merge_nonempty p.1 q.1 hp
  obtain ⟨l, hl, t, ht, hrt⟩ := pair_attains p.1 q.1 hp hq r hr
  obtain ⟨a, ha, c, hc, hlac⟩ := pair_attains A C hA hC l hl
  obtain ⟨b, hb, d, hd, htbd⟩ := pair_attains B D hB hD t ht
  let z : CompleteLabeling := (r, ((l, ((a, PUnit.unit), (c, PUnit.unit))),
    (t, ((b, PUnit.unit), (d, PUnit.unit)))))
  refine ⟨z, ?_⟩
  change z ∈ Finset.univ.filter (fun z => Allowed A B C D z ∧
    edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ))
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro i
    fin_cases i <;> simp [z, leafStates, leafSets, ha, hb, hc, hd]
  · rw [edgeCost_split]
    apply congrArg (fun n : ℕ => (n : WithTop ℕ))
    change (changeCost r l + changeCost r t) +
      (changeCost l a + changeCost t b + changeCost l c + changeCost t d) =
        (merge p q).2
    rw [merge_score]
    change changeCost l a + changeCost l c = p.2 at hlac
    change changeCost t b + changeCost t d = q.2 at htbd
    omega

private lemma cost_of_optimal (A B C D : Finset Nucleotide)
    (Ω : Finset CompleteLabeling) (hΩ : Ω = optimalLabelings A B C D)
    (z : CompleteLabeling) (hz : z ∈ Ω) :
    beforeMutations z + afterMutations z = mutationScore A B C D := by
  have h : Allowed A B C D z ∧
      edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ) := by
    simpa only [hΩ, optimalLabelings, Finset.mem_filter, Finset.mem_univ, true_and] using hz
  rw [edgeCost_split] at h
  exact WithTop.coe_inj.mp h.2

private lemma after_of_optimal (A B C D : Finset Nucleotide)
    (Ω : Finset CompleteLabeling) (hΩ : Ω = optimalLabelings A B C D)
    (z : CompleteLabeling) (hz : z ∈ Ω) :
    (afterMutations z : ℚ) = (mutationScore A B C D : ℚ) - beforeMutations z := by
  have hq := congrArg (fun n : ℕ => (n : ℚ)) (cost_of_optimal A B C D Ω hΩ z hz)
  simp only [Nat.cast_add] at hq
  exact eq_sub_of_add_eq' hq

private lemma expectation_split (A B C D : Finset Nucleotide)
    (hne : (optimalLabelings A B C D).Nonempty) :
    expectedAfter A B C D =
      (∑ z ∈ optimalLabelings A B C D, (afterMutations z : ℚ)) /
        (optimalLabelings A B C D).card := by
  have hd : ((optimalLabelings A B C D).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  rw [Finset.sum_congr rfl (after_of_optimal A B C D _ rfl), Finset.sum_sub_distrib,
    Finset.sum_const]
  simp only [nsmul_eq_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hd]
  rfl

private def buildLabeling (σ : Fin 4 → Nucleotide) (v : Nucleotide × Nucleotide × Nucleotide) :
    CompleteLabeling :=
  (v.1, ((v.2.1, ((σ 0, PUnit.unit), (σ 2, PUnit.unit))),
    (v.2.2, ((σ 1, PUnit.unit), (σ 3, PUnit.unit)))))

private lemma build_injective (σ : Fin 4 → Nucleotide) :
    Function.Injective (buildLabeling σ) := by
  intro v w h
  have hr := congrArg (fun z : CompleteLabeling => z.1) h
  have hl := congrArg (fun z : CompleteLabeling => z.2.1.1) h
  have ht := congrArg (fun z : CompleteLabeling => z.2.2.1) h
  exact Prod.ext hr (Prod.ext hl ht)

private def internalOptimal (σ : Fin 4 → Nucleotide) :
    Finset (Nucleotide × Nucleotide × Nucleotide) :=
  Finset.univ.filter fun v =>
    beforeMutations (buildLabeling σ v) + afterMutations (buildLabeling σ v) =
      mutationScore {σ 0} {σ 1} {σ 2} {σ 3}

private lemma singleton_fitch (σ : Fin 4 → Nucleotide) :
    fitchData {σ 0} {σ 1} {σ 2} {σ 3} = fitch σ fTree := rfl

private lemma build_leaves (σ : Fin 4 → Nucleotide) (v : Nucleotide × Nucleotide × Nucleotide) :
    leafStates (buildLabeling σ v) = σ := by
  funext i
  fin_cases i <;> rfl

private lemma singleton_allowed (σ : Fin 4 → Nucleotide) (z : CompleteLabeling) :
    Allowed {σ 0} {σ 1} {σ 2} {σ 3} z ↔ leafStates z = σ := by
  constructor
  · intro h
    funext i
    have hi := h i
    fin_cases i <;> simpa [leafSets] using hi
  · intro h i
    rw [h]
    fin_cases i <;> simp [leafSets]

open scoped Classical in
private lemma singleton_optimal (σ : Fin 4 → Nucleotide) :
    optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3} =
      (internalOptimal σ).image (buildLabeling σ) := by
  ext z
  simp only [optimalLabelings, Finset.mem_filter, Finset.mem_univ, true_and,
    singleton_allowed, edgeCost_split, Finset.mem_image,
    internalOptimal]
  constructor
  · rintro ⟨hs, hc⟩
    let v := (z.1, z.2.1.1, z.2.2.1)
    have he : buildLabeling σ v = z := by
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      have h2 := congrFun hs 2
      have h3 := congrFun hs 3
      simp only [leafStates, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 h2 h3
      cases z with
      | mk r x =>
        rcases x with ⟨⟨l, ⟨⟨a, ua⟩, ⟨c, uc⟩⟩⟩, ⟨t, ⟨⟨b, ub⟩, ⟨d, ud⟩⟩⟩⟩
        cases ua; cases ub; cases uc; cases ud
        dsimp only at h0 h1 h2 h3
        simp only [buildLabeling, v, h0, h1, h2, h3]
    exact ⟨v, by simpa only [he, Nat.cast_id] using (WithTop.coe_inj.mp hc), he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨build_leaves σ v, WithTop.coe_inj.mpr hv⟩

open scoped Classical in
private lemma singleton_card (σ : Fin 4 → Nucleotide) :
    (optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}).card = (internalOptimal σ).card := by
  rw [singleton_optimal, Finset.card_image_of_injective _ (build_injective σ)]

open scoped Classical in
private lemma singleton_sum (σ : Fin 4 → Nucleotide) :
    (∑ z ∈ optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}, (beforeMutations z : ℚ)) =
      ∑ v ∈ internalOptimal σ, (beforeMutations (buildLabeling σ v) : ℚ) := by
  rw [singleton_optimal, Finset.sum_image (build_injective σ).injOn]

private abbrev singletonStats (σ : Fin 4 → Nucleotide) : Prop :=
  (fitch σ fTree).2 = classScore (motifClass σ) ∧
    (internalOptimal σ).card = classLabelingCount (motifClass σ) ∧
    (∑ v ∈ internalOptimal σ, (beforeMutations (buildLabeling σ v) : ℚ)) =
      (classLabelingCount (motifClass σ) : ℚ) * classExpectedBefore (motifClass σ) ∧
    (classExpectedBefore (motifClass σ) = 0 →
      ∀ v ∈ internalOptimal σ, beforeMutations (buildLabeling σ v) = 0)

private lemma stats_zero : ∀ b c d : Nucleotide, singletonStats ![0, b, c, d] := by
  decide +kernel

private lemma stats_one : ∀ b c d : Nucleotide, singletonStats ![1, b, c, d] := by
  decide +kernel

private lemma stats_two : ∀ b c d : Nucleotide, singletonStats ![2, b, c, d] := by
  decide +kernel

private lemma stats_three : ∀ b c d : Nucleotide, singletonStats ![3, b, c, d] := by
  decide +kernel

private lemma singleton_statistics (σ : Fin 4 → Nucleotide) : singletonStats σ := by
  have he : σ = ![σ 0, σ 1, σ 2, σ 3] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  generalize σ 0 = a
  fin_cases a
  · exact stats_zero _ _ _
  · exact stats_one _ _ _
  · exact stats_two _ _ _
  · exact stats_three _ _ _

private lemma singleton_expected (σ : Fin 4 → Nucleotide) :
    expectedBefore {σ 0} {σ 1} {σ 2} {σ 3} = classExpectedBefore (motifClass σ) := by
  rw [expectedBefore, singleton_card, singleton_sum,
    (singleton_statistics σ).2.1, (singleton_statistics σ).2.2.1]
  have hn : (classLabelingCount (motifClass σ) : ℚ) ≠ 0 := by
    cases motifClass σ <;> norm_num [classLabelingCount]
  exact mul_div_cancel_left₀ _ hn

open scoped Classical in
private lemma singleton_zero (σ : Fin 4 → Nucleotide)
    (Ω : Finset CompleteLabeling)
    (hΩ : Ω = optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}) :
    classExpectedBefore (motifClass σ) = 0 → ∀ z ∈ Ω, beforeMutations z = 0 := by
  intro h z hz
  rw [hΩ, singleton_optimal] at hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  exact (singleton_statistics σ).2.2.2 h v hv

private lemma score_three_cards (A B C D : Finset Nucleotide)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    (hN : mutationScore A B C D = 3) :
    A.card = 1 ∧ B.card = 1 ∧ C.card = 1 ∧ D.card = 1 := by
  have hAC : ¬(A ∩ C).Nonempty := by
    intro hi
    simp only [mutationScore, fitchData, merge, hi, ite_true] at hN
    split_ifs at hN <;> omega
  have hBD : ¬(B ∩ D).Nonempty := by
    intro hi
    simp only [mutationScore, fitchData, merge, hi, hAC, ite_true, ite_false] at hN
    split_ifs at hN <;> omega
  have hLR : ¬((A ∪ C) ∩ (B ∪ D)).Nonempty := by
    intro hi
    simp [mutationScore, fitchData, merge, hAC, hBD, hi] at hN
  have hdAC : Disjoint A C :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hAC)
  have hdBD : Disjoint B D :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hBD)
  have hdLR : Disjoint (A ∪ C) (B ∪ D) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hLR)
  have hc := (Finset.card_le_univ ((A ∪ C) ∪ (B ∪ D)))
  rw [Finset.card_union_of_disjoint hdLR, Finset.card_union_of_disjoint hdAC,
    Finset.card_union_of_disjoint hdBD] at hc
  have ha := Finset.card_pos.mpr hA
  have hb := Finset.card_pos.mpr hB
  have hc' := Finset.card_pos.mpr hC
  have hd := Finset.card_pos.mpr hD
  norm_num [Nucleotide] at hc
  omega

private lemma score_three_expected (A B C D : Finset Nucleotide)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty)
    (hN : mutationScore A B C D = 3) :
    expectedBefore A B C D = 2 / 3 ∧ A.card = 1 ∧ B.card = 1 ∧ C.card = 1 ∧ D.card = 1 := by
  have hh := score_three_cards A B C D hA hB hC hD hN
  refine ⟨?_, hh⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hh.1
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hh.2.1
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hh.2.2.1
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hh.2.2.2
  have hs := (singleton_statistics ![a, b, c, d]).1
  have he := singleton_expected ![a, b, c, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
  rw [he]
  have hscore : classScore (motifClass ![a, b, c, d]) = 3 := by
    rw [← hs]
    change mutationScore {a} {b} {c} {d} = 3
    exact hN
  cases hclass : motifClass ![a, b, c, d] <;>
    simp_all [classScore, classExpectedBefore]

private lemma assignment_lower (A B C D : Finset Nucleotide) (σ : Fin 4 → Nucleotide)
    (hσ : ∀ i, σ i ∈ leafSets A B C D i) :
    mutationScore A B C D ≤ mutationScore {σ 0} {σ 1} {σ 2} {σ 3} := by
  have hne := optimal_nonempty {σ 0} {σ 1} {σ 2} {σ 3}
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
  simp only [optimalLabelings, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
    true_and, singleton_allowed] at hne
  obtain ⟨z, hleaf, hcost⟩ := hne
  have hz : Allowed A B C D z := by
    intro i
    rw [hleaf]
    exact hσ i
  have h := score_lower A B C D z hz
  rw [hcost] at h
  exact WithTop.coe_le_coe.mp h

private lemma optimal_leaf_score (A B C D : Finset Nucleotide)
    (Ω : Finset CompleteLabeling) (hΩ : Ω = optimalLabelings A B C D)
    (z : CompleteLabeling) (hz : z ∈ Ω) :
    mutationScore {leafStates z 0} {leafStates z 1} {leafStates z 2} {leafStates z 3} =
      mutationScore A B C D := by
  have hh : Allowed A B C D z ∧
      edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ) := by
    simpa only [hΩ, optimalLabelings, Finset.mem_filter, Finset.mem_univ, true_and] using hz
  have h₁ := assignment_lower A B C D (leafStates z) hh.1
  have ha := (singleton_allowed (leafStates z) z).mpr rfl
  have h₂ := score_lower {leafStates z 0} {leafStates z 1} {leafStates z 2}
    {leafStates z 3} z ha
  rw [hh.2] at h₂
  exact le_antisymm (WithTop.coe_le_coe.mp h₂) h₁

open scoped Classical in
private lemma optimal_fiber (A B C D : Finset Nucleotide)
    (Ω : Finset CompleteLabeling) (hΩ : Ω = optimalLabelings A B C D)
    (σ : Fin 4 → Nucleotide) :
    Ω.filter (fun z => leafStates z = σ) =
      if (∀ i, σ i ∈ leafSets A B C D i) ∧
        mutationScore {σ 0} {σ 1} {σ 2} {σ 3} = mutationScore A B C D then
        optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3} else ∅ := by
  by_cases hσ : (∀ i, σ i ∈ leafSets A B C D i) ∧
      mutationScore {σ 0} {σ 1} {σ 2} {σ 3} = mutationScore A B C D
  · rw [ite_eq_left hσ]
    ext z
    simp only [Finset.mem_filter, hΩ, optimalLabelings, Finset.mem_univ, true_and,
      singleton_allowed]
    constructor
    · rintro ⟨⟨_, hc⟩, hl⟩
      refine ⟨hl, ?_⟩
      simpa only [hσ.2] using hc
    · rintro ⟨hl, hc⟩
      refine ⟨⟨?_, ?_⟩, hl⟩
      · intro i
        rw [hl]
        exact hσ.1 i
      · simpa only [hσ.2] using hc
  · rw [ite_eq_right hσ]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz, hl⟩ := Finset.mem_filter.mp hz
    have ha : Allowed A B C D z := by
      have h : Allowed A B C D z ∧
          edgeCost fTree z.1 z.2 = (mutationScore A B C D : WithTop ℕ) := by
        simpa only [hΩ, optimalLabelings, Finset.mem_filter, Finset.mem_univ, true_and] using hz
      exact h.1
    apply hσ
    refine ⟨?_, ?_⟩
    · intro i
      simpa only [hl] using ha i
    · simpa only [hl] using optimal_leaf_score A B C D Ω hΩ z hz

private abbrev eligible (A B C D : Finset Nucleotide) (σ : Fin 4 → Nucleotide) : Prop :=
  (∀ i, σ i ∈ leafSets A B C D i) ∧
    mutationScore {σ 0} {σ 1} {σ 2} {σ 3} = mutationScore A B C D

open scoped Classical in
private lemma sum_leaf_assignments (A B C D : Finset Nucleotide)
    (Ω : Finset CompleteLabeling) (hΩ : Ω = optimalLabelings A B C D)
    (f : CompleteLabeling → ℚ) :
    ∑ z ∈ Ω, f z = ∑ σ : Fin 4 → Nucleotide,
      if eligible A B C D σ then
        ∑ z ∈ optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}, f z else 0 := by
  rw [← Finset.sum_fiberwise Ω leafStates f]
  apply Finset.sum_congr rfl
  intro σ _
  rw [optimal_fiber A B C D Ω hΩ σ]
  change (∑ z ∈ (if eligible A B C D σ then
    optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3} else ∅), f z) = _
  split_ifs <;> rfl

private lemma singleton_total (σ : Fin 4 → Nucleotide) :
    (∑ z ∈ optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}, (beforeMutations z : ℚ)) =
      (classLabelingCount (motifClass σ) : ℚ) * classExpectedBefore (motifClass σ) := by
  rw [singleton_sum]
  exact (singleton_statistics σ).2.2.1

open scoped Classical in
private lemma weighted_sum (A B C D : Finset Nucleotide) :
    (∑ z ∈ optimalLabelings A B C D, (beforeMutations z : ℚ)) =
      ∑ σ : Fin 4 → Nucleotide, if eligible A B C D σ then
        (classLabelingCount (motifClass σ) : ℚ) * classExpectedBefore (motifClass σ) else 0 := by
  rw [sum_leaf_assignments A B C D _ rfl]
  simp only [singleton_total]

open scoped Classical in
private lemma weighted_card (A B C D : Finset Nucleotide) :
    ((optimalLabelings A B C D).card : ℚ) =
      ∑ σ : Fin 4 → Nucleotide, if eligible A B C D σ then
        (classLabelingCount (motifClass σ) : ℚ) else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [sum_leaf_assignments A B C D _ rfl]
  simp only [Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one, singleton_card,
    (singleton_statistics _).2.1]

open scoped Classical in
private lemma motif_count_sum (A B C D : Finset Nucleotide) (k : MotifClass) :
    (motifCount A B C D k : ℚ) =
      ∑ σ : Fin 4 → Nucleotide, if eligible A B C D σ ∧ motifClass σ = k then 1 else 0 := by
  rw [motifCount, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply propext
  change ((∀ i, σ i ∈ leafSets A B C D i) ∧ motifClass σ = k ∧
    mutationScore {σ 0} {σ 1} {σ 2} {σ 3} = mutationScore A B C D) ↔ _
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

private lemma eligible_score (A B C D : Finset Nucleotide) (σ : Fin 4 → Nucleotide)
    (he : eligible A B C D σ) :
    classScore (motifClass σ) = mutationScore A B C D := by
  exact (singleton_statistics σ).1.symm.trans he.2

open scoped Classical in
private lemma score_one_sum (A B C D : Finset Nucleotide) (hN : mutationScore A B C D = 1) :
    (∑ z ∈ optimalLabelings A B C D, (beforeMutations z : ℚ)) =
      2 * (motifCount A B C D .tata : ℚ) := by
  rw [weighted_sum, motif_count_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : eligible A B C D σ
  · have hs := (eligible_score A B C D σ he).trans hN
    cases hk : motifClass σ <;>
      simp_all [classScore, classLabelingCount, classExpectedBefore, eligible]
  · simp [he]

open scoped Classical in
private lemma score_one_card (A B C D : Finset Nucleotide) (hN : mutationScore A B C D = 1) :
    ((optimalLabelings A B C D).card : ℚ) =
      2 * (motifCount A B C D .tata : ℚ) + (motifCount A B C D .aaat : ℚ) := by
  rw [weighted_card, motif_count_sum, motif_count_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : eligible A B C D σ
  · have hs := (eligible_score A B C D σ he).trans hN
    cases hk : motifClass σ <;>
      simp_all [classScore, classLabelingCount, eligible]
  · simp [he]

open scoped Classical in
private lemma score_two_sum (A B C D : Finset Nucleotide) (hN : mutationScore A B C D = 2) :
    (∑ z ∈ optimalLabelings A B C D, (beforeMutations z : ℚ)) =
      4 * (motifCount A B C D .acat : ℚ) := by
  rw [weighted_sum, motif_count_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : eligible A B C D σ
  · have hs := (eligible_score A B C D σ he).trans hN
    cases hk : motifClass σ <;>
      simp_all [classScore, classLabelingCount, classExpectedBefore, eligible]; norm_num
  · simp [he]

open scoped Classical in
private lemma score_two_card (A B C D : Finset Nucleotide) (hN : mutationScore A B C D = 2) :
    ((optimalLabelings A B C D).card : ℚ) =
      5 * (motifCount A B C D .acat : ℚ) + 2 * (motifCount A B C D .atta : ℚ) +
        (motifCount A B C D .caat : ℚ) := by
  rw [weighted_card, motif_count_sum, motif_count_sum, motif_count_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : eligible A B C D σ
  · have hs := (eligible_score A B C D σ he).trans hN
    cases hk : motifClass σ <;>
      simp_all [classScore, classLabelingCount, eligible]
  · simp [he]

/-- Expected pre-speciation mutations on the four-leaf F-tree with nonempty ambiguous DNA
leaf sets. The Fitch union count is the attained minimum total edge cost. The uniform labeling
average splits into pre- and post-speciation expectations. Singleton motifs have the seven
listed scores, labeling multiplicities and expectations; in the first four classes every
optimal labeling has all changes after speciation. For general sets, the `N = 1` and `N = 2`
expectations are the motif-count ratios, and `N = 3` gives `2/3` and forces singleton leaves.
Finiteness is supplied by the four-nucleotide state space, and nonempty leaf sets ensure
that the averaging denominator is positive.

Source: M. Belcaid, A. Bergeron and G. Poisson, "The evolution of the tape measure protein:
units, duplications and losses", BMC Bioinformatics 12(Suppl 9), S10 (2011), Definition 1,
Problem 1 and Lemmas 1–3, https://doi.org/10.1186/1471-2105-12-s9-s10;
W. M. Fitch (1971) and J. A. Hartigan (1973), for set-valued parsimony. -/
public theorem expectedPreSpeciationMutations
    (A B C D : Finset Nucleotide)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hD : D.Nonempty) :
    (optimalLabelings A B C D).Nonempty ∧
    (∀ z : CompleteLabeling, Allowed A B C D z →
      (mutationScore A B C D : WithTop ℕ) ≤ edgeCost fTree z.1 z.2) ∧
    (expectedAfter A B C D =
      (∑ z ∈ optimalLabelings A B C D, (afterMutations z : ℚ)) /
        (optimalLabelings A B C D).card) ∧
    (∀ σ : Fin 4 → Nucleotide,
      fitchData {σ 0} {σ 1} {σ 2} {σ 3} = fitch σ fTree ∧
      (fitch σ fTree).2 = classScore (motifClass σ) ∧
      (optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}).card =
        classLabelingCount (motifClass σ) ∧
      expectedBefore {σ 0} {σ 1} {σ 2} {σ 3} = classExpectedBefore (motifClass σ) ∧
      (classExpectedBefore (motifClass σ) = 0 →
        ∀ z ∈ optimalLabelings {σ 0} {σ 1} {σ 2} {σ 3}, beforeMutations z = 0)) ∧
    (mutationScore A B C D = 1 →
      expectedBefore A B C D =
        (2 * (motifCount A B C D .tata : ℚ)) /
          (2 * (motifCount A B C D .tata : ℚ) + (motifCount A B C D .aaat : ℚ))) ∧
    (mutationScore A B C D = 2 →
      expectedBefore A B C D =
        (4 * (motifCount A B C D .acat : ℚ)) /
          (5 * (motifCount A B C D .acat : ℚ) +
            2 * (motifCount A B C D .atta : ℚ) + (motifCount A B C D .caat : ℚ))) ∧
    (mutationScore A B C D = 3 →
      expectedBefore A B C D = 2 / 3 ∧ A.card = 1 ∧ B.card = 1 ∧ C.card = 1 ∧ D.card = 1)
    := by
  have hne := optimal_nonempty A B C D hA hB hC hD
  refine ⟨hne, score_lower A B C D, expectation_split A B C D hne, ?_, ?_, ?_, ?_⟩
  · intro σ
    refine ⟨singleton_fitch σ, (singleton_statistics σ).1, ?_,
      singleton_expected σ, singleton_zero σ _ rfl⟩
    rw [singleton_card]
    exact (singleton_statistics σ).2.1
  · intro hN
    rw [expectedBefore, score_one_sum A B C D hN, score_one_card A B C D hN]
  · intro hN
    rw [expectedBefore, score_two_sum A B C D hN, score_two_card A B C D hN]
  · exact score_three_expected A B C D hA hB hC hD

end WantedExt.Biology.PreSpeciationMutationsWanted
