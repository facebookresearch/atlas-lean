/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.DirectedHam
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.AbsorbPerm
import MathlibExt.GraphTheory.HamiltonCyclePacking.StepSet
import Mathlib.Tactic

/-!
# Turning many permutations into Hamilton cycles with one reserve
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- On at least three vertices the square of a full cycle has no fixed point. -/
theorem IsFullCycle.sq_ne {n : ℕ} (hn : 3 ≤ n) {τ : Equiv.Perm (Fin n)} (h : IsFullCycle τ)
    (x : Fin n) : τ (τ x) ≠ x := by
  intro h2
  have h3 : τ.support = univ := by
    ext y; simpa using h.2 y
  have h4 := h.1.orderOf
  rw [h3, card_univ, Fintype.card_fin] at h4
  have h5 : (τ ^ 2) x = x := by rw [pow_two, Equiv.Perm.mul_apply]; exact h2
  have h6 := (h.1.pow_eq_one_iff (n := 2)).mpr ⟨x, h.2 x, h5⟩
  have h7 := orderOf_dvd_of_pow_eq_one h6
  rw [h4] at h7
  have := Nat.le_of_dvd (by norm_num) h7
  omega

/-- The pairs used by the first `i` permutations. -/
def usedPairs {n : ℕ} (τ : ℕ → Equiv.Perm (Fin n)) (i : ℕ) : Finset (Sym2 (Fin n)) :=
  (range i ×ˢ univ).image fun e => s(e.2, τ e.1 e.2)

/-- A pair is used before stage `i` exactly when it underlies an arc of some permutation `τ j` with
`j < i`. -/
theorem mem_usedPairs {n : ℕ} {τ : ℕ → Equiv.Perm (Fin n)} {i : ℕ} {e : Sym2 (Fin n)} :
    e ∈ usedPairs τ i ↔ ∃ j < i, ∃ x, s(x, τ j x) = e := by
  unfold usedPairs
  rw [mem_image]
  constructor
  · rintro ⟨⟨j, x⟩, h, rfl⟩
    exact ⟨j, by simpa using h, x, rfl⟩
  · rintro ⟨j, hj, x, rfl⟩
    exact ⟨(j, x), by simpa using hj, rfl⟩

/-- Families agreeing before stage `i` have the same set of pairs used before that stage. -/
theorem usedPairs_congr {n : ℕ} {τ τ' : ℕ → Equiv.Perm (Fin n)} {i : ℕ}
    (h : ∀ j < i, τ j = τ' j) : usedPairs τ i = usedPairs τ' i := by
  ext e
  rw [mem_usedPairs, mem_usedPairs]
  exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]

/-- The pairs used before stage `i + 1` are those used before `i` together with the pairs
underlying the arcs of `τ i`. -/
theorem mem_usedPairs_succ {n : ℕ} {τ : ℕ → Equiv.Perm (Fin n)} {i : ℕ} {e : Sym2 (Fin n)} :
    e ∈ usedPairs τ (i + 1) ↔ e ∈ usedPairs τ i ∨ ∃ x, s(x, τ i x) = e := by
  rw [mem_usedPairs, mem_usedPairs]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact .inl ⟨j, hj, h⟩
    · exact .inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

/-- Under the disjointness and arc-retention assumptions, the number of reserve pairs used at a
vertex is bounded by twice the local pivot count plus the incident designations. -/
theorem card_new_pairs_le {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {Ea : Finset (Sym2 (Fin n))}
    {S U Ds : Finset (Fin n)} (hUS : U ⊆ S) (hσ2 : ∀ x, σ (σ x) ≠ x)
    (hEa : ∀ x, s(x, σ x) ∉ Ea)
    (hkeep : ∀ x, x ∉ U → σ x ∉ U → x ∉ Ds → τ x = σ x ∨ τ (σ x) = x) (v : Fin n) :
    #{p | s(v, p) ∈ Ea ∧ ∃ x, s(x, τ x) = s(v, p)} ≤
      2 * #(S ∩ {v, σ v, σ⁻¹ v}) + ((if v ∈ Ds then 1 else 0) + if σ⁻¹ v ∈ Ds then 1 else 0) := by
  classical
  set F : Finset (Fin n) := {p | s(v, p) ∈ Ea ∧ ∃ x, s(x, τ x) = s(v, p)} with hF
  have hinv : σ (σ⁻¹ v) = v := σ.apply_symm_apply v
  have hne : σ v ≠ σ⁻¹ v := fun h => hσ2 (σ⁻¹ v) (by rw [hinv, h])
  have hsub : F ⊆ {τ v, τ⁻¹ v} := by
    intro p hp
    obtain ⟨-, x, hx⟩ := (mem_filter.mp hp).2
    rw [mem_insert, mem_singleton]
    rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (by rw [← h2, h1])
    · exact .inr (by rw [← h2, ← h1]; exact (τ.symm_apply_apply x).symm)
  have hnot1 : σ v ∉ F := fun h => hEa v (mem_filter.mp h).2.1
  have hnot2 : σ⁻¹ v ∉ F := fun h => hEa (σ⁻¹ v) (by
    rw [hinv, Sym2.eq_swap]; exact (mem_filter.mp h).2.1)
  have hk1 : v ∉ U → σ v ∉ U → v ∉ Ds → σ v ∈ ({τ v, τ⁻¹ v} : Finset (Fin n)) := by
    intro h1 h2 h3
    rw [mem_insert, mem_singleton]
    rcases hkeep v h1 h2 h3 with h | h
    · exact .inl h.symm
    · exact .inr (Equiv.Perm.eq_inv_iff_eq.mpr h)
  have hk2 : v ∉ U → σ⁻¹ v ∉ U → σ⁻¹ v ∉ Ds → σ⁻¹ v ∈ ({τ v, τ⁻¹ v} : Finset (Fin n)) := by
    intro h1 h2 h3
    rw [mem_insert, mem_singleton]
    rcases hkeep (σ⁻¹ v) h2 (by rw [hinv]; exact h1) h3 with h | h
    · refine .inr ?_
      rw [hinv] at h
      exact Equiv.Perm.eq_inv_iff_eq.mpr h
    · rw [hinv] at h
      exact .inl h.symm
  have h2c : #({τ v, τ⁻¹ v} : Finset (Fin n)) ≤ 2 := card_le_two
  -- the changed arcs at `v`
  by_cases hU : v ∈ U ∨ σ v ∈ U ∨ σ⁻¹ v ∈ U
  · have h1 : 1 ≤ #(S ∩ {v, σ v, σ⁻¹ v}) := by
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      rcases hU with h | h | h
      · exact ⟨v, mem_inter.mpr ⟨hUS h, by simp⟩⟩
      · exact ⟨σ v, mem_inter.mpr ⟨hUS h, by simp⟩⟩
      · exact ⟨σ⁻¹ v, mem_inter.mpr ⟨hUS h, by simp⟩⟩
    have := (card_le_card hsub).trans h2c
    omega
  · push Not at hU
    obtain ⟨h1, h2, h3⟩ := hU
    by_cases d1 : v ∈ Ds <;> by_cases d2 : σ⁻¹ v ∈ Ds
    · rw [ite_eq_left d1, ite_eq_left d2]
      have := (card_le_card hsub).trans h2c
      omega
    · rw [ite_eq_left d1, ite_eq_right d2]
      have h4 : F ⊆ ({τ v, τ⁻¹ v} : Finset (Fin n)).erase (σ⁻¹ v) := fun p hp =>
        mem_erase.mpr ⟨fun h => hnot2 (h ▸ hp), hsub hp⟩
      have h5 := card_le_card h4
      rw [card_erase_of_mem (hk2 h1 h3 d2)] at h5
      omega
    · rw [ite_eq_right d1, ite_eq_left d2]
      have h4 : F ⊆ ({τ v, τ⁻¹ v} : Finset (Fin n)).erase (σ v) := fun p hp =>
        mem_erase.mpr ⟨fun h => hnot1 (h ▸ hp), hsub hp⟩
      have h5 := card_le_card h4
      rw [card_erase_of_mem (hk1 h1 h2 d1)] at h5
      omega
    · rw [ite_eq_right d1, ite_eq_right d2]
      have h4 : F ⊆ (({τ v, τ⁻¹ v} : Finset (Fin n)).erase (σ v)).erase (σ⁻¹ v) := fun p hp =>
        mem_erase.mpr ⟨fun h => hnot2 (h ▸ hp), mem_erase.mpr ⟨fun h => hnot1 (h ▸ hp), hsub hp⟩⟩
      have h5 := card_le_card h4
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hk2 h1 h3 d2⟩),
        card_erase_of_mem (hk1 h1 h2 d1)] at h5
      omega

/- One merging step. With a random set of pivots the next permutation becomes a Hamilton cycle
with unused reserve pairs. -/
private theorem exists_merge_step {n : ℕ} (hn : 10 ≤ n) {Ea Ec T : Finset (Sym2 (Fin n))}
    {σ : Equiv.Perm (Fin n)} {Ds Z H₀ : Finset (Fin n)} {β τ₀ θ M : ℝ}
    {κ₁ κ' m m' k j c d T₀ : ℕ} (hσ : ∀ x, σ x ≠ x) (hσ2 : ∀ x, σ (σ x) ≠ x)
    (hEa : ∀ x, s(x, σ x) ∉ Ea) (hEc : ∀ x, s(x, σ x) ∉ Ec) (hEaEc : Disjoint Ea Ec)
    (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x) (hDZ : ∀ x ∈ Ds, x ∉ Z ∧ σ x ∉ Z)
    (hup : UpperPairs (fun x y => s(x, y) ∈ Ea) β τ₀) (hβ : 0 ≤ β) (hτ₀ : 0 ≤ τ₀)
    (hlow : ∀ C : Finset (Fin n), c ≤ #C →
      #{v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) < 2 * m' + 2 * (θ * M)} ≤ κ₁)
    (hclose : ∀ X Y : Finset (Fin n), κ' ≤ #X → κ' ≤ #Y →
      2 * T₀ < pairCount (fun x y => s(x, y) ∈ Ec) X Y)
    (hTc : #(Ec ∩ T) ≤ T₀) (hTa : ∀ v ∉ H₀, (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ M)
    (hdeg : ∀ v ∉ Z, d + 3 * #Z ≤ #{p | s(v, p) ∈ Ea ∧ s(v, p) ∉ T})
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hM : 100 * Real.log n ≤ θ * M)
    (hd : 100 * Real.log n ≤ θ * d) (hdn : d + 3 * #Z ≤ n) (hdm : 2 * ((m : ℝ) + 2) ≤ θ * d)
    (hU : 2 * ((k : ℝ) * (c + 2) + c) ≤ θ * (n - 3 * #Z : ℝ)) (hk : 2 * j + 2 ≤ k)
    (hj : 2 * (k * (κ₁ + #H₀)) < 2 ^ j) (hκ0 : 0 < κ₁) (hm0 : 0 < m')
    (hm : 10 * β * (k * (κ₁ + #H₀)) + 6 * τ₀ < m) (hmc : β * c + 2 * τ₀ < m)
    (hm' : 6 * β * (k * (κ₁ + #H₀)) + 7 * τ₀ < m') (hm'' : 5 * β * κ' + 6 * τ₀ < m')
    (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) (hw0 : 0 < ∑ v, w v) :
    ∃ (τ : Equiv.Perm (Fin n)) (S : Finset (Fin n)), IsFullCycle τ ∧
      (∀ x, s(x, τ x) ∉ T ∨ ∃ y, s(y, σ y) = s(x, τ x)) ∧
      (∀ x, (∃ y, s(y, σ y) = s(x, τ x)) ∨ s(x, τ x) ∈ Ea ∨ s(x, τ x) ∈ Ec) ∧
      (∀ v, #{p | s(v, p) ∈ Ea ∧ ∃ x, s(x, τ x) = s(v, p)} ≤ 2 * #(S ∩ {v, σ v, σ⁻¹ v}) +
        ((if v ∈ Ds then 1 else 0) + if σ⁻¹ v ∈ Ds then 1 else 0)) ∧
      #{x | s(x, τ x) ∈ Ec} ≤ #Ds ∧
      ∑ v, w v * Real.exp (2 * #(S ∩ {v, σ v, σ⁻¹ v})) ≤
        (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ) * ∑ v, w v := by
  classical
  have hinv : ∀ v, σ (σ⁻¹ v) = v := fun v => σ.apply_symm_apply v
  -- the sets to be met
  let G₀ : Finset (Fin n) := {p | p ∉ Z ∧ σ p ∉ Z ∧ σ⁻¹ p ∉ Z}
  have hG₀c : ∀ Y : Finset (Fin n), #Y ≤ #(Y ∩ G₀) + 3 * #Z := by
    intro Y
    have h1 : Y ⊆ (Y ∩ G₀) ∪ (Z ∪ (Z.image (fun x => σ⁻¹ x) ∪ Z.image σ)) := by
      intro p hp
      by_cases h : p ∈ G₀
      · exact mem_union_left _ (mem_inter.mpr ⟨hp, h⟩)
      · refine mem_union_right _ ?_
        simp only [G₀, mem_filter, mem_univ, true_and, not_and_or, not_not] at h
        rw [mem_union, mem_union, mem_image, mem_image]
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl ⟨σ p, h, σ.symm_apply_apply p⟩)
        · exact .inr (.inr ⟨σ⁻¹ p, h, hinv p⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_union_le Z (Z.image (fun x => σ⁻¹ x) ∪ Z.image σ)
    have h4 := card_union_le (Z.image (fun x => σ⁻¹ x)) (Z.image σ)
    have h5 : #(Z.image (fun x => σ⁻¹ x)) ≤ #Z := card_image_le
    have h6 : #(Z.image σ) ≤ #Z := card_image_le
    omega
  let Fr : Fin n → Finset (Fin n) := fun v => {p | s(v, p) ∈ Ea ∧ s(v, p) ∉ T}
  let Lo : Option (Fin n) → Finset (Fin n) := fun o =>
    o.elim G₀ fun v => if v ∈ Z then G₀ else Fr v ∩ G₀
  let Hi : Fin n → Finset (Fin n) := fun v =>
    if v ∈ H₀ then ∅ else ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : Finset (Fin n))
  have hG₀n : n ≤ #G₀ + 3 * #Z := by
    have := hG₀c univ
    rwa [card_univ, Fintype.card_fin, univ_inter] at this
  have hLoc : ∀ o, d ≤ #(Lo o) := by
    intro o
    cases o with
    | none => simp only [Lo, Option.elim]; omega
    | some v =>
      simp only [Lo, Option.elim]
      split_ifs with h
      · omega
      · have h1 := hG₀c (Fr v)
        have h2 := hdeg v h
        simp only [Fr] at h1 ⊢
        omega
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    by_contra hno
    push Not at hno
    have := mul_neg_of_pos_of_neg hθ0 hno
    linarith
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_step_set hn hθ0 hθ1 hM Lo Hi
    (by rw [Fintype.card_option, Fintype.card_fin]) (by rw [Fintype.card_fin])
    (fun o => hd.trans (by
      have : (d : ℝ) ≤ #(Lo o) := by exact_mod_cast hLoc o
      gcongr))
    (fun v => by
      simp only [Hi]
      split_ifs with h
      · simpa using hM0
      · exact hTa v h) (fun v => {v, σ v, σ⁻¹ v}) (fun v => card_le_three) w hw hw0
  -- the pivots
  let U : Finset (Fin n) := S ∩ G₀
  let Q : Fin n → Fin n → Prop := fun v p => s(v, p) ∈ Ea ∧ s(v, p) ∉ T
  let Qc : Fin n → Fin n → Prop := fun v p => s(v, p) ∈ Ec ∧ s(v, p) ∉ T
  let A : Set (Fin n) := {v | v ∉ Z}
  have hupQ : UpperPairs Q β τ₀ := hup.mono fun _ _ h => h.1
  have hcloseQ : ∀ X Y : Finset (Fin n), κ' ≤ #X → κ' ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, Qc x y := by
    intro X Y hX hY
    by_contra hno
    push Not at hno
    have h1 := hclose X Y hX hY
    have h2 : pairCount (fun x y => s(x, y) ∈ Ec) X Y ≤ 2 * #(Ec ∩ T) :=
      pairCount_le_of_mem fun x hx y hy h => by
        have h7 := hno x hx y hy
        simp only [Qc, not_and, not_not] at h7
        exact mem_inter.mpr ⟨h, h7 h⟩
    omega
  have hlowQ : ∀ C ⊆ U, c ≤ #C → #{v | #{p ∈ C | Q v p} < 2 * m'} ≤ κ₁ + #H₀ := by
    intro C hC hc
    refine le_trans (card_le_card (t := ({v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) <
      2 * m' + 2 * (θ * M)} : Finset (Fin n)) ∪ H₀) fun v hv => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_right (hlow C hc) _))
    rw [mem_union, mem_filter]
    by_cases h : v ∈ H₀
    · exact .inr h
    · refine .inl ⟨mem_univ _, ?_⟩
      have h1 := (mem_filter.mp hv).2
      have h2 := hS2 v
      simp only [Hi, ite_eq_right h] at h2
      have h3 : #{p ∈ C | s(v, p) ∈ Ea} ≤ #{p ∈ C | Q v p} +
          #(S ∩ ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : Finset (Fin n))) := by
        refine le_trans (card_le_card fun p hp => ?_) (card_union_le _ _)
        obtain ⟨h4, h5⟩ := mem_filter.mp hp
        rw [mem_union, mem_filter, mem_inter, mem_filter]
        by_cases h6 : s(v, p) ∈ T
        · exact .inr ⟨(mem_inter.mp (hC h4)).1, mem_univ _, h5, h6⟩
        · exact .inl ⟨h4, h5, h6⟩
      have h7 : (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) ≤ #{p ∈ C | Q v p} +
          #(S ∩ ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : Finset (Fin n))) := by exact_mod_cast h3
      have h8 : (#{p ∈ C | Q v p} : ℝ) < 2 * m' := by exact_mod_cast h1
      linarith
  have hUA : ∀ p ∈ U, p ∈ A ∧ σ p ∈ A ∧ σ⁻¹ p ∈ A := fun p hp =>
    (mem_filter.mp (mem_inter.mp hp).2).2
  have hdegQ : ∀ v ∈ A, m + 2 ≤ #{p ∈ U | Q v p} := by
    intro v hv
    have h1 := hS1 (some v)
    have h2 := hLoc (some v)
    simp only [Lo, Option.elim, ite_eq_right (show v ∉ Z from hv)] at h1 h2
    have h3 : (d : ℝ) ≤ #(Fr v ∩ G₀) := by exact_mod_cast h2
    have h4 : (m : ℝ) + 2 ≤ #(S ∩ (Fr v ∩ G₀)) := by
      have : θ * d ≤ θ * #(Fr v ∩ G₀) := by gcongr
      linarith
    have h5 : S ∩ (Fr v ∩ G₀) = ({p ∈ U | Q v p} : Finset (Fin n)) := by
      ext p
      simp only [U, Q, Fr, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    rw [h5] at h4
    exact_mod_cast h4
  have hUc : k * (c + 2) + c ≤ #U := by
    have h1 := hS1 none
    simp only [Lo, Option.elim] at h1
    have h2 : ((n : ℝ) - 3 * #Z) ≤ #G₀ := by
      have : (n : ℝ) ≤ #G₀ + 3 * #Z := by exact_mod_cast hG₀n
      linarith
    have h3 : (k : ℝ) * (c + 2) + c ≤ #U := by
      have : θ * ((n : ℝ) - 3 * #Z) ≤ θ * #G₀ := by gcongr
      simp only [U]
      linarith
    exact_mod_cast h3
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hC, hall, hcl⟩ := exists_ham_of_active (Q := Q) (Qc := Qc) (A := A) (U := U)
    (Ds := Ds) (κ := κ₁ + #H₀) (κ' := κ') (m := m) (m' := m') (k := k) (j := j) (c := c) hupQ
    hcloseQ (fun C hC hc => by convert hlowQ C hC hc) hβ hτ₀ (by omega) hσ hUA hDs
    (fun x hx => hDZ x hx) (fun v hv => by convert hdegQ v hv) hUc hk hj hm0
    (by push_cast; exact hm) hmc (by push_cast; exact hm') hm''
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := hC.exists_perm hσ hall hcl
  have hfree : ∀ x, FreePair σ Q A x (τ x) → (∃ y, s(y, σ y) = s(x, τ x)) ∨
      (s(x, τ x) ∈ Ea ∧ s(x, τ x) ∉ T) := by
    rintro x (h | h | ⟨-, -, h | h⟩)
    · exact .inl ⟨x, by rw [h]⟩
    · exact .inl ⟨τ x, by rw [Sym2.eq_swap, ← h]⟩
    · exact .inr h
    · refine .inr ?_
      rw [Sym2.eq_swap]; exact h
  have hQc : ∀ x y, Qc x y ∨ Qc y x → s(x, y) ∈ Ec ∧ s(x, y) ∉ T := by
    rintro x y (h | h)
    · exact h
    · rw [Sym2.eq_swap]; exact h
  refine ⟨τ, S, ⟨t1, t2⟩, fun x => ?_, fun x => ?_, fun v => ?_, ?_, hS3⟩
  · rcases t3 x with h | h
    · exact (hfree x h).symm.imp (fun h => h.2) id
    · exact .inl (hQc _ _ h.2.2).2
  · rcases t3 x with h | h
    · exact (hfree x h).imp id fun h => .inl h.1
    · exact .inr (.inr (hQc _ _ h.2.2).1)
  · exact card_new_pairs_le inter_subset_left hσ2 hEa t4 v
  · refine (card_le_card fun x hx => ?_).trans t5
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    have h1 := (mem_filter.mp hx).2
    rcases hfree x h with ⟨y, h2⟩ | h2
    · exact hEc y (h2 ▸ h1)
    · exact disjoint_left.mp hEaEc h2.1 h1

/-- Under the permutation, designation, load and reserve bounds, the family admits disjoint full
cycles using only the original arcs and the rotation and closing reserves. -/
theorem exists_merged_family {n r : ℕ} (hn : 10 ≤ n) {Ea Ec : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {Z H₀ : Finset (Fin n)}
    {β τ₀ θ M Lmax : ℝ} {κ₁ κ' m m' k j c d T₀ : ℕ} {lD : Fin n → ℕ}
    (hσ : ∀ i < r, ∀ x, σ i x ≠ x) (hσ2 : ∀ i < r, ∀ x, σ i (σ i x) ≠ x)
    (hσd : ∀ i < r, ∀ j < r, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j)
    (hEa : ∀ i < r, ∀ x, s(x, σ i x) ∉ Ea) (hEc : ∀ i < r, ∀ x, s(x, σ i x) ∉ Ec)
    (hEaEc : Disjoint Ea Ec)
    (hDs : ∀ i < r, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x)
    (hDZ : ∀ i < r, ∀ x ∈ Ds i, x ∉ Z ∧ σ i x ∉ Z)
    (hlD : ∀ v, ∑ i ∈ range r, ((if v ∈ Ds i then 1 else 0) +
      if (σ i)⁻¹ v ∈ Ds i then 1 else 0) ≤ lD v)
    (hDT : ∑ i ∈ range r, #(Ds i) ≤ T₀)
    (hup : UpperPairs (fun x y => s(x, y) ∈ Ea) β τ₀) (hβ : 0 ≤ β) (hτ₀ : 0 ≤ τ₀)
    (hlow : ∀ C : Finset (Fin n), c ≤ #C →
      #{v | (#{p ∈ C | s(v, p) ∈ Ea} : ℝ) < 2 * m' + 2 * (θ * M)} ≤ κ₁)
    (hclose : ∀ X Y : Finset (Fin n), κ' ≤ #X → κ' ≤ #Y →
      2 * T₀ < pairCount (fun x y => s(x, y) ∈ Ec) X Y)
    (hLmax : (n : ℝ) * ((1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ)) ^ r ≤ Real.exp Lmax)
    (hTa : ∀ v ∉ H₀, Lmax + lD v ≤ M)
    (hdeg : ∀ v ∉ Z, (d : ℝ) + 3 * #Z + (Lmax + lD v) ≤ #{p | s(v, p) ∈ Ea})
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hM : 100 * Real.log n ≤ θ * M)
    (hd : 100 * Real.log n ≤ θ * d) (hdn : d + 3 * #Z ≤ n) (hdm : 2 * ((m : ℝ) + 2) ≤ θ * d)
    (hU : 2 * ((k : ℝ) * (c + 2) + c) ≤ θ * (n - 3 * #Z : ℝ)) (hk : 2 * j + 2 ≤ k)
    (hj : 2 * (k * (κ₁ + #H₀)) < 2 ^ j) (hκ0 : 0 < κ₁) (hm0 : 0 < m')
    (hm : 10 * β * (k * (κ₁ + #H₀)) + 6 * τ₀ < m) (hmc : β * c + 2 * τ₀ < m)
    (hm' : 6 * β * (k * (κ₁ + #H₀)) + 7 * τ₀ < m') (hm'' : 5 * β * κ' + 6 * τ₀ < m') :
    ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < r, IsFullCycle (τ i)) ∧
      (∀ i < r, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ Ec) ∧
      ∀ i < r, ∀ j < r, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set g := (1 + 2 / (n : ℝ) ^ 2) * Real.exp (20 * θ) with hg
  have hg1 : 1 ≤ g := by
    have h1 : 1 ≤ Real.exp (20 * θ) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ 1 + 2 / (n : ℝ) ^ 2 := by
      have : 0 ≤ 2 / (n : ℝ) ^ 2 := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h2 h1
  suffices h : ∀ i ≤ r, ∃ (τ : ℕ → Equiv.Perm (Fin n)) (L : Fin n → ℕ),
      (∀ j < i, IsFullCycle (τ j)) ∧
      (∀ j < i, ∀ x, (∃ y, s(y, σ j y) = s(x, τ j x)) ∨ s(x, τ j x) ∈ Ea ∨ s(x, τ j x) ∈ Ec) ∧
      (∀ j < i, ∀ j' < i, ∀ x y, s(x, τ j x) = s(y, τ j' y) → j = j' ∧ x = y) ∧
      (∀ v, #{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} ≤ L v +
        ∑ j ∈ range i, ((if v ∈ Ds j then 1 else 0) + if (σ j)⁻¹ v ∈ Ds j then 1 else 0)) ∧
      #(Ec ∩ usedPairs τ i) ≤ ∑ j ∈ range i, #(Ds j) ∧
      ∑ v, Real.exp (L v) ≤ n * g ^ i by
    obtain ⟨τ, -, h1, h2, h3, -⟩ := h r le_rfl
    exact ⟨τ, h1, h2, h3⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => 1, fun _ => 0, by simp, by simp, by simp, fun v => ?_, ?_, ?_⟩
    · have h1 : usedPairs (fun _ => (1 : Equiv.Perm (Fin n))) 0 = ∅ := by simp [usedPairs]
      simp [h1]
    · have h1 : usedPairs (fun _ => (1 : Equiv.Perm (Fin n))) 0 = ∅ := by simp [usedPairs]
      simp [h1]
    · simp
  | succ i ih =>
    intro hi
    obtain ⟨τ, L, t1, t2, t3, t4, t5, t6⟩ := ih (by omega)
    have hir : i < r := by omega
    set T := usedPairs τ i with hT
    have hsub : range i ⊆ range r := range_subset_range.mpr hir.le
    -- the loads
    have hLv : ∀ v, (L v : ℝ) ≤ Lmax := by
      intro v
      have h1 : Real.exp (L v) ≤ ∑ v, Real.exp (L v) :=
        single_le_sum (f := fun v => Real.exp (L v)) (fun _ _ => (Real.exp_pos _).le) (mem_univ v)
      have h2 : (n : ℝ) * g ^ i ≤ n * g ^ r := by gcongr
      exact Real.exp_le_exp.mp (h1.trans (t6.trans (h2.trans hLmax)))
    have hlDv : ∀ v, (∑ j ∈ range i, ((if v ∈ Ds j then 1 else 0) +
        if (σ j)⁻¹ v ∈ Ds j then 1 else 0) : ℕ) ≤ lD v := fun v =>
      (sum_le_sum_of_subset hsub).trans (hlD v)
    have hused : ∀ v, (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ Lmax + lD v := by
      intro v
      have h1 := (t4 v).trans (Nat.add_le_add_left (hlDv v) _)
      have h2 : (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ L v + lD v := by exact_mod_cast h1
      linarith [hLv v]
    obtain ⟨τ₁, S, s1, s2, s3, s4, s5, s6⟩ := exists_merge_step hn (Ea := Ea) (Ec := Ec) (T := T)
      (σ := σ i) (Ds := Ds i) (Z := Z) (H₀ := H₀) (T₀ := T₀) (d := d) (m := m) (m' := m')
      (κ₁ := κ₁) (κ' := κ') (k := k) (j := j) (c := c) (hσ i hir) (hσ2 i hir) (hEa i hir)
      (hEc i hir) hEaEc (hDs i hir) (hDZ i hir) hup hβ hτ₀ hlow hclose
      (t5.trans ((sum_le_sum_of_subset hsub).trans hDT)) (fun v hv => (hused v).trans (hTa v hv))
      (fun v hv => by
        have h1 := hdeg v hv
        have h2 := hused v
        have h3 := card_filter_add_card_filter_not (s := ({p | s(v, p) ∈ Ea} : Finset (Fin n)))
          fun p => s(v, p) ∈ T
        rw [filter_filter, filter_filter] at h3
        have h4 : (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) +
            #{p | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} = #{p | s(v, p) ∈ Ea} := by exact_mod_cast h3
        have h5 : (d : ℝ) + 3 * #Z ≤ #{p | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} := by linarith
        exact_mod_cast h5)
      hθ0 hθ1 hM hd hdn hdm hU hk hj hκ0 hm0 hm hmc hm' hm'' (fun v => Real.exp (L v))
      (fun v => (Real.exp_pos _).le)
      (sum_pos (fun v _ => Real.exp_pos _) ⟨⟨0, by omega⟩, mem_univ _⟩)
    let τ' : ℕ → Equiv.Perm (Fin n) := fun j => if j = i then τ₁ else τ j
    have e1 : ∀ j < i, τ' j = τ j := fun j hj => ite_eq_right (by omega)
    have e2 : τ' i = τ₁ := ite_eq_left rfl
    have hT' : usedPairs τ' i = T := usedPairs_congr e1
    -- a new pair is not an old pair
    have hnew : ∀ x, s(x, τ₁ x) ∉ T := by
      intro x hx
      rcases s2 x with h | ⟨y, hy⟩
      · exact h hx
      · obtain ⟨j', hj', z, hz⟩ := mem_usedPairs.mp hx
        rcases t2 j' hj' z with ⟨y', h⟩ | h | h
        · have := hσd j' (by omega) i hir y' y (by rw [h, hz, hy])
          omega
        · rw [hz, ← hy] at h; exact hEa i hir y h
        · rw [hz, ← hy] at h; exact hEc i hir y h
    refine ⟨τ', fun v => L v + 2 * #(S ∩ {v, σ i v, (σ i)⁻¹ v}), ?_, ?_, ?_, fun v => ?_, ?_, ?_⟩
    · intro j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [e1 j' h]; exact t1 j' h
      · rw [e2]; exact s1
    · intro j' hj' x
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · rw [e1 j' h]; exact t2 j' h x
      · rw [e2]; exact s3 x
    · intro j₁ hj₁ j₂ hj₂ x y hxy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h' | rfl
      · rw [e1 _ h, e1 _ h'] at hxy; exact t3 _ h _ h' x y hxy
      · rw [e1 _ h, e2] at hxy
        exact absurd (mem_usedPairs.mpr ⟨j₁, h, x, hxy⟩) (hnew y)
      · rw [e1 _ h', e2] at hxy
        exact absurd (mem_usedPairs.mpr ⟨j₂, h', y, hxy.symm⟩) (hnew x)
      · rw [e2] at hxy
        refine ⟨rfl, ?_⟩
        rcases Sym2.eq_iff.mp hxy with ⟨h, -⟩ | ⟨h, h'⟩
        · exact h
        · exact absurd (by rw [h', ← h]) (s1.sq_ne (by omega) x)
    · have h1 : ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ' (i + 1)} : Finset (Fin n)) ⊆
          ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : Finset (Fin n)) ∪
            ({p | s(v, p) ∈ Ea ∧ ∃ x, s(x, τ₁ x) = s(v, p)} : Finset (Fin n)) := by
        intro p hp
        obtain ⟨-, h2, h3⟩ := mem_filter.mp hp
        rw [mem_usedPairs_succ, hT', e2] at h3
        rw [mem_union, mem_filter, mem_filter]
        exact h3.imp (fun h => ⟨mem_univ _, h2, h⟩) fun h => ⟨mem_univ _, h2, h⟩
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := t4 v
      have h4 := s4 v
      rw [sum_range_succ]
      beta_reduce
      omega
    · have h1 : Ec ∩ usedPairs τ' (i + 1) ⊆ (Ec ∩ T) ∪
          ({x | s(x, τ₁ x) ∈ Ec} : Finset (Fin n)).image fun x => s(x, τ₁ x) := by
        intro e he
        obtain ⟨h2, h3⟩ := mem_inter.mp he
        rw [mem_usedPairs_succ, hT', e2] at h3
        rw [mem_union, mem_inter, mem_image]
        rcases h3 with h3 | ⟨x, rfl⟩
        · exact .inl ⟨h2, h3⟩
        · exact .inr ⟨x, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩
      rw [sum_range_succ]
      refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add t5 ?_))
      exact card_image_le.trans s5
    · have h1 : ∀ v, Real.exp ((L v + 2 * #(S ∩ {v, σ i v, (σ i)⁻¹ v}) : ℕ) : ℝ) =
          Real.exp (L v) * Real.exp (2 * #(S ∩ {v, σ i v, (σ i)⁻¹ v})) := fun v => by
        rw [← Real.exp_add]; push_cast; rfl
      simp only [h1]
      refine s6.trans ?_
      rw [pow_succ]
      calc g * ∑ v, Real.exp (L v) ≤ g * (n * g ^ i) := by gcongr
        _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
