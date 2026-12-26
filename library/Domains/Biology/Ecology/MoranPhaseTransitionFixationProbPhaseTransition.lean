/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MoranPhaseTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase transition of the birth-death Moran process on undirected graphs

The theorem `fixationProb_phase_transition` proves the extinction and fixation bounds of
Goldberg, Lapinskas and Richerby (arXiv:1804.02293v4, Theorems 42 and 43) and the resulting
fitness trichotomy (Theorem 2). The proof uses their strategy of weighting vertices by degree
layers when the degree potential is small. A product comparison gives both quantitative
bounds for advantageous mutants, and exchanging mutant and resident labels gives the
extinction bound for disadvantageous mutants.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.MoranPhaseTransitionWanted

open Finset
open Domains.Biology.Ecology.BirthDeathMoran
open Domains.Biology.Ecology.DeathBirthMoran (replace)
open Domains.Biology.Ecology.MoranPhaseTransition hiding sum_fitness

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then ((G.degree x : ℝ) * G.degree y)⁻¹ else 0

private noncomputable def cross {V : Type u} (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, w x y

/-! ### Cuts and degree layers -/

section Cuts

variable {w : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem cross_nonneg (hw : ∀ x y, 0 ≤ w x y) (A B : Finset V) :
    0 ≤ cross w A B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => hw x y

omit [Fintype V] [DecidableEq V] in
private theorem cross_symm (hw : ∀ x y, w x y = w y x) (A B : Finset V) :
    cross w A B = cross w B A := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hw x y

omit [Fintype V] [DecidableEq V] in
private theorem cross_mono (hw : ∀ x y, 0 ≤ w x y) {A A' B B' : Finset V}
    (hA : A ⊆ A') (hB : B ⊆ B') : cross w A B ≤ cross w A' B' :=
  (sum_le_sum_of_subset_of_nonneg hA fun x _ _ => sum_nonneg fun y _ => hw x y).trans
    (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hB fun y _ _ => hw x y)

omit [Fintype V] in
omit [Fintype V] in
private theorem cross_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cross w (A ∪ B) C = cross w A C + cross w B C :=
  sum_union h

omit [Fintype V] in
private theorem cross_union_le (hw : ∀ x y, 0 ≤ w x y) (A B C : Finset V) :
    cross w (A ∪ B) C ≤ cross w A C + cross w B C := by
  have heq : A ∪ B = A ∪ (B \ A) := by
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  have hd : Disjoint A (B \ A) :=
    disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
  rw [heq, cross_union_left hd]
  exact add_le_add_right (cross_mono hw sdiff_subset Subset.rfl) _

private noncomputable def badWeight (w : V → V → ℝ) (ℓ : V → ℕ) (x y : V) : ℝ :=
  if ℓ y + 1 < ℓ x then w x y else 0

private noncomputable def raise (ℓ : V → ℕ) (T : Finset V) (q : ℕ) (v : V) : ℕ :=
  if v ∈ T then q + 1 else ℓ v

-- Raising a subset of the current top layer creates bad edges only from the raised
-- vertices to vertices outside the old top layer.
private theorem cross_badWeight_raise_le (hw : ∀ x y, 0 ≤ w x y)
    {ℓ : V → ℕ} {q : ℕ} {P T S : Finset V} (hℓ : ∀ v, ℓ v ≤ q)
    (hP : ∀ v, v ∈ P ↔ ℓ v = q) :
    cross (badWeight w (raise ℓ T q)) S (univ \ S) ≤
      cross (badWeight w ℓ) S (univ \ S) + cross w (S ∩ T) (univ \ P) := by
  have hbound (x y : V) :
      badWeight w (raise ℓ T q) x y ≤
        badWeight w ℓ x y + if x ∈ T ∧ y ∉ P then w x y else 0 := by
    by_cases hnew : raise ℓ T q y + 1 < raise ℓ T q x
    · by_cases hold : ℓ y + 1 < ℓ x
      · have hp : 0 ≤ if x ∈ T ∧ y ∉ P then w x y else 0 := by
          split
          · exact hw x y
          · exact le_rfl
        simpa [badWeight, hnew, hold] using hp
      · have hx : x ∈ T := by
          by_contra h
          have hxq := hℓ x
          by_cases hy : y ∈ T <;> simp [raise, h, hy] at hnew <;> omega
        have hy : y ∉ P := by
          intro h
          have hyq := (hP y).mp h
          by_cases hy : y ∈ T <;> simp [raise, hx, hy, hyq] at hnew
        simp [badWeight, hnew, hold, hx, hy]
    · simp only [badWeight, ite_eq_right hnew]
      apply add_nonneg
      · split <;> first | exact hw x y | exact le_rfl
      · split <;> first | exact hw x y | exact le_rfl
  calc
    _ ≤ cross (badWeight w ℓ) S (univ \ S) +
        cross (fun x y => if x ∈ T ∧ y ∉ P then w x y else 0) S (univ \ S) := by
          simp only [cross, ← sum_add_distrib]
          exact sum_le_sum fun x _ => sum_le_sum fun y _ => hbound x y
    _ ≤ _ := by
      apply add_le_add_right
      have heq : cross (fun x y => if x ∈ T ∧ y ∉ P then w x y else 0) S (univ \ S) =
          cross w (S ∩ T) ((univ \ S) \ P) := by
        have h₁ : S.filter (· ∈ T) = S ∩ T := by ext; simp
        have h₂ : (univ \ S).filter (· ∉ P) = (univ \ S) \ P := by ext; simp [and_comm]
        rw [← h₁, ← h₂, cross, cross, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ T <;> simp [hx, sum_filter]
      rw [heq]
      exact cross_mono hw Subset.rfl (by
        intro y hy
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩)

-- Drop the raised vertices of a violating set. Its cut is paid for by the edges
-- that raising those particular vertices could have added to the bad part.
private theorem trim_layer (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    {ℓ : V → ℕ} {q : ℕ} {P Q R : Finset V} {a K E : ℝ}
    (hK : 0 < K) (hℓ : ∀ v, ℓ v ≤ q) (hP : ∀ v, v ∈ P ↔ ℓ v = q)
    (hgood : ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
      cross (badWeight w ℓ) S (univ \ S) ≤ q / K * cross w S (univ \ S))
    (hcore : ∀ T ⊆ Q, cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P) →
      a < ((R \ T).card : ℝ) → ((R \ T).card : ℝ) ≤ 3 * a →
        E < cross w (R \ T) (R ∩ T))
    (hE : ∀ T ⊆ Q, cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P) →
      cross w (R \ T) (R ∩ T) ≤ E)
    (hRQ : ((R \ Q).card : ℝ) ≤ a) :
    ∃ T ⊆ Q, ((R \ T).card : ℝ) ≤ a ∧
      cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P) ∧
      ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
        cross (badWeight w (raise ℓ T q)) S (univ \ S) ≤
          (q + 1) / K * cross w S (univ \ S) := by
  have hex : ∀ T ⊆ Q, ((R \ T).card : ℝ) ≤ a →
      cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P) →
      ∃ U ⊆ Q, ((R \ U).card : ℝ) ≤ a ∧
        cross w U (Q \ U) ≤ K * cross w (Q \ U) (univ \ P) ∧
        ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
          cross (badWeight w (raise ℓ U q)) S (univ \ S) ≤
            (q + 1) / K * cross w S (univ \ S) := by
    intro T
    induction T using Finset.strongInduction with
    | _ T ih =>
      intro hT hRT hcut
      by_cases h : ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
          cross (badWeight w (raise ℓ T q)) S (univ \ S) ≤
            (q + 1) / K * cross w S (univ \ S)
      · exact ⟨T, hT, hRT, hcut, h⟩
      push Not at h
      obtain ⟨S, hSR, hbad⟩ := h
      have hcost : cross w S (univ \ S) < K * cross w (S ∩ T) (univ \ P) := by
        have hh := cross_badWeight_raise_le hw hℓ hP (T := T) (S := S)
        have hh' := hgood S hSR
        rw [mul_comm K, ← div_lt_iff₀ hK]
        have hsplit : ((q : ℝ) + 1) / K * cross w S (univ \ S) =
            q / K * cross w S (univ \ S) + cross w S (univ \ S) / K := by ring
        rw [hsplit] at hbad
        linarith only [hh, hh', hbad]
      let U := T \ S
      have hUT : U ⊆ T := sdiff_subset
      have hUQ := hUT.trans hT
      have hT' : U ⊂ T := by
        refine ssubset_of_subset_of_ne hUT ?_
        intro heq
        have hST : S ∩ T = ∅ := by
          ext x
          simp only [mem_inter, notMem_empty, iff_false]
          intro ⟨hxS, hxT⟩
          have hxU : x ∈ U := heq ▸ hxT
          exact (mem_sdiff.mp hxU).2 hxS
        have h := cross_nonneg hw S (univ \ S)
        rw [hST, show cross w ∅ (univ \ P) = 0 by simp [cross], mul_zero] at hcost
        exact (not_lt_of_ge h) hcost
      have hQU : Q \ U = (Q \ T) ∪ (S ∩ T) := by
        ext x
        have hx (h : x ∈ T) := hT h
        by_cases hxT : x ∈ T <;> by_cases hxS : x ∈ S <;> simp_all [U]
      have hd : Disjoint (Q \ T) (S ∩ T) :=
        disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
      have hcharge : cross w U (Q \ U) ≤ K * cross w (Q \ U) (univ \ P) := by
        rw [hQU, cross_union_left hd, cross_symm hsym U, cross_union_left hd, mul_add]
        rw [cross_symm hsym T (Q \ T)] at hcut
        apply add_le_add ((cross_mono hw Subset.rfl hUT).trans hcut)
        exact ((cross_mono hw inter_subset_left (by
          intro x hx
          exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)).trans_lt hcost).le
      have hRU : ((R \ U).card : ℝ) ≤ 3 * a := by
        have hu : R \ U ⊆ (R \ T) ∪ (S ∩ R) := by
          intro x hx
          by_cases ht : x ∈ T <;> by_cases hs : x ∈ S <;> simp_all [U]
        have hcard := (card_le_card hu).trans (card_union_le (R \ T) (S ∩ R))
        have hcast : ((R \ U).card : ℝ) ≤ (R \ T).card + (S ∩ R).card := by
          exact_mod_cast hcard
        linarith only [hcast, hRT, hSR]
      have hretain : ((R \ U).card : ℝ) ≤ a := by
        by_contra! hlt
        exact (not_lt_of_ge (hE U hUQ hcharge)) (hcore U hUQ hcharge hlt hRU)
      exact ih U hT' hUQ hretain hcharge
  exact hex Q Subset.rfl hRQ (by simp [cross])

-- There is a layer assignment with few bad edges in every cut that meets the
-- dense core in at most a small fraction of its vertices.
private theorem exists_layers (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    {h : ℕ} (hh : 1 ≤ h) {K D a : ℝ} (hK : 0 < K) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (H : ℕ → Finset V) (hH : Antitone H)
    (hgap : ∀ q, 1 ≤ q → q < h → cross w (H (q + 1)) (univ \ H q) ≤ D)
    (R : Finset V) (hR : R ⊆ H h)
    (hexpand : ∀ X ⊆ R, a < (X.card : ℝ) → (X.card : ℝ) ≤ 3 * a →
      D * (2 * K + 2) ^ h < cross w X (R \ X)) :
    ∃ ℓ : V → ℕ, (∀ v, ℓ v ≤ h) ∧ (∀ v, 0 < ℓ v → v ∈ H 1) ∧
      ((R \ univ.filter (fun v => ℓ v = h)).card : ℝ) ≤ a ∧
      ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
        cross (badWeight w ℓ) S (univ \ S) ≤ h / K * cross w S (univ \ S) := by
  suffices main : ∀ q, 1 ≤ q → q ≤ h →
      ∃ (ℓ : V → ℕ) (P : Finset V),
        (∀ v, ℓ v ≤ q) ∧ (∀ v, v ∈ P ↔ ℓ v = q) ∧
        (∀ v, 0 < ℓ v → v ∈ H 1) ∧ P ⊆ H q ∧
        ((R \ P).card : ℝ) ≤ a ∧ cross w (H q \ P) P ≤ D * (2 * K + 2) ^ q ∧
        ∀ S : Finset V, ((S ∩ R).card : ℝ) ≤ 2 * a →
          cross (badWeight w ℓ) S (univ \ S) ≤ q / K * cross w S (univ \ S) by
    obtain ⟨ℓ, P, hl, hP, hw₁, -, hret, -, hgood⟩ := main h hh le_rfl
    have heq : univ.filter (fun v => ℓ v = h) = P := by ext v; simp [hP]
    exact ⟨ℓ, hl, hw₁, heq ▸ hret, hgood⟩
  intro q
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq₀ hqh
    by_cases hq : q = 0
    · subst q
      let ℓ (v : V) := if v ∈ H 1 then 1 else 0
      refine ⟨ℓ, H 1, ?_, ?_, ?_, Subset.rfl, ?_, ?_, ?_⟩
      · intro v
        dsimp [ℓ]
        split <;> decide
      · intro v
        by_cases hv : v ∈ H 1 <;> simp [ℓ, hv]
      · intro v
        by_cases hv : v ∈ H 1 <;> simp [ℓ, hv]
      · have heq : R \ H 1 = ∅ := by
          ext x
          simp only [mem_sdiff, notMem_empty, iff_false]
          exact fun hx => hx.2 (hR.trans (hH hh) hx.1)
        simpa [heq] using ha
      · simp only [zero_add, sdiff_self, bot_eq_empty, cross, sum_empty, pow_one]
        positivity
      · intro S _
        have hzero (x y : V) : badWeight w ℓ x y = 0 := by
          have hle : ℓ x ≤ 1 := by dsimp [ℓ]; split <;> decide
          exact ite_eq_right (by omega)
        simp only [hzero, cross, sum_const_zero]
        exact mul_nonneg (by positivity) (cross_nonneg hw _ _)
    have hq₁ : 1 ≤ q := by omega
    obtain ⟨ℓ, P, hl, hP, hw₁, hPH, hret, hcut, hgood⟩ := ih hq₁ (by omega)
    let Q := P ∩ H (q + 1)
    have hQP : Q ⊆ P := inter_subset_left
    have hQH : Q ⊆ H (q + 1) := inter_subset_right
    have hRH : R ⊆ H (q + 1) := hR.trans (hH hqh)
    have hRQ : R \ Q = R \ P := by
      ext x
      have hx (h : x ∈ R) := hRH h
      simp only [Q, mem_sdiff, mem_inter]
      tauto
    have hgap' : cross w Q (univ \ P) ≤ D * (2 * K + 2) ^ q + D := by
      have heq : univ \ P = (H q \ P) ∪ (univ \ H q) := by
        ext x
        have hx (h : x ∈ P) := hPH h
        simp only [mem_sdiff, mem_univ, true_and, mem_union]
        tauto
      rw [heq, cross_symm hsym Q]
      apply (cross_union_le hw _ _ _).trans
      refine add_le_add ((cross_mono hw Subset.rfl hQP).trans hcut) ?_
      rw [cross_symm hsym]
      exact (cross_mono hw hQH Subset.rfl).trans (hgap q hq₁ (by omega))
    have htop (T : Finset V) (hT : T ⊆ Q)
        (hcharge : cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P)) :
        cross w (H (q + 1) \ T) T ≤ D * (2 * K + 2) ^ (q + 1) := by
      have heq : H (q + 1) \ T = (H (q + 1) \ P) ∪ (Q \ T) := by
        ext x
        have hx (h : x ∈ T) := hQP (hT h)
        simp only [Q, mem_sdiff, mem_union, mem_inter]
        tauto
      rw [heq]
      apply (cross_union_le hw _ _ _).trans
      have hleft : cross w (H (q + 1) \ P) T ≤ D * (2 * K + 2) ^ q :=
        (cross_mono hw (by
          intro x hx
          exact mem_sdiff.mpr ⟨hH (Nat.le_succ q) (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
          (hT.trans hQP)).trans hcut
      have hright : cross w (Q \ T) T ≤ K * (D * (2 * K + 2) ^ q + D) := by
        rw [cross_symm hsym]
        exact hcharge.trans (mul_le_mul_of_nonneg_left
          ((cross_mono hw sdiff_subset Subset.rfl).trans hgap') hK.le)
      have hpow : 1 ≤ (2 * K + 2) ^ q := one_le_pow₀ (show 1 ≤ 2 * K + 2 by linarith)
      rw [pow_succ]
      have hD' : D ≤ D * (2 * K + 2) ^ q := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hD
      calc
        _ ≤ D * (2 * K + 2) ^ q + K * (D * (2 * K + 2) ^ q + D) := add_le_add hleft hright
        _ ≤ D * (2 * K + 2) ^ q + K * (2 * (D * (2 * K + 2) ^ q)) := by
          gcongr
          linarith only [hD']
        _ ≤ _ := by
          have hp : 0 ≤ D * (2 * K + 2) ^ q := mul_nonneg hD (by positivity)
          nlinarith only [hp]
    have htop' (T : Finset V) (hT : T ⊆ Q)
        (hcharge : cross w T (Q \ T) ≤ K * cross w (Q \ T) (univ \ P)) :
        cross w (R \ T) (R ∩ T) ≤ D * (2 * K + 2) ^ h := by
      refine ((cross_mono hw ?_ inter_subset_right).trans (htop T hT hcharge)).trans ?_
      · intro x hx
        exact mem_sdiff.mpr ⟨hRH (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hqh) hD
    obtain ⟨T, hT, hret', hcharge, hgood'⟩ :=
      trim_layer hw hsym hK hl hP hgood (R := R)
        (fun T _ _ hlt hu => by
          have heq : R \ (R \ T) = R ∩ T := by
            ext v
            simp only [mem_sdiff, mem_inter]
            tauto
          simpa only [heq] using hexpand (R \ T) sdiff_subset hlt hu)
        htop' (hRQ ▸ hret)
    refine ⟨raise ℓ T q, T, ?_, ?_, ?_, hT.trans hQH, hret', htop T hT hcharge, ?_⟩
    · intro v
      dsimp [raise]
      split
      · exact le_rfl
      · exact (hl v).trans (Nat.le_succ q)
    · intro v
      by_cases hv : v ∈ T
      · simp [raise, hv]
      · have hne : ℓ v ≠ q + 1 := by have := hl v; omega
        simp [raise, hv, hne]
    · intro v hv
      by_cases hvt : v ∈ T
      · exact hH (by omega : 1 ≤ q + 1) (hQH (hT hvt))
      · exact hw₁ v (by simpa [raise, hvt] using hv)
    · simpa only [Nat.cast_succ] using hgood'

end Cuts

/-! ### A product comparison for the fixation probability -/

private noncomputable def weightedPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, f v / G.degree v

private noncomputable def failureProduct (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (β : ℝ) (S : Finset V) : ℝ :=
  ∏ v ∈ S, (1 - β * (f v / G.degree v))

omit [DecidableEq V] in
private theorem edgeWeight_nonneg (x y : V) : 0 ≤ edgeWeight G x y := by
  unfold edgeWeight
  split <;> positivity

omit [DecidableEq V] in
private theorem edgeWeight_symm (x y : V) : edgeWeight G x y = edgeWeight G y x := by
  simp only [edgeWeight, G.adj_comm x y, mul_comm (G.degree x : ℝ)]

omit [DecidableEq V] in
private theorem failureProduct_le_exp {f : V → ℝ} {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hf : ∀ v, f v / G.degree v ∈ Set.Icc (0 : ℝ) 1) (S : Finset V) :
    failureProduct G f β S ≤ Real.exp (-β * weightedPotential G f S) := by
  rw [weightedPotential, mul_sum, Real.exp_sum]
  classical
  induction S using Finset.induction_on with
  | empty => simp [failureProduct]
  | insert v S hv ih =>
    rw [failureProduct, prod_insert hv, prod_insert hv]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-β * (f v / G.degree v))]) ih
      (prod_nonneg fun x _ => by
        linarith [hβ.2, mul_le_mul_of_nonneg_left (hf x).2 hβ.1.le])
      (Real.exp_pos _).le

-- The product gives a lower comparison function after a correction by the degree potential.
-- Above the range of the weighted drift estimate, the product is already exponentially small.
private theorem fixationProbFrom_ge_product (hG : G.Connected) {r β F ε : ℝ}
    (hr : 1 < r) (hβ : β ∈ Set.Ioo 0 1) (hε : 0 ≤ ε)
    {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0 : ℝ) F)
    (hw : ∀ v, f v / G.degree v ≤ 1)
    (hvalid : ∀ S : Finset V,
      cross (fun x y => edgeWeight G x y * f x) S (univ \ S) ≤
        r * (1 - β) * cross (fun x y => edgeWeight G x y * f y) S (univ \ S) ∨
        Real.exp (-β * weightedPotential G f S) * (β * (F / (1 - β))) ≤ ε * (r - 1))
    (S : Finset V) :
    1 - failureProduct G f β S - ε * (potential G univ - potential G S) ≤
      fixationProbFrom G (fun _ => r) (fun _ => 1) S := by
  let : Nonempty V := hG.nonempty
  have hr₀ : 0 < r := by linarith
  let q (v : V) := 1 - β * (f v / G.degree v)
  have hq' (v : V) : 1 - β ≤ q v := by
    dsimp [q]
    linarith [mul_le_mul_of_nonneg_left (hw v) hβ.1.le]
  have hq (v : V) : 0 < q v := (sub_pos.mpr hβ.2).trans_le (hq' v)
  let g (T : Finset V) := 1 - failureProduct G f β T - ε * (potential G univ - potential G T)
  refine le_fixationProbFrom_of_subharmonic hG (fun _ => hr₀) (fun _ => one_pos)
    (h := g) ?_ ?_ (fun T _ _ => ?_) S
  · have hpot : 0 ≤ potential G (univ : Finset V) := sum_nonneg fun v _ => by positivity
    simpa [g, failureProduct, potential_empty] using neg_nonpos.mpr (mul_nonneg hε hpot)
  · have hprod : 0 ≤ failureProduct G f β (univ : Finset V) :=
      prod_nonneg fun v _ => (hq v).le
    dsimp [g]
    linarith
  · let p := failureProduct G f β T
    have hp : 0 ≤ p := prod_nonneg fun v _ => (hq v).le
    have hW := sum_fitness_pos (fun _ => hr₀)
      (fun _ => one_pos) T
    have hβp : 0 ≤ β * p := mul_nonneg hβ.1.le hp
    have hstep (x y : V) (hx : x ∈ T) (hy : y ∉ T) :
        r * dispersal G x y * (g (insert y T) - g T) +
          1 * dispersal G y x * (g (T.erase x) - g T) =
        edgeWeight G x y * (β * p * (r * f y - f x / q x) + ε * (r - 1)) := by
      have hin : failureProduct G f β (insert y T) = q y * p := prod_insert hy
      have hout : failureProduct G f β (T.erase x) = p / q x :=
        (eq_div_iff (hq x).ne').mpr (prod_erase_mul (s := T) (f := q) hx)
      dsimp only [g]
      rw [hin, hout, potential_insert hy, potential_erase hx]
      change r * dispersal G x y * ((1 - q y * p - ε * _) - (1 - p - ε * _)) +
        1 * dispersal G y x * ((1 - p / q x - ε * _) - (1 - p - ε * _)) = _
      by_cases ha : G.Adj x y
      · rw [dispersal_of_adj ha, dispersal_of_adj ha.symm, edgeWeight, ite_eq_left ha]
        have hx₀ : (G.degree x : ℝ) ≠ 0 := by
          exact_mod_cast ((G.degree_pos_iff_exists_adj x).mpr ⟨y, ha⟩).ne'
        have hy₀ : (G.degree y : ℝ) ≠ 0 := by
          exact_mod_cast ((G.degree_pos_iff_exists_adj y).mpr ⟨x, ha.symm⟩).ne'
        have hqx : (1 - β * (f x / G.degree x)) ≠ 0 := (hq x).ne'
        dsimp only [q]
        have hd : -(β * f x) + G.degree x ≠ 0 := by
          have he : q x * G.degree x = G.degree x - β * f x := by
            dsimp [q]
            field_simp
          have hpos := mul_pos (hq x) (by positivity : (0 : ℝ) < G.degree x)
          linarith only [he, hpos]
        field_simp [hx₀, hy₀, hqx]
        ring_nf
        field_simp [hd]
        ring
      · have hxy : x ≠ y := fun h => hy (h ▸ hx)
        rw [dispersal_eq_zero hxy ha, dispersal_eq_zero hxy.symm (fun h => ha h.symm),
          edgeWeight, ite_eq_right ha]
        simp
    have hsum (x y : V) :
        edgeWeight G x y * (β * p * (r * f y - f x / q x) + ε * (r - 1)) =
        β * p * (r * (edgeWeight G x y * f y) - edgeWeight G x y * f x / q x) +
          ε * (r - 1) * edgeWeight G x y := by ring
    rw [← sub_nonneg, sum_transitionMatrix_mul_sub (fun _ => hr₀) (fun _ => one_pos)]
    apply div_nonneg _ hW.le
    have hrewrite :
        (∑ x ∈ T, ∑ y ∈ univ \ T, (r * dispersal G x y * (g (insert y T) - g T) +
          1 * dispersal G y x * (g (T.erase x) - g T))) =
        ∑ x ∈ T, ∑ y ∈ univ \ T, (β * p *
          (r * (edgeWeight G x y * f y) - edgeWeight G x y * f x / q x) +
            ε * (r - 1) * edgeWeight G x y) :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
        (hstep x y hx (mem_sdiff.mp hy).2).trans (hsum x y)
    rw [hrewrite]
    simp_rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
    change 0 ≤ β * p * (r * cross (fun x y => edgeWeight G x y * f y) T (univ \ T) -
      cross (fun x y => edgeWeight G x y * f x / q x) T (univ \ T)) +
      ε * (r - 1) * cross (edgeWeight G) T (univ \ T)
    rcases hvalid T with hgood | hlarge
    · have hterm :
          cross (fun x y => edgeWeight G x y * f x / q x) T (univ \ T) ≤
            cross (fun x y => edgeWeight G x y * f x) T (univ \ T) / (1 - β) := by
        simp only [cross, sum_div]
        exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
          div_le_div_of_nonneg_left (mul_nonneg (edgeWeight_nonneg x y) (hf x).1)
            (sub_pos.mpr hβ.2) (hq' x)
      have hb := (div_le_iff₀ (sub_pos.mpr hβ.2)).mpr
        (show cross (fun x y => edgeWeight G x y * f x) T (univ \ T) ≤
          (r * cross (fun x y => edgeWeight G x y * f y) T (univ \ T)) * (1 - β) by
          convert hgood using 1; ring)
      exact add_nonneg (mul_nonneg hβp (sub_nonneg.mpr (hterm.trans hb)))
        (mul_nonneg (mul_nonneg hε (sub_nonneg.mpr hr.le))
          (sum_nonneg fun x _ => sum_nonneg fun y _ => edgeWeight_nonneg x y))
    · have hp' := failureProduct_le_exp hβ
        (fun v => ⟨div_nonneg (hf v).1 (by positivity), hw v⟩) T
      have hF : 0 ≤ F := ((hf (Classical.choice hG.nonempty)).1).trans
        (hf (Classical.choice hG.nonempty)).2
      have hcoeff : β * p * (F / (1 - β)) ≤ ε * (r - 1) := by
        calc β * p * (F / (1 - β)) = p * (β * (F / (1 - β))) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hp'
            (mul_nonneg hβ.1.le (div_nonneg hF (sub_nonneg.mpr hβ.2.le)))).trans hlarge
      have hlower :
          β * p * cross (fun x y => edgeWeight G x y * f x / q x) T (univ \ T) ≤
            ε * (r - 1) * cross (edgeWeight G) T (univ \ T) := by
        simp only [cross, mul_sum]
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        calc β * p * (edgeWeight G x y * f x / q x)
            = (β * p * (f x / q x)) * edgeWeight G x y := by ring
          _ ≤ (β * p * (F / (1 - β))) * edgeWeight G x y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (hf x).1
                (sub_pos.mpr hβ.2) (hq' x)).trans
                (div_le_div_of_nonneg_right (hf x).2 (sub_nonneg.mpr hβ.2.le))) hβp)
              (edgeWeight_nonneg x y)
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (edgeWeight_nonneg x y)
      have hpos : 0 ≤ β * p * (r * cross (fun x y => edgeWeight G x y * f y) T (univ \ T)) :=
        mul_nonneg hβp (mul_nonneg hr₀.le (sum_nonneg fun x _ => sum_nonneg fun y _ =>
          mul_nonneg (edgeWeight_nonneg x y) (hf y).1))
      linarith only [hlower, hpos]

/-! ### Assigning weights on a connected graph -/

section Degrees

variable [Nontrivial V]

private noncomputable def adjacency (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

private noncomputable def degreeIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (x : V) : ℝ :=
  ∑ y ∈ A, adjacency G x y

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private theorem adjacency_nonneg (x y : V) : 0 ≤ adjacency G x y := by
  unfold adjacency
  split <;> norm_num

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private theorem adjacency_symm (x y : V) : adjacency G x y = adjacency G y x := by
  simp only [adjacency, G.adj_comm x y]

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private theorem degreeIn_le_card (A : Finset V) (x : V) : degreeIn G A x ≤ A.card := by
  unfold degreeIn
  calc
    _ ≤ ∑ _y ∈ A, (1 : ℝ) := sum_le_sum fun y _ => by unfold adjacency; split <;> norm_num
    _ = _ := by simp

omit [DecidableEq V] [Nontrivial V] in
private theorem degreeIn_univ (x : V) : degreeIn G univ x = G.degree x := by
  simp only [degreeIn, adjacency, sum_boole, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]

omit [DecidableEq V] [Nontrivial V] in
private theorem degree_le_card (x : V) : (G.degree x : ℝ) ≤ Fintype.card V := by
  simpa only [degreeIn_univ, card_univ] using degreeIn_le_card (G := G) univ x

omit [DecidableEq V] [Nontrivial V] in
private theorem degreeIn_le_degree (A : Finset V) (x : V) : degreeIn G A x ≤ G.degree x := by
  rw [← degreeIn_univ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => adjacency_nonneg x y

omit [DecidableEq V] in
private theorem card_le_mul_potential (hG : G.Connected) {A : Finset V} {d : ℝ}
    (hA : ∀ v ∈ A, (G.degree v : ℝ) ≤ d) : (A.card : ℝ) ≤ d * potential G A := by
  rw [potential, mul_sum]
  calc
    _ = ∑ _v ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun v hv => by
      have hp : (0 : ℝ) < G.degree v := by
        exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
      rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
      exact hA v hv

omit [DecidableEq V] [Nontrivial V] in
private theorem potential_nonneg (A : Finset V) : 0 ≤ potential G A :=
  sum_nonneg fun _ _ => by positivity

omit [DecidableEq V] [Nontrivial V] in
private theorem potential_le_univ (A : Finset V) : potential G A ≤ potential G univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

-- A cut between two degree ranges is small when their degree thresholds are far apart.
omit [DecidableEq V] in
private theorem cross_le_of_degree_bounds (hG : G.Connected) {A B : Finset V} {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 < e) (hA : ∀ x ∈ A, (G.degree x : ℝ) ≤ d)
    (hB : ∀ y ∈ B, e ≤ (G.degree y : ℝ)) :
    cross (edgeWeight G) A B ≤ d * potential G univ / e := by
  calc
    _ ≤ ∑ _x ∈ A, (1 / e) := sum_le_sum fun x _ => by
      have hx : (0 : ℝ) < G.degree x := by
        exact_mod_cast hG.preconnected.degree_pos_of_nontrivial x
      calc
        _ ≤ ∑ y ∈ B, (G.degree x : ℝ)⁻¹ * (adjacency G x y * e⁻¹) := by
          refine sum_le_sum fun y hy => ?_
          by_cases ha : G.Adj x y
          · simp only [edgeWeight, adjacency, ite_eq_left ha, mul_inv, one_mul]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ he (hB y hy)) (by positivity)
          · simp [edgeWeight, adjacency, ha]
        _ = (G.degree x : ℝ)⁻¹ * (degreeIn G B x * e⁻¹) := by
          simp only [degreeIn, sum_mul, mul_sum]
        _ ≤ _ := by
          rw [← mul_assoc, one_div]
          refine mul_le_of_le_one_left (by positivity) ?_
          rw [← div_eq_inv_mul, div_le_one hx]
          exact degreeIn_le_degree B x
    _ = (A.card : ℝ) / e := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff_of_pos_right he).mpr
      ((card_le_mul_potential hG hA).trans
        (mul_le_mul_of_nonneg_left (potential_le_univ A) hd))

-- A positive fraction of the vertices lie in an induced subgraph with high minimum degree.
omit [DecidableEq V] in
private theorem exists_dense_core (hG : G.Connected) {M : ℝ} (hM : 0 < M)
    (hpot : potential G univ ≤ M) :
    ∃ R : Finset V, (Fintype.card V : ℝ) / (16 * M) ≤ R.card ∧
      ∀ x ∈ R, (Fintype.card V : ℝ) / (16 * M) ≤ degreeIn G R x := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by positivity
  let t := n / (16 * M)
  have ht : 0 < t := by positivity
  let B := (univ : Finset V).filter fun x => (G.degree x : ℝ) < n / (2 * M)
  let A := univ \ B
  have hB := card_le_mul_potential (G := G) hG
    (A := B) (d := n / (2 * M)) (fun x hx => (mem_filter.mp hx).2.le)
  have hB' : (B.card : ℝ) ≤ n / 2 := by
    calc
      _ ≤ n / (2 * M) * M := hB.trans
        (mul_le_mul_of_nonneg_left ((potential_le_univ B).trans hpot) (by positivity))
      _ = _ := by field_simp
  have hA : n / 2 ≤ (A.card : ℝ) := by
    have h : A.card + B.card = Fintype.card V := by
      simpa only [A, card_univ] using card_sdiff_add_card_eq_card (subset_univ B)
    have h' : (A.card : ℝ) + (B.card : ℝ) = n := by
      dsimp [n]
      exact_mod_cast h
    linarith
  have hsum : n / 2 * (n / (2 * M)) ≤ cross (adjacency G) univ univ := by
    calc
      _ ≤ (A.card : ℝ) * (n / (2 * M)) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
      _ = ∑ _x ∈ A, n / (2 * M) := by simp [nsmul_eq_mul]
      _ ≤ cross (adjacency G) A univ := sum_le_sum fun x hx => by
        rw [← degreeIn, degreeIn_univ]
        have hxB : x ∉ B := (mem_sdiff.mp hx).2
        exact le_of_not_gt fun hh => hxB (mem_filter.mpr ⟨mem_univ _, hh⟩)
      _ ≤ _ := cross_mono adjacency_nonneg (subset_univ _) Subset.rfl
  let value (T : Finset V) := cross (adjacency G) T T - 2 * t * T.card
  obtain ⟨R, _, hmax⟩ := exists_max_image (univ : Finset (Finset V)) value ⟨∅, mem_univ _⟩
  have hv : 0 < value R := by
    refine lt_of_lt_of_le ?_ (hmax univ (mem_univ _))
    change 0 < cross (adjacency G) univ univ - 2 * t * n
    have heq : n / 2 * (n / (2 * M)) = 4 * t * n := by dsimp [t]; ring
    rw [heq] at hsum
    nlinarith only [hsum, mul_pos ht hn]
  have hR : ∀ x ∈ R, t ≤ degreeIn G R x := by
    intro x hx
    let T := R.erase x
    have hxT : x ∉ T := notMem_erase x R
    have hRT : insert x T = R := insert_erase hx
    have hc : R.card = T.card + 1 := by rw [← card_insert_of_notMem hxT, hRT]
    have hdecomp : cross (adjacency G) R R = cross (adjacency G) T T + 2 * degreeIn G R x := by
      have h₁ : cross (adjacency G) R R = degreeIn G R x + cross (adjacency G) T R := by
        conv_lhs => rw [← hRT]
        simp only [← hRT, cross, sum_insert hxT, degreeIn]
      have h₂ : cross (adjacency G) R T = degreeIn G T x + cross (adjacency G) T T := by
        conv_lhs => rw [← hRT]
        exact sum_insert hxT
      have h₃ : degreeIn G R x = degreeIn G T x := by
        rw [← hRT, degreeIn, sum_insert hxT]
        simp [adjacency, degreeIn]
      rw [h₁, cross_symm adjacency_symm T R, h₂, h₃]
      ring
    have hm := hmax T (mem_univ _)
    dsimp only [value] at hm
    rw [hdecomp, hc, Nat.cast_add, Nat.cast_one] at hm
    linarith only [hm]
  have hne : R.Nonempty := by
    by_contra! h
    have he : R = ∅ := by simpa using h
    rw [he] at hv
    simp [value, cross] at hv
  obtain ⟨x, hx⟩ := hne
  exact ⟨R, (hR x hx).trans (degreeIn_le_card R x), hR⟩

omit [Nontrivial V] in
private theorem core_cut_lower {R X : Finset V} (hXR : X ⊆ R) {a : ℝ}
    (hdeg : ∀ x ∈ R, 4 * a ≤ degreeIn G R x) (hX : (X.card : ℝ) ≤ 3 * a) :
    (X.card : ℝ) * a / (Fintype.card V : ℝ) ^ 2 ≤ cross (edgeWeight G) X (R \ X) := by
  let n : ℝ := Fintype.card V
  calc
    _ = ∑ _x ∈ X, a / n ^ 2 := by simp [n, nsmul_eq_mul, mul_div_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have he : degreeIn G R x = degreeIn G (R \ X) x + degreeIn G X x := by
        unfold degreeIn
        exact (sum_sdiff hXR).symm
      have h₁ := hdeg x (hXR hx)
      have h₂ := degreeIn_le_card (G := G) X x
      calc
        _ ≤ degreeIn G (R \ X) x / n ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [he, h₁, h₂, hX]) (sq_nonneg n)
        _ ≤ _ := by
          simp only [degreeIn, sum_div]
          refine sum_le_sum fun y _ => ?_
          by_cases hxy : G.Adj x y
          · have hx₀ : (0 : ℝ) < G.degree x := by
              exact_mod_cast (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
            have hy₀ : (0 : ℝ) < G.degree y := by
              exact_mod_cast (G.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
            simp only [adjacency, edgeWeight, ite_eq_left hxy, one_div]
            apply inv_anti₀ (mul_pos hx₀ hy₀)
            simpa only [pow_two] using
              mul_le_mul (degree_le_card x) (degree_le_card y) hy₀.le (by positivity)
          · simp [adjacency, edgeWeight, hxy]

-- An edge leaving a set of small potential either joins nearby layers or belongs to a
-- part of the cut whose total weight is too small to reverse the drift.
omit [Nontrivial V] in
private theorem weighted_cut_of_layers {l c K : ℝ} (hl : 1 < l) (hc : 0 < c)
    {h : ℕ} {ℓ : V → ℕ} (hℓ : ∀ v, ℓ v ≤ h)
    (hK : (h : ℝ) / K * (l ^ h + c) = c) {S : Finset V}
    (hS : cross (badWeight (edgeWeight G) ℓ) S (univ \ S) ≤
      h / K * cross (edgeWeight G) S (univ \ S)) :
    cross (fun x y => edgeWeight G x y * l ^ ℓ x) S (univ \ S) ≤
      (l + c) * cross (fun x y => edgeWeight G x y * l ^ ℓ y) S (univ \ S) := by
  have hpt (x y : V) :
      c * edgeWeight G x y - (l ^ h + c) * badWeight (edgeWeight G) ℓ x y ≤
        (l + c) * (edgeWeight G x y * l ^ ℓ y) - edgeWeight G x y * l ^ ℓ x := by
    have hx := pow_le_pow_right₀ hl.le (hℓ x)
    have hy : 1 ≤ l ^ ℓ y := one_le_pow₀ hl.le
    have heq : (l + c) * (edgeWeight G x y * l ^ ℓ y) - edgeWeight G x y * l ^ ℓ x =
        edgeWeight G x y * ((l + c) * l ^ ℓ y - l ^ ℓ x) := by ring
    rw [heq]
    by_cases hb : ℓ y + 1 < ℓ x
    · rw [badWeight, ite_eq_left hb]
      have hs : -(l ^ h) ≤ (l + c) * l ^ ℓ y - l ^ ℓ x := by
        have hp : 0 ≤ (l + c) * l ^ ℓ y := by positivity
        linarith only [hx, hp]
      convert mul_le_mul_of_nonneg_left hs (edgeWeight_nonneg x y) using 1; ring
    · rw [badWeight, ite_eq_right hb, mul_zero, sub_zero, mul_comm c]
      have hp : l ^ ℓ x ≤ l ^ ℓ y * l := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hl.le (le_of_not_gt hb)
      refine mul_le_mul_of_nonneg_left ?_ (edgeWeight_nonneg x y)
      nlinarith only [hp, mul_le_mul_of_nonneg_left hy hc.le]
  have hsum := sum_le_sum (s := S) fun x _ =>
    sum_le_sum (s := univ \ S) fun y _ => hpt x y
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  change c * cross (edgeWeight G) S (univ \ S) -
    (l ^ h + c) * cross (badWeight (edgeWeight G) ℓ) S (univ \ S) ≤
    (l + c) * cross (fun x y => edgeWeight G x y * l ^ ℓ y) S (univ \ S) -
      cross (fun x y => edgeWeight G x y * l ^ ℓ x) S (univ \ S) at hsum
  have hb := mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ l ^ h + c)
  rw [mul_assoc, mul_comm (cross (edgeWeight G) S (univ \ S)), ← mul_assoc, hK] at hb
  linarith only [hb, hsum]

omit [DecidableEq V] [Nontrivial V] in
private theorem weightedPotential_le_of_subset {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    {A B : Finset V} (hAB : A ⊆ B) : weightedPotential G f A ≤ weightedPotential G f B :=
  sum_le_sum_of_subset_of_nonneg hAB fun v _ _ => div_nonneg (hf v) (by positivity)

private theorem exists_weights (hG : G.Connected) {l c M d : ℝ}
    (hl : 1 < l) (hc : 0 < c) (hM : 1 ≤ M) (hd : 0 < d)
    {h : ℕ} (hh : 1 ≤ h) (hpot : potential G univ ≤ M)
    (hdegree : l ^ h ≤ (Fintype.card V : ℝ) * d ^ h)
    (hcoreDegree : d ≤ 1 / (16 * M))
    (hsmall : M * d * (2 * ((h : ℝ) * (l ^ h + c) / c) + 2) ^ h ≤ 1 / (8192 * M ^ 2)) :
    ∃ f : V → ℝ, (∀ v, f v ∈ Set.Icc (1 : ℝ) (l ^ h)) ∧
      (∀ v, f v / G.degree v ≤ 1) ∧
      3 * (l ^ h / (64 * M)) ≤ weightedPotential G f univ ∧
      ∀ S : Finset V, weightedPotential G f S ≤ l ^ h / (64 * M) →
        cross (fun x y => edgeWeight G x y * f x) S (univ \ S) ≤
          (l + c) * cross (fun x y => edgeWeight G x y * f y) S (univ \ S) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by positivity
  let K := (h : ℝ) * (l ^ h + c) / c
  have hh₀ : (0 : ℝ) < h := by exact_mod_cast (Nat.zero_lt_of_lt hh : 0 < h)
  have hK : 0 < K := by positivity
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let a := n / (64 * M)
  have ha : 0 < a := by positivity
  have hd₁ : d ≤ 1 :=
    hcoreDegree.trans ((div_le_one (by positivity : 0 < 16 * M)).mpr (by linarith))
  let cutoff (q : ℕ) := n * d ^ (h + 1 - q)
  let H (q : ℕ) := (univ : Finset V).filter fun v => cutoff q ≤ (G.degree v : ℝ)
  have hH : Antitone H := by
    intro i j hij v hv
    exact mem_filter.mpr ⟨mem_univ v, (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.le hd₁ (Nat.sub_le_sub_left hij _)) hn.le).trans
        (mem_filter.mp hv).2⟩
  have hgap (q : ℕ) (_hq : 1 ≤ q) (hqh : q < h) :
      cross (edgeWeight G) (H (q + 1)) (univ \ H q) ≤ M * d := by
    have hq₀ : 0 < cutoff (q + 1) := by positivity
    rw [cross_symm edgeWeight_symm]
    refine (cross_le_of_degree_bounds hG (d := cutoff q) (e := cutoff (q + 1))
      (by positivity) hq₀ (fun x hx => ?_) (fun y hy => (mem_filter.mp hy).2)).trans ?_
    · exact (lt_of_not_ge fun hh => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨mem_univ x, hh⟩)).le
    have heq : cutoff q = cutoff (q + 1) * d := by
      dsimp [cutoff]
      rw [show h + 1 - q = h + 1 - (q + 1) + 1 by omega, pow_succ, mul_assoc]
    rw [heq, div_le_iff₀ hq₀]
    nlinarith only [mul_le_mul_of_nonneg_left hpot (mul_nonneg hq₀.le hd.le)]
  obtain ⟨R, hRcard, hRdeg⟩ := exists_dense_core hG hM₀ hpot
  have hfour : 4 * a = n / (16 * M) := by dsimp [a]; ring
  have hRH : R ⊆ H h := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ v, le_trans ?_ ((hRdeg v hv).trans (degreeIn_le_degree R v))⟩
    have heq : cutoff h = n * d := by simp [cutoff]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hcoreDegree hn.le).trans_eq (by change n * _ = n / _; ring)
  have hexpand (X : Finset V) (hX : X ⊆ R) (hx₁ : a < (X.card : ℝ))
      (hx₂ : (X.card : ℝ) ≤ 3 * a) :
      M * d * (2 * K + 2) ^ h < cross (edgeWeight G) X (R \ X) := by
    refine hsmall.trans_lt (lt_of_lt_of_le ?_
      (core_cut_lower hX (fun x hx => hfour ▸ hRdeg x hx) hx₂))
    have heq : a ^ 2 / n ^ 2 = 1 / (4096 * M ^ 2) := by
      dsimp [a]
      field_simp
      ring
    calc
      _ < 1 / (4096 * M ^ 2) := by
        apply div_lt_div_of_pos_left (by norm_num) (by positivity)
        nlinarith only [sq_pos_of_pos hM₀]
      _ = a ^ 2 / n ^ 2 := heq.symm
      _ < _ := div_lt_div_of_pos_right (by
        simpa only [pow_two] using mul_lt_mul_of_pos_right hx₁ ha) (by positivity)
  obtain ⟨ℓ, hℓ, hfirst, hret, hgood⟩ := exists_layers edgeWeight_nonneg edgeWeight_symm
    hh hK (mul_nonneg hM₀.le hd.le) ha.le H hH hgap R hRH hexpand
  let f (v : V) := l ^ ℓ v
  have hf (v : V) : f v ∈ Set.Icc (1 : ℝ) (l ^ h) :=
    ⟨one_le_pow₀ hl.le, pow_le_pow_right₀ hl.le (hℓ v)⟩
  have hw (v : V) : f v / G.degree v ≤ 1 := by
    have hv : (0 : ℝ) < G.degree v := by exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
    rw [div_le_one hv]
    by_cases hℓv : ℓ v = 0
    · have h₁ : (1 : ℝ) ≤ G.degree v := by
        exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
      simpa [f, hℓv] using h₁
    · apply (hf v).2.trans (hdegree.trans ?_)
      have h₁ := (mem_filter.mp (hfirst v (Nat.pos_of_ne_zero hℓv))).2
      simpa [cutoff] using h₁
  let T := univ.filter fun v => ℓ v = h
  have hmass (S : Finset V) :
      ((S ∩ (R ∩ T)).card : ℝ) * (l ^ h / n) ≤ weightedPotential G f S := by
    refine le_trans ?_ (weightedPotential_le_of_subset (fun v => zero_le_one.trans (hf v).1)
      (A := S ∩ (R ∩ T)) inter_subset_left)
    rw [weightedPotential]
    calc
      _ = ∑ _v ∈ S ∩ (R ∩ T), l ^ h / n := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun v hv => by
        have he := (mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).2).2
        simp only [f, he]
        have hv₀ : (0 : ℝ) < G.degree v := by
          exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
        exact div_le_div_of_nonneg_left (by positivity) hv₀ (degree_le_card v)
  have hsum : ((R \ T).card : ℝ) + ((R ∩ T).card : ℝ) = R.card := by
    have he : R \ (R ∩ T) = R \ T := by
      ext v
      simp only [mem_sdiff, mem_inter]
      tauto
    have h := card_sdiff_add_card_eq_card (s := R ∩ T) (t := R) inter_subset_left
    rw [he] at h
    exact_mod_cast h
  have hscale : a * (l ^ h / n) = l ^ h / (64 * M) := by
    dsimp [a]
    field_simp
  refine ⟨f, hf, hw, ?_, fun S hS => ?_⟩
  · have h := hmass univ
    rw [univ_inter] at h
    rw [← hscale, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans h
    have hr₄ : 4 * a ≤ R.card := hfour.trans_le hRcard
    linarith only [hret, hsum, hr₄]
  · have hcard : ((S ∩ (R ∩ T)).card : ℝ) ≤ a := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < l ^ h / n)
      rw [hscale]
      exact (hmass S).trans hS
    have hS' : ((S ∩ R).card : ℝ) ≤ 2 * a := by
      have hsub : S ∩ R ⊆ (R \ T) ∪ (S ∩ (R ∩ T)) := by
        intro v hv
        simp only [mem_inter, mem_union, mem_sdiff] at *
        tauto
      have hh' : ((S ∩ R).card : ℝ) ≤ (R \ T).card + (S ∩ (R ∩ T)).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith only [hh', hret, hcard]
    exact weighted_cut_of_layers hl hc hℓ (K := K)
      (by dsimp [K]; field_simp) (hgood S hS')

omit [Nontrivial V] in
private theorem weightedPotential_sub_le_one {f : V → ℝ}
    (hw : ∀ v, f v / G.degree v ≤ 1) {S : Finset V} (hS : (univ \ S).card ≤ 1) :
    weightedPotential G f univ - weightedPotential G f S ≤ 1 := by
  have he : weightedPotential G f (univ \ S) + weightedPotential G f S =
      weightedPotential G f univ := sum_sdiff (subset_univ S)
  have h : weightedPotential G f (univ \ S) ≤ ((univ \ S).card : ℝ) := by
    unfold weightedPotential
    simpa using (sum_le_sum (s := univ \ S) fun v _ => hw v)
  have hS' : ((univ \ S).card : ℝ) ≤ 1 := by exact_mod_cast hS
  linarith only [he, h, hS']

omit [Nontrivial V] in
private theorem fixationProb_ge_of_product {r β ε : ℝ} {f : V → ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, 1 - failureProduct G f β S - ε * (potential G univ - potential G S) ≤
      fixationProbFrom G (fun _ => r) (fun _ => 1) S) :
    (β * weightedPotential G f univ - ε * potential G univ * Fintype.card V) /
      Fintype.card V ≤ fixationProb G (fun _ => r) (fun _ => 1) := by
  rw [fixationProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ = ∑ v, (β * (f v / G.degree v) - ε * potential G univ) := by
      simp only [weightedPotential, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun v _ => by
      have hv := h {v}
      simp only [failureProduct, prod_singleton] at hv
      linarith only [hv, mul_nonneg hε (potential_nonneg (G := G) {v})]

private theorem quantitative_fixation (hG : G.Connected) {r M d : ℝ} (hr : 1 < r)
    {k : ℕ} (hk : 1 ≤ k)
    (hM : M = ((r + 1) / 2) ^ k) (hM₂ : 2 ≤ M)
    (hlog : Real.log (Fintype.card V) ≤ M)
    (hlarge : 6 * M ≤ ((r - 1) / (4 * r)) * (M ^ 3 / 64))
    (hd : 0 < d)
    (hdegree : ((r + 1) / 2) ^ (4 * k) ≤ (Fintype.card V : ℝ) * d ^ (4 * k))
    (hcoreDegree : d ≤ 1 / (16 * M))
    (hsmall : M * d * (2 * (((4 * k : ℕ) : ℝ) * (((r + 1) / 2) ^ (4 * k) + (r - 1) / 4) /
      ((r - 1) / 4)) + 2) ^ (4 * k) ≤ 1 / (8192 * M ^ 2)) :
    let β := (r - 1) / (4 * r)
    (∀ S : Finset V, (univ \ S).card ≤ 1 →
      1 - Real.exp (-β * M / 2) ≤ fixationProbFrom G (fun _ => r) (fun _ => 1) S) ∧
    β * M / 2 / Fintype.card V ≤ fixationProb G (fun _ => r) (fun _ => 1) := by
  dsimp only
  let β := (r - 1) / (4 * r)
  let l := (r + 1) / 2
  let c := (r - 1) / 4
  let n : ℝ := Fintype.card V
  have hr₀ : 0 < r := by linarith
  have hn : 0 < n := by positivity
  have hl : 1 < l := by dsimp [l]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hr) (by positivity)
    · dsimp [β]
      rw [div_lt_one (by positivity)]
      linarith
  have heq : r * (1 - β) = l + c := by
    dsimp [β, l, c]
    field_simp
    ring
  have hunit (v : V) : (1 : ℝ) / G.degree v ≤ 1 := by
    have hv : (1 : ℝ) ≤ G.degree v := by
      exact_mod_cast hG.preconnected.degree_pos_of_nontrivial v
    exact (div_le_one (zero_lt_one.trans_le hv)).mpr hv
  have huniteq (S : Finset V) : weightedPotential G (fun _ => 1) S = potential G S := by
    simp only [weightedPotential, potential, one_div]
  by_cases hP : M ≤ potential G (univ : Finset V)
  · have hcomp := fixationProbFrom_ge_product hG hr hβ (ε := 0) le_rfl (F := 1)
      (f := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hunit
      (fun S => Or.inl (by
        simp only [mul_one]
        apply le_mul_of_one_le_left (cross_nonneg edgeWeight_nonneg _ _)
        linarith only [heq, hl, hc]))
    constructor
    · intro S hS
      have hmass := weightedPotential_sub_le_one hunit hS
      have hprod := failureProduct_le_exp hβ (f := fun _ => 1)
        (fun v => ⟨by positivity, hunit v⟩) S
      have hle : failureProduct G (fun _ => 1) β S ≤ Real.exp (-β * M / 2) := by
        refine hprod.trans (Real.exp_le_exp.mpr ?_)
        rw [huniteq] at hmass
        nlinarith only [mul_nonneg hβ.1.le (show 0 ≤ weightedPotential G (fun _ => 1) S -
          M / 2 by linarith only [hmass, hM₂, hP])]
      have hh := hcomp S
      simp only [zero_mul, sub_zero] at hh
      linarith only [hh, hle]
    · have hh := fixationProb_ge_of_product (ε := 0) le_rfl hcomp
      rw [huniteq, zero_mul, zero_mul, sub_zero] at hh
      exact (div_le_div_of_nonneg_right (by
        have hle : M / 2 ≤ potential G univ := by linarith only [hM₂, hP]
        nlinarith only [mul_le_mul_of_nonneg_left hle hβ.1.le]) hn.le).trans hh
  · have hpot : potential G (univ : Finset V) ≤ M := le_of_not_ge hP
    have hF : l ^ (4 * k) = M ^ 4 := by rw [hM, ← pow_mul, Nat.mul_comm]
    obtain ⟨f, hf, hw, hmass, hvalid⟩ := exists_weights hG hl hc (by linarith : 1 ≤ M) hd
      (show 1 ≤ 4 * k by omega) hpot hdegree hcoreDegree hsmall
    let L := M ^ 3 / 64
    change 6 * M ≤ β * L at hlarge
    have hL : l ^ (4 * k) / (64 * M) = L := by
      rw [hF]
      dsimp [L]
      field_simp
    rw [hL] at hmass hvalid
    let ε := Real.exp (-2 * M)
    have hε : 0 ≤ ε := (Real.exp_pos _).le
    have hMe : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    have hcomp := fixationProbFrom_ge_product hG hr hβ hε
      (fun v => ⟨zero_le_one.trans (hf v).1, (hf v).2⟩) hw (fun S => by
        by_cases hS : weightedPotential G f S ≤ L
        · exact Or.inl (heq ▸ hvalid S hS)
        right
        have he : Real.exp (-β * weightedPotential G f S) ≤ Real.exp (-6 * M) :=
          Real.exp_le_exp.mpr (by
            nlinarith only [hlarge, mul_le_mul_of_nonneg_left (le_of_not_ge hS) hβ.1.le])
        have hratio : β / (1 - β) ≤ r - 1 := by
          rw [div_le_iff₀ (sub_pos.mpr hβ.2)]
          have hβr : β * r = (r - 1) / 4 := by dsimp [β]; field_simp
          nlinarith only [hβr, hr]
        have hcoeff : β * (l ^ (4 * k) / (1 - β)) ≤ (r - 1) * Real.exp (4 * M) := by
          rw [hF, show β * (M ^ 4 / (1 - β)) = β / (1 - β) * M ^ 4 by ring]
          have he : Real.exp (4 * M) = (Real.exp M) ^ 4 := by
            simpa only [Nat.cast_ofNat] using Real.exp_natCast_mul 4 M
          rw [he]
          exact mul_le_mul hratio (pow_le_pow_left₀ (by linarith) hMe _) (by positivity)
            (sub_nonneg.mpr hr.le)
        calc
          _ ≤ Real.exp (-6 * M) * ((r - 1) * Real.exp (4 * M)) := by
            exact mul_le_mul he hcoeff
              (mul_nonneg hβ.1.le (div_nonneg (by positivity) (sub_nonneg.mpr hβ.2.le)))
              (Real.exp_pos _).le
          _ = (Real.exp (-6 * M) * Real.exp (4 * M)) * (r - 1) := by ring
          _ = ε * (r - 1) := by rw [← Real.exp_add]; dsimp [ε]; ring_nf)
    constructor
    · intro S hS
      have hsub := weightedPotential_sub_le_one hw hS
      have hsub₁ := weightedPotential_sub_le_one hunit hS
      simp only [huniteq] at hsub₁
      have hprod := failureProduct_le_exp hβ
        (fun v => ⟨div_nonneg (zero_le_one.trans (hf v).1) (by positivity), hw v⟩) S
      have hprod' : failureProduct G f β S ≤ ε := hprod.trans (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left
          (show 3 * L - 1 ≤ weightedPotential G f S by linarith only [hsub, hmass]) hβ.1.le
        nlinarith only [h, hlarge, hβ.2, hM₂]))
      have hdecay : 2 * ε ≤ Real.exp (-β * M / 2) := by
        calc
          _ ≤ Real.exp M * ε := mul_le_mul_of_nonneg_right ((by linarith : 2 ≤ M).trans hMe) hε
          _ = Real.exp (-M) := by dsimp [ε]; rw [← Real.exp_add]; ring_nf
          _ ≤ _ := Real.exp_le_exp.mpr (by
            nlinarith only [mul_le_mul_of_nonneg_right hβ.2.le (show 0 ≤ M by linarith), hM₂])
      linarith only [hcomp S, hprod', hdecay, mul_le_mul_of_nonneg_left hsub₁ hε]
    · have hnM : n ≤ Real.exp M := by
        rw [← Real.exp_log hn]
        exact Real.exp_le_exp.mpr hlog
      have herr : ε * potential G univ * n ≤ 1 := by
        calc
          _ ≤ ε * Real.exp M * Real.exp M :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpot.trans hMe) hε) hnM (by positivity)
              (by positivity)
          _ = 1 := by dsimp [ε]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
      have hgain : β * M / 2 ≤ β * weightedPotential G f univ - ε * potential G univ * n := by
        nlinarith only [mul_le_mul_of_nonneg_left hmass hβ.1.le,
          mul_le_mul_of_nonneg_right hβ.2.le (show 0 ≤ M by linarith), hlarge, herr, hM₂]
      exact (div_le_div_of_nonneg_right hgain hn.le).trans (fixationProb_ge_of_product hε hcomp)

end Degrees

/-! ### Asymptotic bounds and exchange of mutant and resident labels -/

open Filter

private theorem natCast_le_two_pow (h : ℕ) : (h : ℝ) ≤ 2 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, one_le_pow₀ (n := h) (by norm_num : (1 : ℝ) ≤ 2)]

private theorem parameter_growth {l c : ℝ} (hl : 1 < l) (hc : 0 < c) :
    ∃ A : ℝ, 8192 ≤ A ∧ l ≤ A ∧
      ∀ h : ℕ, 1 ≤ h → 2 * ((h : ℝ) * (l ^ h + c) / c) + 2 ≤ A ^ h := by
  let B := 2 * ((1 + c) / c) + 2
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [div_nonneg (by linarith : 0 ≤ 1 + c) hc.le]
  let A := max 8192 (2 * l * B)
  have hA : 2 * l * B ≤ A := le_max_right _ _
  have hlA : l ≤ A := (show l ≤ 2 * l * B by
    nlinarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * l by linarith), hl]).trans hA
  refine ⟨A, le_max_left _ _, hlA, fun h hh => ?_⟩
  have hF : 1 ≤ l ^ h := one_le_pow₀ hl.le
  have ht : (h : ℝ) * (l ^ h + c) / c ≤ 2 ^ h * (l ^ h * (1 + c)) / c := by
    apply div_le_div_of_nonneg_right _ hc.le
    apply mul_le_mul (natCast_le_two_pow h) _ (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hF hc.le]
  have htwo : (2 : ℝ) ≤ 2 ^ h * l ^ h * 2 :=
    le_mul_of_one_le_left (by norm_num) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := h) (by norm_num)) hF)
  calc
    _ ≤ (2 * l) ^ h * B := by
      rw [mul_pow]
      dsimp [B]
      have he : 2 ^ h * l ^ h * (2 * ((1 + c) / c) + 2) =
          2 * (2 ^ h * (l ^ h * (1 + c)) / c) + 2 ^ h * l ^ h * 2 := by ring
      rw [he]
      linarith only [ht, htwo]
    _ ≤ (2 * l) ^ h * B ^ h := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hh) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hA _

-- Use four times the integer part of a small multiple of the cube root of the
-- logarithm as the number of layers. The degree thresholds then fit below n.
private theorem eventually_parameters {l c β : ℝ} (hl : 1 < l) (hc : 0 < c) (hβ : 0 < β) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ∃ (k : ℕ) (M d : ℝ), 1 ≤ k ∧ M = l ^ k ∧ 2 ≤ M ∧
      Real.log n ≤ M ∧ 6 * M ≤ β * (M ^ 3 / 64) ∧
      0 < d ∧ l ^ (4 * k) ≤ (n : ℝ) * d ^ (4 * k) ∧ d ≤ 1 / (16 * M) ∧
      M * d * (2 * (((4 * k : ℕ) : ℝ) * (l ^ (4 * k) + c) / c) + 2) ^ (4 * k) ≤
        1 / (8192 * M ^ 2) ∧ Real.exp (C * Real.log n ^ (1 / 3 : ℝ)) ≤ β * M / 2 := by
  obtain ⟨A, hA, hlA, hKA⟩ := parameter_growth hl hc
  have hA₁ : 1 < A := by linarith
  have hA₀ : 0 < A := by linarith
  let z := 6 * (1 + Real.log A)
  have hlogA : 0 < Real.log A := Real.log_pos hA₁
  have hz : 1 ≤ z := by dsimp [z]; linarith
  let b := Real.log l / (8 * z)
  have hb : 0 < b := div_pos (Real.log_pos hl) (by positivity)
  let y (n : ℕ) := Real.log n ^ (1 / 3 : ℝ)
  have hy : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpoly : ∀ᶠ n : ℕ in atTop, y n ^ 3 ≤ Real.exp (b * y n) := by
    have hlim := ((isLittleO_rpow_exp_pos_mul_atTop 3 hb).tendsto_div_nhds_zero).comp hy
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    simp only [Function.comp_apply, Real.rpow_ofNat] at hn
    exact (by simpa using (div_lt_iff₀ (Real.exp_pos _)).mp hn : _ < _).le
  refine ⟨b / 2, by positivity, ?_⟩
  have hny' : ∀ᶠ n in atTop, 8 * z ≤ y n := hy.eventually (eventually_ge_atTop _)
  have hby' : ∀ᶠ n in atTop, (384 / β + 2) / b ≤ y n := hy.eventually (eventually_ge_atTop _)
  have hcy' : ∀ᶠ n in atTop, (2 / β) / (b / 2) ≤ y n := hy.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hny', hpoly, hby', hcy'] with
    n hn hny hpoly hby hcy
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hy₀ : 0 ≤ y n := by dsimp [y]; positivity
  have hycube : (y n) ^ 3 = Real.log n := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg hn₁)]
    norm_num
  let k := ⌊y n / (4 * z)⌋₊
  have hk₁ : (k : ℝ) ≤ y n / (4 * z) := Nat.floor_le (by positivity)
  have hk₂ : y n / (4 * z) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₃ : y n / (8 * z) ≤ (k : ℝ) := by
    have h₁ : 2 ≤ y n / (4 * z) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h₂ : y n / (8 * z) = (y n / (4 * z)) / 2 := by field_simp; ring
    rw [h₂]
    linarith only [h₁, hk₂]
  have hk : 1 ≤ k := by
    have h : (1 : ℝ) ≤ y n / (8 * z) :=
      (le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])
    exact_mod_cast (show (1 : ℝ) ≤ k from h.trans hk₃)
  let h := 4 * k
  have hh : 1 ≤ h := by dsimp [h]; omega
  let M := l ^ k
  have hM₀ : 0 < M := by positivity
  have hMexp : Real.exp (b * y n) ≤ M := by
    rw [show M = Real.exp ((k : ℝ) * Real.log l) by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < l)]]
    apply Real.exp_le_exp.mpr
    have he : b * y n = (y n / (8 * z)) * Real.log l := by dsimp [b]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hk₃ (Real.log_pos hl).le
  have hβM : 384 / β + 2 ≤ M := by
    calc
      _ ≤ b * y n := by simpa only [mul_comm b] using (div_le_iff₀ hb).mp hby
      _ ≤ _ := (by linarith [Real.add_one_le_exp (b * y n)] :
        b * y n ≤ Real.exp (b * y n)).trans hMexp
  have hM₂ : 2 ≤ M := le_trans (by linarith [div_pos (by norm_num : (0 : ℝ) < 384) hβ]) hβM
  have hbound : Real.exp (b / 2 * y n) ≤ β * M / 2 := by
    have hc' : 2 / β ≤ Real.exp (b / 2 * y n) := by
      have h' := (div_le_iff₀ (by positivity : 0 < b / 2)).mp hcy
      have he : y n * (b / 2) = b / 2 * y n := mul_comm _ _
      rw [he] at h'
      linarith only [h', Real.add_one_le_exp (b / 2 * y n)]
    have hmul := mul_le_mul_of_nonneg_right hc' (Real.exp_pos (b / 2 * y n)).le
    rw [← Real.exp_add, show b / 2 * y n + b / 2 * y n = b * y n by ring] at hmul
    have h' := (mul_le_mul_of_nonneg_left (hmul.trans hMexp) hβ.le)
    field_simp [ne_of_gt hβ] at h'
    rw [show b / 2 * y n = b * y n / 2 by ring]
    linarith only [h']
  have hlarge : 6 * M ≤ β * (M ^ 3 / 64) := by
    have h1 : 384 ≤ β * M :=
      (div_le_iff₀ hβ).mp (by linarith only [hβM]) |>.trans_eq (mul_comm _ _)
    have h2 : M ≤ M ^ 2 := by nlinarith only [mul_nonneg hM₀.le (show 0 ≤ M - 1 by linarith)]
    have h3 := mul_le_mul h1 h2 hM₀.le (by positivity : 0 ≤ β * M)
    nlinarith only [h3]
  let d := (A ^ (5 * h ^ 2))⁻¹
  have hd : 0 < d := by positivity
  have hsize : A ^ (6 * h ^ 3) ≤ (n : ℝ) := by
    have hhY : (h : ℝ) * z ≤ y n := by
      have he := (le_div_iff₀ (by positivity : 0 < 4 * z)).mp hk₁
      simpa [h, mul_assoc, mul_comm, mul_left_comm] using he
    have hz' : 6 * Real.log A ≤ z ^ 3 := by
      have hzz : z ≤ z ^ 3 := by
        simpa only [pow_one] using (pow_le_pow_right₀ hz (show 1 ≤ 3 by decide))
      dsimp [z] at hzz ⊢
      linarith only [hzz]
    have h3 := pow_le_pow_left₀ (show 0 ≤ (h : ℝ) * z by positivity) hhY 3
    rw [mul_pow, hycube] at h3
    have hmul := (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (h : ℝ) ^ 3)).trans h3
    rw [← Real.exp_log hA₀, ← Real.exp_nat_mul, ← Real.exp_log hn₀, Real.exp_le_exp]
    push_cast
    linarith only [hmul]
  have hMh : M ≤ A ^ h := (pow_le_pow_left₀ (by linarith : 0 ≤ l) hlA k).trans
    (pow_le_pow_right₀ hA₁.le (by dsimp [h]; omega))
  have hdeg : l ^ h ≤ (n : ℝ) * d ^ h := by
    rw [show d ^ h = (A ^ (5 * h ^ 3))⁻¹ by
      dsimp [d]
      rw [inv_pow, ← pow_mul]
      congr 2
      ring]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < A ^ (5 * h ^ 3))]
    calc
      _ ≤ A ^ h * A ^ (5 * h ^ 3) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ l) hlA h) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        have he : h ≤ h ^ 3 := by
          simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < h)
            (show 1 ≤ 3 by decide))
        exact (pow_le_pow_right₀ hA₁.le (show h + 5 * h ^ 3 ≤ 6 * h ^ 3 by omega)).trans hsize
  have hcore : d ≤ 1 / (16 * M) := by
    rw [one_div]
    apply inv_anti₀ (by positivity : 0 < 16 * M)
    calc
      _ ≤ A * A ^ h := mul_le_mul (by linarith) hMh hM₀.le hA₀.le
      _ ≤ _ := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hA₁.le (by nlinarith only [Nat.le_mul_self h, hh])
  have hsmall : M * d * (2 * ((h : ℝ) * (l ^ h + c) / c) + 2) ^ h ≤ 1 / (8192 * M ^ 2) := by
    have hK := hKA h hh
    have hK₀ : 0 ≤ 2 * ((h : ℝ) * (l ^ h + c) / c) + 2 := by positivity
    let K := 2 * ((h : ℝ) * (l ^ h + c) / c) + 2
    change M * d * K ^ h ≤ _
    have hbig : 8192 * M ^ 3 * K ^ h ≤ A ^ (5 * h ^ 2) := by
      calc
        _ ≤ A * (A ^ h) ^ 3 * (A ^ h) ^ h := by
          exact mul_le_mul (mul_le_mul hA (pow_le_pow_left₀ hM₀.le hMh _) (by positivity)
            hA₀.le) (pow_le_pow_left₀ hK₀ hK _) (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
          exact pow_le_pow_right₀ hA₁.le (by
            nlinarith only [hh, Nat.le_mul_self h])
    rw [le_div_iff₀ (by positivity : 0 < 8192 * M ^ 2)]
    dsimp [d]
    rw [show M * (A ^ (5 * h ^ 2))⁻¹ * K ^ h * (8192 * M ^ 2) =
      (8192 * M ^ 3 * K ^ h) / A ^ (5 * h ^ 2) by ring, div_le_one (by positivity)]
    exact hbig
  exact ⟨hn, k, M, d, hk, rfl, hM₂, hycube ▸ hpoly.trans hMexp, hlarge, hd, hdeg,
    hcore, hsmall, hbound⟩

private theorem eventually_fixation (r : ℝ) (hr : 1 < r) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
      (∀ S : Finset V, (univ \ S).card ≤ 1 →
        1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
          fixationProbFrom G (fun _ => r) (fun _ => 1) S) ∧
      Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
        fixationProb G (fun _ => r) (fun _ => 1) := by
  have hr₀ : 0 < r := by linarith
  obtain ⟨C, hC, h⟩ := eventually_parameters (l := (r + 1) / 2) (c := (r - 1) / 4)
    (β := (r - 1) / (4 * r)) (by linarith) (by linarith) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨C, hC, N, fun V _ _ G _ hG hVN => ?_⟩
  obtain ⟨hn, k, M, d, hk, hM, hM₂, hlog, hlarge, hd, hdegree, hcore, hsmall, hbound⟩ :=
    hN (Fintype.card V) hVN
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hnear, hmean⟩ := quantitative_fixation hG hr hk hM hM₂ hlog hlarge hd hdegree hcore hsmall
  refine ⟨fun S hS => le_trans ?_ (hnear S hS), ?_⟩
  · have hle := Real.exp_le_exp.mpr (neg_le_neg hbound)
    simpa only [neg_mul, neg_div] using (sub_le_sub_left hle 1)
  · exact (div_le_div_of_nonneg_right hbound (by positivity)).trans hmean

private theorem extinctionProbFrom_eq_fixationProbFrom_compl (hG : G.Connected) {r : ℝ}
    (hr : 0 < r) (S : Finset V) :
    extinctionProbFrom G (fun _ => 1 / r) (fun _ => 1) S =
      fixationProbFrom G (fun _ => r) (fun _ => 1) (univ \ S) := by
  let : Nonempty V := hG.nonempty
  have hi : 0 < 1 / r := one_div_pos.mpr hr
  let q (T : Finset V) := fixationProbFrom G (fun _ => r) (fun _ => 1) (univ \ T)
  have hweight (T : Finset V) (x : V) :
      fitness (fun _ => 1 / r) (fun _ => 1) T x =
        (1 / r) * fitness (fun _ => r) (fun _ => 1) (univ \ T) x := by
    by_cases hx : x ∈ T
    · simp [fitness, hx]
    · simp [fitness, hx, hr.ne']
  have hreplace (T : Finset V) (x y : V) :
      univ \ replace T x y = replace (univ \ T) x y := by
    ext v
    by_cases hx : x ∈ T <;> by_cases hy : v = y <;> by_cases hv : v ∈ T <;>
      simp [replace, hx, hy, hv]
  have hq (T : Finset V) :
      q T = ∑ U, transitionMatrix G (fun _ => 1 / r) (fun _ => 1) T U * q U := by
    calc
      q T = ∑ U, transitionMatrix G (fun _ => r) (fun _ => 1) (univ \ T) U *
          fixationProbFrom G (fun _ => r) (fun _ => 1) U :=
        fixationProbFrom_eq_sum (fun _ => hr) (fun _ => one_pos) _
      _ = _ := by
        rw [sum_transitionMatrix_mul, sum_transitionMatrix_mul]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [hweight, ← mul_sum, q, hreplace]
        rw [mul_div_mul_left _ _ hi.ne']
  have hfix : fixationProbFrom G (fun _ => 1 / r) (fun _ => 1) S = 1 - q S := by
    refine fixationProbFrom_eq_of_harmonic hG (fun _ => hi) (fun _ => one_pos)
      (φ := fun T => 1 - q T) ?_ ?_ (fun T _ _ => ?_) S
    · simp [q, fixationProbFrom_univ (fun _ => hr) (fun _ => one_pos)]
    · simp [q, fixationProbFrom_empty (fun _ => hr) (fun _ => one_pos)]
    · simp only [mul_sub, mul_one, sum_sub_distrib, ← hq]
      rw [Matrix.sum_row_of_mem_rowStochastic
        (transitionMatrix_mem_rowStochastic (G := G) (fun _ => hi) (fun _ => one_pos)) T]
  have htotal := extinctionProbFrom_add_fixationProbFrom hG (fun _ => hi) (fun _ => one_pos) S
  change _ = q S
  linarith only [htotal, hfix]

/-- **Phase transition at `r = 1` of the birth-death Moran process on connected graphs.** For a
finite simple graph `G` on a vertex set `V` of `n` vertices and `r > 0`, let `f_{G,r}` be
`BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1)`: in the birth-death Moran process on
`G`, mutants have fitness `r` and residents fitness `1`, in each step an individual is chosen to
reproduce with probability proportional to its fitness and its offspring replaces the individual
at a uniformly random neighbour, and `f_{G,r}` is the average over the vertices `v` of the
probability that the mutants started from `{v}` take over `V`. For a set `S` of initial mutants,
`MoranPhaseTransition.extinctionProbFrom G (fun _ => r) (fun _ => 1) S` is the limit as `m → ∞`
of the probability that no mutant is left after `m` steps. Logarithms are natural. Then:

1. for every `0 < r' < 1` there are `C > 0` and `N ∈ ℕ` such that, for every connected `G` with
   `n ≥ N` and every mutant set `S` with `|S| ≤ 1`, the mutants of fitness `r'` started from `S`
   die out with probability at least `1 - exp (-exp (C (log n)^{1/3}))`;
2. for every `r > 1` there are `C > 0` and `N ∈ ℕ` such that
   `f_{G,r} ≥ exp (C (log n)^{1/3}) / n` for every connected `G` with `n ≥ N`;
3. for all `C > 0` and `r > 0` there is `N ∈ ℕ` such that every connected `G` with `n ≥ N` has
   `f_{G,r} < 1 / n^C` if `r < 1`, `f_{G,r} = 1 / n` if `r = 1`, and `f_{G,r} > (log n)^C / n`
   if `r > 1`.

Source: L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process
and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4,
Theorem 42 (part 1), Theorem 43 (part 2) and Theorem 2 (part 3). -/
public theorem fixationProb_phase_transition :
    (∀ r' : ℝ, 0 < r' → r' < 1 → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
      ∀ S : Finset V, #S ≤ 1 →
        1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
          extinctionProbFrom G (fun _ => r') (fun _ => 1) S) ∧
    (∀ r : ℝ, 1 < r → ∃ C > 0, ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
          fixationProb G (fun _ => r) (fun _ => 1)) ∧
    ∀ C : ℝ, 0 < C → ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        (r < 1 → fixationProb G (fun _ => r) (fun _ => 1) < 1 / (Fintype.card V : ℝ) ^ C) ∧
        (r = 1 → fixationProb G (fun _ => r) (fun _ => 1) = 1 / Fintype.card V) ∧
        (1 < r → Real.log (Fintype.card V) ^ C / Fintype.card V <
          fixationProb G (fun _ => r) (fun _ => 1)) := by
  have hExt : ∀ r' : ℝ, 0 < r' → r' < 1 → ∃ C > 0, ∃ N : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        ∀ S : Finset V, #S ≤ 1 →
          1 - Real.exp (-Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ))) ≤
            extinctionProbFrom G (fun _ => r') (fun _ => 1) S := by
    intro r' hr' hr₁
    have hr : 1 < 1 / r' := (lt_div_iff₀ hr').mpr (by simpa using hr₁)
    obtain ⟨C, hC, N, hN⟩ := eventually_fixation (1 / r') hr
    refine ⟨C, hC, N, fun V _ _ G _ hG hVN S hS => ?_⟩
    have heq : univ \ (univ \ S) = S := by ext v; simp
    have h := (hN V G hG hVN).1 (univ \ S) (by rwa [heq])
    have he := extinctionProbFrom_eq_fixationProbFrom_compl hG (zero_lt_one.trans hr) S
    simpa only [one_div, inv_inv] using (h.trans_eq he.symm)
  have hFix : ∀ r : ℝ, 1 < r → ∃ C > 0, ∃ N : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → N ≤ Fintype.card V →
        Real.exp (C * Real.log (Fintype.card V) ^ (1 / 3 : ℝ)) / Fintype.card V ≤
          fixationProb G (fun _ => r) (fun _ => 1) := by
    intro r hr
    obtain ⟨C, hC, N, hN⟩ := eventually_fixation r hr
    exact ⟨C, hC, N, fun V _ _ G _ hG hVN => (hN V G hG hVN).2⟩
  exact ⟨hExt, hFix, fixationProb_trichotomy_of_bounds hExt hFix⟩

end WantedExt.Biology.Ecology.MoranPhaseTransitionWanted
