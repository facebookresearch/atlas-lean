/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Girth-eight monomial graph classification

`MetaMathlibExt.monomialGraph_girth_eight_classification` classifies the monomial graphs of
girth at least eight in the two finite-field regimes of the statement. The absence of
four- and six-cycles gives a bilinear first label. The absence of six-cycles also makes
the secant slopes of translated label curves injective. A finite-field tangent identity
then determines the second label up to an additive relabeling.

## References

V. Dmytrenko, F. Lazebnik, and J. Williford, "On monomial graphs of girth eight",
Finite Fields Appl. 13 (2007), 828–842, Theorem 3.
-/

@[expose] public section

namespace MetaMathlibExt

open SimpleGraph

private def algebraicGraph {K A : Type*} [Add A] (f : K → K → A) :
    SimpleGraph ((K × A) ⊕ (K × A)) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl x, Sum.inr y => x.2 + y.2 = f x.1 y.1
    | _, _ => False

private lemma algebraicGraph_adj {K A : Type*} [Add A] (f : K → K → A) (x y : K × A) :
    (algebraicGraph f).Adj (Sum.inl x) (Sum.inr y) ↔ x.2 + y.2 = f x.1 y.1 := by
  simp [algebraicGraph, fromRel_adj]

private def algebraicGraphSwap {K A : Type*} [AddCommMonoid A] (f : K → K → A) :
    algebraicGraph f ≃g algebraicGraph (fun y x ↦ f x y) where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;> simp [algebraicGraph, fromRel_adj, add_comm]

private lemma girth_le_four_of_rectangle {K A : Type*} [AddCommGroup A]
    (f : K → K → A) {a b s t : K} (hab : a ≠ b) (hst : s ≠ t)
    (h : f a s - f b s + (f b t - f a t) = 0) : (algebraicGraph f).girth ≤ 4 := by
  let P : K × A := (a, 0)
  let L : K × A := (s, f a s)
  let Q : K × A := (b, f b s - f a s)
  let M : K × A := (t, f a t)
  have hPL : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr L) :=
    (algebraicGraph_adj f P L).2 (zero_add _)
  have hQL : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr L) :=
    (algebraicGraph_adj f Q L).2 (sub_add_cancel _ _)
  have hQM : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr M) := by
    apply (algebraicGraph_adj f Q M).2
    change f b s - f a s + f a t = f b t
    calc
      _ = f b t - (f a s - f b s + (f b t - f a t)) := by abel
      _ = f b t := by rw [h, sub_zero]
  have hPM : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr M) :=
    (algebraicGraph_adj f P M).2 (zero_add _)
  let w := Walk.cons hPL (.cons hQL.symm (.cons hQM (.cons hPM.symm .nil)))
  have hcycle : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    simp [w, P, L, Q, M, Prod.mk.injEq, Ne.symm hab, hst]
  exact hcycle.girth_le_length

private lemma girth_le_six_of_hexagon {K A : Type*} [AddCommGroup A]
    (f : K → K → A) {a b c s t u : K}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u)
    (h : f a s - f b s + (f b t - f c t) + (f c u - f a u) = 0) :
    (algebraicGraph f).girth ≤ 6 := by
  let P : K × A := (a, 0)
  let L : K × A := (s, f a s)
  let Q : K × A := (b, f b s - L.2)
  let M : K × A := (t, f b t - Q.2)
  let R : K × A := (c, f c t - M.2)
  let N : K × A := (u, f a u)
  have hPL : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr L) :=
    (algebraicGraph_adj f P L).2 (zero_add _)
  have hQL : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr L) :=
    (algebraicGraph_adj f Q L).2 (sub_add_cancel _ _)
  have hQM : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr M) :=
    (algebraicGraph_adj f Q M).2 (add_sub_cancel _ _)
  have hRM : (algebraicGraph f).Adj (Sum.inl R) (Sum.inr M) :=
    (algebraicGraph_adj f R M).2 (sub_add_cancel _ _)
  have hRN : (algebraicGraph f).Adj (Sum.inl R) (Sum.inr N) := by
    apply (algebraicGraph_adj f R N).2
    change f c t - (f b t - (f b s - f a s)) + f a u = f c u
    calc
      _ = f c u - (f a s - f b s + (f b t - f c t) + (f c u - f a u)) := by abel
      _ = f c u := by rw [h, sub_zero]
  have hPN : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr N) :=
    (algebraicGraph_adj f P N).2 (zero_add _)
  let w := Walk.cons hPL
    (.cons hQL.symm (.cons hQM (.cons hRM.symm (.cons hRN (.cons hPN.symm .nil)))))
  have hcycle : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    simp [w, P, L, Q, M, R, N, Prod.mk.injEq, Ne.symm hab, hbc, Ne.symm hac,
      hst, htu, hsu]
  exact hcycle.girth_le_length

private lemma girth_le_eight_of_opposite_differences {K A : Type*} [AddCommGroup A]
    (f : K → K → A) {a b c s t : K} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hst : s ≠ t) (ha : f a s = f a t)
    (hc : f c t - f c s = -(f b t - f b s)) :
    (algebraicGraph f).girth ≤ 8 := by
  let d := f b t - f b s
  by_cases hd : d = 0
  · exact (girth_le_four_of_rectangle f hab hst (by
      calc
        _ = f a s - f a t + d := by dsimp [d]; abel
        _ = 0 := by simp [ha, hd])).trans (by decide)
  let z := f a s
  let P : K × A := (a, 0)
  let L : K × A := (s, z)
  let Q : K × A := (b, f b s - z)
  let M : K × A := (t, z + d)
  let R : K × A := (a, -d)
  let N : K × A := (s, z + d)
  let S : K × A := (c, f c s - (z + d))
  let T : K × A := (t, z)
  have hPL : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr L) :=
    (algebraicGraph_adj f P L).2 (zero_add _)
  have hQL : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr L) :=
    (algebraicGraph_adj f Q L).2 (sub_add_cancel _ _)
  have hQM : (algebraicGraph f).Adj (Sum.inl Q) (Sum.inr M) := by
    apply (algebraicGraph_adj f Q M).2
    change f b s - z + (z + (f b t - f b s)) = f b t
    abel
  have hRM : (algebraicGraph f).Adj (Sum.inl R) (Sum.inr M) := by
    apply (algebraicGraph_adj f R M).2
    change -d + (z + d) = f a t
    rw [← ha]
    change -d + (z + d) = z
    abel
  have hRN : (algebraicGraph f).Adj (Sum.inl R) (Sum.inr N) := by
    apply (algebraicGraph_adj f R N).2
    change -d + (z + d) = z
    abel
  have hSN : (algebraicGraph f).Adj (Sum.inl S) (Sum.inr N) :=
    (algebraicGraph_adj f S N).2 (sub_add_cancel _ _)
  have hST : (algebraicGraph f).Adj (Sum.inl S) (Sum.inr T) := by
    apply (algebraicGraph_adj f S T).2
    change f c s - (z + d) + z = f c t
    calc
      _ = f c s + (-d) := by abel
      _ = f c t := by rw [← hc, add_sub_cancel]
  have hPT : (algebraicGraph f).Adj (Sum.inl P) (Sum.inr T) :=
    (algebraicGraph_adj f P T).2 ((zero_add _).trans ha)
  let w := Walk.cons hPL (.cons hQL.symm (.cons hQM (.cons hRM.symm
    (.cons hRN (.cons hSN.symm (.cons hST (.cons hPT.symm .nil)))))))
  have hcycle : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, by simp [w]⟩
    simp [w, P, L, Q, M, R, N, S, T, Prod.mk.injEq, Ne.symm hab, hbc,
      hac, Ne.symm hac, hst, Ne.symm hst, hd, eq_comm (a := z)]
  exact hcycle.girth_le_length

private def monomialLabel {K : Type*} [Field K] (m n r s : ℕ) (x y : K) : K × K :=
  (x ^ m * y ^ n, x ^ r * y ^ s)

private lemma monomialGirth_le_four {K : Type*} [Field K]
    (hne : (1 : K) ≠ -1) {m n r s : ℕ} (h : (Even m ∧ Even s) ∨ (Even n ∧ Even r)) :
    (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 4 := by
  apply girth_le_four_of_rectangle _ hne hne
  rcases h with ⟨hm, hs⟩ | ⟨hn, hr⟩
  · ext <;> simp [monomialLabel, hm.neg_pow, hs.neg_pow]
  · ext <;> simp [monomialLabel, hn.neg_pow, hr.neg_pow]

private def closingSum {K : Type*} [Field K] (m n : ℕ) : K :=
  (-1 : K) ^ m * (-1 : K) ^ n - (0 : K) ^ m * (-1 : K) ^ n +
    ((0 : K) ^ m * (1 : K) ^ n - (1 : K) ^ m * (1 : K) ^ n) +
    ((1 : K) ^ m * (0 : K) ^ n - (-1 : K) ^ m * (0 : K) ^ n)

private lemma closingSum_eq_zero {K : Type*} [Field K] {m n : ℕ}
    (h : m = 0 ∨ n = 0 ∨ (Even m ∧ Even n) ∨ (Odd m ∧ Odd n)) :
    closingSum (K := K) m n = 0 := by
  rcases h with rfl | rfl | ⟨hm, hn⟩ | ⟨hm, hn⟩
  · simp [closingSum]
  · simp only [closingSum, pow_zero, mul_one]
    ring
  · simp [closingSum, hm.neg_pow, hn.neg_pow]
  · norm_num [closingSum, hm.neg_pow, hn.neg_pow, zero_pow hm.pos.ne', zero_pow hn.pos.ne']

private lemma monomialGirth_le_six {K : Type*} [Field K]
    (hne : (1 : K) ≠ -1) {m n r s : ℕ} (h₁ : closingSum (K := K) m n = 0)
    (h₂ : closingSum (K := K) r s = 0) :
    (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 6 := by
  apply girth_le_six_of_hexagon _ (a := -1) (b := 0) (c := 1) (s := -1) (t := 1) (u := 0)
    (neg_ne_zero.mpr one_ne_zero) zero_ne_one hne.symm hne.symm one_ne_zero
    (neg_ne_zero.mpr one_ne_zero)
  exact Prod.ext h₁ h₂

set_option maxHeartbeats 1000000 in
-- The short-cycle contradictions require elaborating several graph-label equalities.
private lemma monomialGraph_parities {K : Type*} [Field K] (hne : (1 : K) ≠ -1)
    {m n r s : ℕ} (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    (Even m ∧ Odd n ∧ Odd r ∧ Odd s) ∨ (Odd m ∧ Even n ∧ Odd r ∧ Odd s) ∨
    (Odd m ∧ Odd n ∧ Even r ∧ Odd s) ∨ (Odd m ∧ Odd n ∧ Odd r ∧ Even s) := by
  have hcross : ¬ ((Even m ∧ Even s) ∨ (Even n ∧ Even r)) :=
    fun h ↦ (by decide : ¬ (8 : ℕ) ≤ 4) (hg.trans (monomialGirth_le_four hne h))
  have hx : ¬ (Even m ∧ Even r) := by
    rintro ⟨hm, hr⟩
    have h : (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 4 := by
      apply girth_le_four_of_rectangle _ hne hne
      ext <;> simp [monomialLabel, hm.neg_pow, hr.neg_pow]
    exact (by decide : ¬ (8 : ℕ) ≤ 4) (hg.trans h)
  have hy : ¬ (Even n ∧ Even s) := by
    rintro ⟨hn, hs⟩
    have h : (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 4 := by
      apply girth_le_four_of_rectangle _ hne hne
      ext <;> simp [monomialLabel, hn.neg_pow, hs.neg_pow]
    exact (by decide : ¬ (8 : ℕ) ≤ 4) (hg.trans h)
  have hsame : ¬ (((Even m ∧ Even n) ∨ (Odd m ∧ Odd n)) ∧
      ((Even r ∧ Even s) ∨ (Odd r ∧ Odd s))) := by
    rintro ⟨h₁, h₂⟩
    have h := monomialGirth_le_six hne (m := m) (n := n) (r := r) (s := s)
      (closingSum_eq_zero (Or.inr (Or.inr h₁))) (closingSum_eq_zero (Or.inr (Or.inr h₂)))
    exact (by decide : ¬ (8 : ℕ) ≤ 6) (hg.trans h)
  clear hg hne
  rcases Nat.even_or_odd m with hm | hm <;>
    rcases Nat.even_or_odd n with hn | hn <;>
    rcases Nat.even_or_odd r with hr | hr <;>
    rcases Nat.even_or_odd s with hs | hs <;>
    tauto

private lemma monomialGraph_pos {K : Type*} [Field K] (hne : (1 : K) ≠ -1)
    {m n r s : ℕ} (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    0 < m ∧ 0 < n ∧ 0 < r ∧ 0 < s := by
  have noHexagon : ¬ (closingSum (K := K) m n = 0 ∧ closingSum (K := K) r s = 0) := by
    rintro ⟨h₁, h₂⟩
    exact (by decide : ¬ (8 : ℕ) ≤ 6) (hg.trans (monomialGirth_le_six hne h₁ h₂))
  rcases monomialGraph_parities hne hg with h | h | h | h
  · obtain ⟨_, hn, hr, hs⟩ := h
    refine ⟨Nat.pos_of_ne_zero ?_, hn.pos, hr.pos, hs.pos⟩
    exact fun hm ↦ noHexagon ⟨closingSum_eq_zero (Or.inl hm),
      closingSum_eq_zero (Or.inr (Or.inr (Or.inr ⟨hr, hs⟩)))⟩
  · obtain ⟨hm, _, hr, hs⟩ := h
    refine ⟨hm.pos, Nat.pos_of_ne_zero ?_, hr.pos, hs.pos⟩
    exact fun hn ↦ noHexagon ⟨closingSum_eq_zero (Or.inr (Or.inl hn)),
      closingSum_eq_zero (Or.inr (Or.inr (Or.inr ⟨hr, hs⟩)))⟩
  · obtain ⟨hm, hn, _, hs⟩ := h
    refine ⟨hm.pos, hn.pos, Nat.pos_of_ne_zero ?_, hs.pos⟩
    exact fun hr ↦ noHexagon ⟨closingSum_eq_zero (Or.inr (Or.inr (Or.inr ⟨hm, hn⟩))),
      closingSum_eq_zero (Or.inl hr)⟩
  · obtain ⟨hm, hn, hr, _⟩ := h
    refine ⟨hm.pos, hn.pos, hr.pos, Nat.pos_of_ne_zero ?_⟩
    exact fun hs ↦ noHexagon ⟨closingSum_eq_zero (Or.inr (Or.inr (Or.inr ⟨hm, hn⟩))),
      closingSum_eq_zero (Or.inr (Or.inl hs))⟩

private lemma monomialGirth_le_eight {K : Type*} [Field K]
    (hne : (1 : K) ≠ -1) {m n r s : ℕ} (hm : Odd m) (hr : Odd r) :
    (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 8 := by
  apply girth_le_eight_of_opposite_differences _ (a := 0) (b := 1) (c := -1) (s := 0) (t := 1)
    zero_ne_one hne (Ne.symm (neg_ne_zero.mpr one_ne_zero)) zero_ne_one
  · ext <;> simp [monomialLabel, zero_pow hm.pos.ne', zero_pow hr.pos.ne']
  · ext <;> simp [monomialLabel, hm.neg_pow, hr.neg_pow, sub_eq_add_neg, add_comm]

private def monomialGraphSideSwap {K : Type*} [Field K] (m n r s : ℕ) :
    algebraicGraph (monomialLabel (K := K) m n r s) ≃g
      algebraicGraph (monomialLabel (K := K) n m s r) := by
  have h : (fun y x : K ↦ monomialLabel m n r s x y) = monomialLabel n m s r := by
    funext y x
    simp [monomialLabel, mul_comm]
  rw [← h]
  exact algebraicGraphSwap (monomialLabel m n r s)

private def monomialGraphCoordSwap {K : Type*} [Field K] (m n r s : ℕ) :
    algebraicGraph (monomialLabel (K := K) m n r s) ≃g
      algebraicGraph (monomialLabel (K := K) r s m n) where
  toEquiv :=
    let swap := Equiv.prodCongr (Equiv.refl K) (Equiv.prodComm K K)
    swap.sumCongr swap
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;>
      simp [algebraicGraph, fromRel_adj, monomialLabel, Prod.ext_iff, and_comm]

private lemma monomialGraph_girth_le_eight_of_ge {K : Type*} [Field K]
    (hne : (1 : K) ≠ -1) {m n r s : ℕ}
    (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    (algebraicGraph (monomialLabel (K := K) m n r s)).girth ≤ 8 := by
  by_cases hl : Odd m ∧ Odd r
  · exact monomialGirth_le_eight hne hl.1 hl.2
  rw [(monomialGraphSideSwap (K := K) m n r s).girth_eq]
  have hh : Odd n ∧ Odd s := by
    rcases monomialGraph_parities hne hg with h | h | h | h <;> tauto
  exact monomialGirth_le_eight hne hh.1 hh.2

private def explicitMonomialGraph (K : Type*) [Field K] (m n r s : ℕ) :
    SimpleGraph (Sum (K × K × K) (K × K × K)) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl (x₁, x₂, x₃), Sum.inr (y₁, y₂, y₃) =>
        x₂ + y₂ = x₁ ^ m * y₁ ^ n ∧ x₃ + y₃ = x₁ ^ r * y₁ ^ s
    | _, _ => False

private def standardGraph (K : Type*) [Field K] :
    SimpleGraph (Sum (K × K × K) (K × K × K)) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with
    | Sum.inl (x₁, x₂, x₃), Sum.inr (y₁, y₂, y₃) =>
        x₂ + y₂ = x₁ * y₁ ∧ x₃ + y₃ = x₁ * y₁ ^ 2
    | _, _ => False

private lemma monomialGraph_eq {K : Type*} [Field K] (m n r s : ℕ) :
    algebraicGraph (monomialLabel (K := K) m n r s) = explicitMonomialGraph K m n r s := by
  ext u v
  cases u <;> cases v <;>
    simp [algebraicGraph, explicitMonomialGraph, fromRel_adj, monomialLabel, Prod.ext_iff]

private lemma standardGraph_eq {K : Type*} [Field K] :
    algebraicGraph (monomialLabel (K := K) 1 1 1 2) = standardGraph K := by
  ext u v
  cases u <;> cases v <;>
    simp [algebraicGraph, standardGraph, fromRel_adj, monomialLabel, Prod.ext_iff]

open scoped BigOperators

private def secant {K : Type*} [Field K] (f : K → K) (a x : K) : K :=
  (f x - f a) / (x - a)

private lemma product_diff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (g : K → K) (hg : Function.Bijective g) (a : K) :
    (∏ x ∈ Finset.univ.erase a, (g x - g a)) = ∏ x ∈ Finset.univ.erase (0 : K), x := by
  have he : Function.Bijective (fun x ↦ g x - g a) := by
    constructor
    · intro x y h
      apply hg.1
      change g x - g a = g y - g a at h
      linear_combination h
    · intro y
      obtain ⟨x, hx⟩ := hg.2 (y + g a)
      exact ⟨x, by simp [hx]⟩
  apply Finset.prod_bijective _ he
  · intro x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_congr (sub_eq_zero.trans hg.1.eq_iff).symm
  · intros
    rfl

private lemma missing_slope {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (f : K → K) (a : K) (h : Set.InjOn (secant f a) {x | x ≠ a}) :
    ∃ t, (∀ x, x ≠ a → secant f a x ≠ t) ∧
      Function.Bijective (fun x ↦ if x = a then t else secant f a x) := by
  let instLocalAuto1 := Fintype.ofFinite K
  let slope : {x : K // x ≠ a} → K := fun x ↦ secant f a x
  have hinj : Function.Injective slope := fun x y he ↦ Subtype.ext (h x.2 y.2 he)
  have hcard : Fintype.card K = Fintype.card {x : K // x ≠ a} + 1 := by
    rw [Fintype.card_subtype_compl (· = a), Fintype.card_subtype_eq]
    have hc : 0 < Fintype.card K := Fintype.card_pos
    omega
  obtain ⟨t, ht, _⟩ := Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one
    slope hinj hcard
  have hmiss (x : K) (hx : x ≠ a) : secant f a x ≠ t := by
    intro he
    exact ht (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, he⟩)
  refine ⟨t, hmiss, ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro x y he
  by_cases hx : x = a <;> by_cases hy : y = a
  · exact hx.trans hy.symm
  · exact ((hmiss y hy).symm (by simpa only [hx, hy, ite_true, ite_false] using he)).elim
  · exact (hmiss x hx (by simpa only [hx, hy, ite_true, ite_false] using he)).elim
  · exact h hx hy (by simpa only [hx, hy, ite_false] using he)

private lemma tangent_sum {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (f T : K → K) (hT : ∀ a, Function.Bijective
      (fun x ↦ if x = a then T a else secant f a x))
    {a b : K} (hab : a ≠ b) :
    T a + T b = 2 * secant f a b := by
  let instLocalAuto2 := Fintype.ofFinite K
  -- Compare products of the slopes measured from the common secant.
  let z := secant f a b
  have hz : z * (b - a) = f b - f a :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  have hz' : secant f b a = z := by
    apply (div_eq_iff (sub_ne_zero.mpr hab)).mpr
    linear_combination hz
  let U : Finset K := (Finset.univ.erase a).erase b
  let P : K := ∏ x ∈ Finset.univ.erase (0 : K), x
  let A : K := ∏ x ∈ U, (secant f a x - z)
  let B : K := ∏ x ∈ U, (secant f b x - z)
  let C : K := ∏ x ∈ U, (x - a)
  let D : K := ∏ x ∈ U, (x - b)
  have hUne (x : K) (hx : x ∈ U) : x ≠ a ∧ x ≠ b :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun x hx ↦ (Finset.mem_erase.mp hx).1
  have hswap : (Finset.univ.erase b).erase a = U := by
    ext x
    simp [U, and_comm]
  have hA : (T a - z) * A = P := by
    have hp := product_diff _ (hT a) b
    rw [← Finset.prod_erase_mul _ _ (a := a) (by simp [hab])] at hp
    rw [hswap] at hp
    simp only [ite_eq_right hab.symm, ite_true] at hp
    dsimp only [P]
    rw [← hp, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    simp [(hUne x hx).1, z]
  have hB : (T b - z) * B = P := by
    have hp := product_diff _ (hT b) a
    rw [← Finset.prod_erase_mul _ _ (a := b) (by simp [hab.symm])] at hp
    simp only [ite_eq_right hab, ite_true, hz'] at hp
    dsimp only [P]
    rw [← hp, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    simp [(hUne x hx).2]
  have hC : (b - a) * C = P := by
    have hp := product_diff id Function.bijective_id a
    rw [← Finset.prod_erase_mul _ _ (a := b) (by simp [hab.symm])] at hp
    simpa only [id_eq, U, C, P, mul_comm] using hp
  have hD : (b - a) * D = -P := by
    have hp := product_diff id Function.bijective_id b
    rw [← Finset.prod_erase_mul _ _ (a := a) (by simp [hab]), hswap] at hp
    change D * (a - b) = P at hp
    linear_combination -hp
  have hmul : A * C = B * D := by
    dsimp only [A, B, C, D]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x hx
    have ha := sub_ne_zero.mpr (hUne x hx).1
    have hb := sub_ne_zero.mpr (hUne x hx).2
    unfold secant
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb]
    linear_combination -hz
  have hAB : A = -B := by
    apply mul_right_cancel₀ hP
    linear_combination -A * hC + B * hD + (b - a) * hmul
  have hBne : B ≠ 0 := fun hb ↦ hP (by simpa [hb] using hB.symm)
  rw [hAB] at hA
  change T a + T b = 2 * z
  apply mul_right_cancel₀ hBne
  linear_combination hB - hA

private lemma quadratic_of_injective_secants {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (f : K → K)
    (hf : ∀ a, Set.InjOn (secant f a) {x | x ≠ a}) :
    ∃ A B C : K, ∀ x, f x = A * x ^ 2 + B * x + C := by
  classical
  choose T hmiss hT using fun a ↦ missing_slope f a (hf a)
  have he (a b : K) : (T a + T b) * (b - a) = 2 * (f b - f a) := by
    by_cases hab : a = b
    · simp [hab]
    rw [tangent_sum f T hT hab, mul_assoc, secant,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hab))]
  refine ⟨f 1 - f 0 - T 0, T 0, f 0, fun x ↦ ?_⟩
  have h0x := he 0 x
  have h1x := he 1 x
  have h01 := he 0 1
  have hTx : T x = T 0 + (T 1 - T 0) * x := by
    linear_combination h0x - h1x - h01
  rw [hTx] at h0x
  apply mul_left_cancel₀ h2
  linear_combination -h0x + x ^ 2 * h01

private lemma monomial_power_injections {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1) {m n r s : ℕ}
    (hn : Odd n) (hr : Odd r) (hs : Even s)
    (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    Function.Injective (fun x : K ↦ x ^ m) ∧ Function.Injective (fun x : K ↦ x ^ n) ∧
      Function.Injective (fun x : K ↦ x ^ r) := by
  have hm_inj : Function.Injective (fun x : K ↦ x ^ m) := by
    intro a b he
    by_contra hab
    apply (by decide : ¬ (8 : ℕ) ≤ 4)
    apply hg.trans (girth_le_four_of_rectangle _ hab hne ?_)
    ext <;> simp [monomialLabel, hs.neg_pow, he]
  -- A collision in the odd exponent gives a hexagon with a midpoint in the first label.
  have hr_inj : Function.Injective (fun x : K ↦ x ^ r) := by
    intro a b he
    by_contra hab
    have hp : a ^ m ≠ b ^ m := fun h ↦ hab (hm_inj h)
    obtain ⟨w, hw⟩ := (Finite.injective_iff_bijective.mp hm_inj).2 ((a ^ m + b ^ m) / 2)
    change w ^ m = (a ^ m + b ^ m) / 2 at hw
    have hw' := (eq_div_iff h2).mp hw
    have haw : a ≠ w := fun h ↦ hp (by rw [← h] at hw'; linear_combination hw')
    have hwb : w ≠ b := fun h ↦ hp (by rw [h] at hw'; linear_combination -hw')
    apply (by decide : ¬ (8 : ℕ) ≤ 6)
    apply hg.trans (girth_le_six_of_hexagon _ haw hwb hab hne (neg_ne_zero.mpr one_ne_zero)
      one_ne_zero ?_)
    ext
    · simp only [monomialLabel, Prod.fst_add, Prod.fst_sub, Prod.fst_zero, one_pow, mul_one,
        hn.neg_pow, mul_neg, zero_pow hn.pos.ne', mul_zero, sub_zero, add_zero]
      linear_combination -hw'
    · simp [monomialLabel, hs.neg_pow, he]
  have hpair {a b : K} (hnab : a ^ n = b ^ n) (hsab : a ^ s = b ^ s) : a = b := by
    by_contra hab
    apply (by decide : ¬ (8 : ℕ) ≤ 4)
    apply hg.trans (girth_le_four_of_rectangle _ zero_ne_one hab ?_)
    ext <;> simp [monomialLabel, hnab, hsab]
  refine ⟨hm_inj, ?_, hr_inj⟩
  intro a b he
  by_contra hab
  change a ^ n = b ^ n at he
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.pos.ne'] at he
    exact hab ((pow_eq_zero_iff hn.pos.ne').mp he)
  -- A nontrivial odd root of unity gives three distinct first coordinates in one fiber.
  let t := a / b
  have ht : t ^ n = 1 := by
    change (a / b) ^ n = 1
    rw [div_pow, he, div_self (pow_ne_zero _ hb)]
  have ht₀ : t ≠ 0 := fun h ↦ by rw [h, zero_pow hn.pos.ne'] at ht; exact zero_ne_one ht
  have ht₁ : t ≠ 1 := fun h ↦ hab ((div_eq_iff hb).mp h |>.trans (one_mul _))
  have htn : t ≠ -1 := fun h ↦ hne (by rw [h, hn.neg_pow, one_pow] at ht; exact ht.symm)
  have ht₂ : t ^ 2 ≠ 1 := by
    intro he'
    have h : (t - 1) * (t + 1) = 0 := by linear_combination he'
    rcases mul_eq_zero.mp h with h | h
    · exact ht₁ (sub_eq_zero.mp h)
    · exact htn (eq_neg_of_add_eq_zero_left h)
  have htt : t ≠ t ^ 2 := by
    intro he'
    have h : t * (t - 1) = 0 := by linear_combination -he'
    exact ht₁ (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht₀))
  have htn₂ : (t ^ 2) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow]
  have hs₁₂ : (1 : K) ^ s ≠ (t ^ 2) ^ s :=
    fun h ↦ ht₂ ((hpair (by rw [one_pow, htn₂]) h).symm)
  have hs₂t : (t ^ 2) ^ s ≠ t ^ s := fun h ↦ htt ((hpair (htn₂.trans ht.symm) h).symm)
  let d := ((t ^ 2) ^ s - (1 : K) ^ s) / ((t ^ 2) ^ s - t ^ s)
  obtain ⟨w, hw⟩ := (Finite.injective_iff_bijective.mp hr_inj).2 d
  have hw' : w ^ r * ((t ^ 2) ^ s - t ^ s) = (t ^ 2) ^ s - (1 : K) ^ s :=
    (eq_div_iff (sub_ne_zero.mpr hs₂t)).mp hw
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, zero_pow hr.pos.ne', zero_mul] at hw'
    exact hs₁₂ (sub_eq_zero.mp hw'.symm).symm
  have hw₁ : w ≠ 1 := by
    intro h
    have hst : (1 : K) ^ s ≠ t ^ s := fun h' ↦ ht₁ ((hpair (by rw [one_pow, ht]) h').symm)
    rw [h, one_pow, one_mul] at hw'
    exact hst (by linear_combination hw')
  apply (by decide : ¬ (8 : ℕ) ≤ 6)
  apply hg.trans (girth_le_six_of_hexagon _ (a := 1) (b := 0) (c := w) (s := 1) (t := t)
    (u := t ^ 2) one_ne_zero hw₀.symm hw₁.symm ht₁.symm htt ht₂.symm ?_)
  ext
  · simp [monomialLabel, ht, htn₂]
  · simp only [monomialLabel, Prod.snd_add, Prod.snd_sub, Prod.snd_zero, one_pow,
      zero_pow hr.pos.ne', zero_mul, mul_one, sub_zero, zero_sub]
    rw [one_pow] at hw'
    linear_combination hw'

private def bilinearLabel {K : Type*} [Field K] (f g : K → K) (x y : K) : K × K :=
  (x * y, f x * g y)

private def reindexLabel {K A : Type*} [Add A] (F : K → K → A) (u v : K ≃ K) :
    algebraicGraph F ≃g algebraicGraph (fun x y ↦ F (u.symm x) (v.symm y)) where
  toEquiv := (u.prodCongr (Equiv.refl A)).sumCongr (v.prodCongr (Equiv.refl A))
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [algebraicGraph, fromRel_adj]

private lemma translated_secants_injective {K : Type*} [Field K]
    (f : K ≃ K) (g : K → K)
    (hg : 8 ≤ (algebraicGraph (bilinearLabel f g)).girth) (c a : K) :
    Set.InjOn (secant (fun x ↦ g (f.symm x + c)) a) {x | x ≠ a} := by
  intro b hba d hda he
  by_contra hbd
  change b ≠ a at hba
  change d ≠ a at hda
  have hba' : f.symm b ≠ f.symm a := fun h ↦ hba (f.symm.injective h)
  have had' : f.symm a ≠ f.symm d := fun h ↦ hda (f.symm.injective h).symm
  have hbd' : f.symm b ≠ f.symm d := fun h ↦ hbd (f.symm.injective h)
  -- Cycling the first coordinates and translating on the right cancels the bilinear label.
  apply (by decide : ¬ (8 : ℕ) ≤ 6)
  apply hg.trans (girth_le_six_of_hexagon _ (s := f.symm d + c) (t := f.symm b + c)
    (u := f.symm a + c) hba' had' hbd'
    (fun h ↦ hbd' (add_right_cancel h).symm)
    (fun h ↦ hba' (add_right_cancel h))
    (fun h ↦ had' (add_right_cancel h).symm) ?_)
  ext
  · simp only [bilinearLabel, Prod.fst_add, Prod.fst_sub, Prod.fst_zero]
    ring
  · simp only [bilinearLabel, Prod.snd_add, Prod.snd_sub, Prod.snd_zero, Equiv.apply_symm_apply]
    have hj := (div_eq_div_iff (sub_ne_zero.mpr hba) (sub_ne_zero.mpr hda)).mp he
    dsimp only [secant] at hj
    linear_combination -hj

private lemma quadratic_at_unique_root {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1) (f : K → K)
    (hf : ∀ a, Set.InjOn (secant f a) {x | x ≠ a}) (z : K)
    (hz : ∀ x, f x = 0 ↔ x = z) :
    ∃ A : K, ∀ x, f x = A * (x - z) ^ 2 := by
  obtain ⟨A, B, C, h⟩ := quadratic_of_injective_secants h2 f hf
  have hA : A ≠ 0 := by
    intro he
    have hsec {x : K} (hx : x ≠ 0) : secant f 0 x = B := by
      simp only [secant, h x, h 0, he, zero_mul, zero_add, mul_zero, add_sub_cancel_right,
        sub_zero]
      exact mul_div_cancel_right₀ _ hx
    exact hne (hf 0 (by simp : (1 : K) ≠ 0) (by simp : (-1 : K) ≠ 0)
      ((hsec one_ne_zero).trans (hsec (neg_ne_zero.mpr one_ne_zero)).symm))
  let D := 2 * A * z + B
  have hshift (x : K) : f x = A * (x - z) ^ 2 + D * (x - z) := by
    dsimp only [D]
    linear_combination h x - h z + (hz z).2 rfl
  let w := z - D / A
  have hcoef : A * (w - z) + D = 0 := by
    dsimp [w]
    field_simp
    ring
  have hw : f w = 0 := by
    calc
      f w = (w - z) * (A * (w - z) + D) := by rw [hshift]; ring
      _ = 0 := by rw [hcoef, mul_zero]
  have hwz := (hz w).1 hw
  have hdiv : D / A = 0 := by
    change z - D / A = z at hwz
    linear_combination -hwz
  have hD : D = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hA
  exact ⟨A, fun x ↦ by simpa [hD] using hshift x⟩

private lemma additive_of_large_girth {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1)
    (f : K ≃ K) (g : K → K) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hfneg : ∀ x, f (-x) = -f x) (hg₀ : ∀ x, g x = 0 ↔ x = 0) (hg₁ : g 1 = 1)
    (hg : 8 ≤ (algebraicGraph (bilinearLabel f g)).girth) :
    (∀ x, g x = (f x) ^ 2) ∧ (∀ x y, f (x + y) = f x + f y) := by
  have hshift (c : K) : ∃ A : K, ∀ x : K, g (x + c) = A * (f x + f c) ^ 2 := by
    let F : K → K := fun x ↦ g (f.symm x + c)
    have hr (x : K) : F x = 0 ↔ x = f (-c) := by
      change g (f.symm x + c) = 0 ↔ x = f (-c)
      rw [hg₀]
      constructor
      · intro hx
        have h : f.symm x = -c := by linear_combination hx
        rw [← f.apply_symm_apply x, h]
      · rintro rfl
        rw [f.symm_apply_apply, neg_add_cancel]
    obtain ⟨A, hA⟩ := quadratic_at_unique_root h2 hne F
      (translated_secants_injective f g hg c) _ hr
    exact ⟨A, fun x ↦ by simpa [F, hfneg] using hA (f x)⟩
  obtain ⟨A₀, hA₀⟩ := hshift 0
  have hA₀' : A₀ = 1 := by simpa [hf₀, hf₁, hg₁] using (hA₀ 1).symm
  have hsq (x : K) : g x = (f x) ^ 2 := by simpa [hA₀', hf₀] using hA₀ x
  refine ⟨hsq, fun x y ↦ ?_⟩
  have haddsq (u v : K) : (f (u + v)) ^ 2 = (f u + f v) ^ 2 := by
    obtain ⟨A, hA⟩ := hshift v
    by_cases hv : v = 0
    · simp [hv, hf₀]
    have hfv : f v ≠ 0 := fun h ↦ hv (f.injective (h.trans hf₀.symm))
    have hA' : A = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hfv)
      simpa [hf₀, hsq] using (hA 0).symm
    simpa [hA', hsq] using hA u
  have hprod : (f (x + y) - (f x + f y)) * (f (x + y) + (f x + f y)) = 0 := by
    linear_combination haddsq x y
  rcases mul_eq_zero.mp hprod with he | he
  · exact sub_eq_zero.mp he
  have he' : f (x + y) = -(f x + f y) := by linear_combination he
  have ht := haddsq (x + y) (-y)
  rw [add_neg_cancel_right, hfneg, he'] at ht
  have hz : (2 * f y) * (2 * (f x + f y)) = 0 := by linear_combination -ht
  rcases mul_eq_zero.mp hz with hy | hxy
  · have hyv : f y = 0 := (mul_eq_zero.mp hy).resolve_left h2
    have : y = 0 := f.injective (hyv.trans hf₀.symm)
    simp [this, hf₀]
  · have hxy' : f x + f y = 0 := (mul_eq_zero.mp hxy).resolve_left h2
    simp [he', hxy']

private def mapLabel {K A B : Type*} [Add A] [Add B]
    (F : K → K → A) (e : A ≃+ B) :
    algebraicGraph F ≃g algebraicGraph (fun x y ↦ e (F x y)) where
  toEquiv :=
    let v := (Equiv.refl K).prodCongr e.toEquiv
    v.sumCongr v
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [algebraicGraph, fromRel_adj, ← map_add]

private lemma classify_bilinearLabel {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1) (f : K ≃ K) (g : K → K)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hfneg : ∀ x, f (-x) = -f x)
    (hf_mul : ∀ x y, f (x * y) = f x * f y)
    (hg₀ : ∀ x, g x = 0 ↔ x = 0) (hg₁ : g 1 = 1)
    (hg : 8 ≤ (algebraicGraph (bilinearLabel f g)).girth) :
    Nonempty (algebraicGraph (bilinearLabel f g) ≃g
      algebraicGraph (monomialLabel (K := K) 1 1 1 2)) := by
  obtain ⟨hsq, hadd⟩ := additive_of_large_girth h2 hne f g hf₀ hf₁ hfneg hg₀ hg₁ hg
  let e : K ≃+ K := { f with map_add' := hadd }
  let e' := (AddEquiv.refl K).prodCongr e
  have hfun : (fun x y ↦ e' (monomialLabel (K := K) 1 1 1 2 x y)) = bilinearLabel f g := by
    funext x y
    change (x ^ 1 * y ^ 1, f (x ^ 1 * y ^ 2)) = (x * y, f x * g y)
    simp only [pow_one, hsq, hf_mul, pow_two]
  rw [← hfun]
  exact ⟨(mapLabel _ e').symm⟩

private lemma classify_even_last {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1) {m n r s : ℕ}
    (hm : Odd m) (hn : Odd n) (hr : Odd r) (hs : Even s)
    (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    Nonempty (algebraicGraph (monomialLabel (K := K) m n r s) ≃g
      algebraicGraph (monomialLabel (K := K) 1 1 1 2)) := by
  obtain ⟨hm_inj, hn_inj, hr_inj⟩ := monomial_power_injections h2 hne hn hr hs hg
  have hspos := (monomialGraph_pos hne hg).2.2.2
  let u : K ≃* K :=
    { Equiv.ofBijective (fun x : K ↦ x ^ m) (Finite.injective_iff_bijective.mp hm_inj) with
      map_mul' := fun x y ↦ mul_pow x y m }
  let v : K ≃* K :=
    { Equiv.ofBijective (fun x : K ↦ x ^ n) (Finite.injective_iff_bijective.mp hn_inj) with
      map_mul' := fun x y ↦ mul_pow x y n }
  let f : K ≃ K := u.symm.toEquiv.trans
    (Equiv.ofBijective (fun x : K ↦ x ^ r) (Finite.injective_iff_bijective.mp hr_inj))
  let g : K → K := fun y ↦ (v.symm y) ^ s
  have hu₀ : u 0 = 0 := zero_pow hm.pos.ne'
  have hv₀ : v 0 = 0 := zero_pow hn.pos.ne'
  have hu_neg : u (-1) = -1 := by change (-1 : K) ^ m = -1; rw [hm.neg_pow, one_pow]
  have hf (x : K) : f x = (u.symm x) ^ r := rfl
  have hf₀ : f 0 = 0 := by
    rw [hf, ← hu₀, u.symm_apply_apply, zero_pow hr.pos.ne', hu₀]
  have hf₁ : f 1 = 1 := by simp [hf]
  have hf_mul (x y : K) : f (x * y) = f x * f y := by rw [hf, map_mul, mul_pow, hf, hf]
  have hf_neg_one : f (-1) = -1 := by
    rw [hf, ← hu_neg, u.symm_apply_apply, hr.neg_pow, one_pow, hu_neg]
  have hfneg (x : K) : f (-x) = -f x := by
    rw [← neg_one_mul x, hf_mul, hf_neg_one, neg_one_mul]
  have hg₀ (x : K) : g x = 0 ↔ x = 0 := by
    change (v.symm x) ^ s = 0 ↔ x = 0
    rw [pow_eq_zero_iff hspos.ne', v.symm_apply_eq, hv₀]
  have hg₁ : g 1 = 1 := by simp [g]
  have hfun : (fun x y ↦ monomialLabel m n r s (u.toEquiv.symm x) (v.toEquiv.symm y)) =
      bilinearLabel f g := by
    funext x y
    change ((u.symm x) ^ m * (v.symm y) ^ n, (u.symm x) ^ r * (v.symm y) ^ s) =
      (x * y, f x * g y)
    rw [← hf]
    have hu (x : K) : (u.symm x) ^ m = x := u.apply_symm_apply x
    have hv (y : K) : (v.symm y) ^ n = y := v.apply_symm_apply y
    rw [hu, hv]
  have i : algebraicGraph (monomialLabel (K := K) m n r s) ≃g
      algebraicGraph (bilinearLabel f g) :=
    hfun ▸ reindexLabel (monomialLabel m n r s) u.toEquiv v.toEquiv
  have hlarge : 8 ≤ (algebraicGraph (bilinearLabel f g)).girth := i.girth_eq ▸ hg
  obtain ⟨j⟩ := classify_bilinearLabel h2 hne f g hf₀ hf₁ hfneg hf_mul hg₀ hg₁ hlarge
  exact ⟨i.trans j⟩

private lemma monomial_isomorphic {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (hne : (1 : K) ≠ -1) {m n r s : ℕ}
    (hg : 8 ≤ (algebraicGraph (monomialLabel (K := K) m n r s)).girth) :
    Nonempty (algebraicGraph (monomialLabel (K := K) m n r s) ≃g
      algebraicGraph (monomialLabel (K := K) 1 1 1 2)) := by
  rcases monomialGraph_parities hne hg with ⟨hm, hn, hr, hs⟩ | ⟨hm, hn, hr, hs⟩ |
    ⟨hm, hn, hr, hs⟩ | ⟨hm, hn, hr, hs⟩
  · let i : algebraicGraph (monomialLabel (K := K) m n r s) ≃g
        algebraicGraph (monomialLabel (K := K) s r n m) :=
      (monomialGraphCoordSwap m n r s).trans (monomialGraphSideSwap r s m n)
    obtain ⟨j⟩ := classify_even_last h2 hne hs hr hn hm (i.girth_eq ▸ hg)
    exact ⟨i.trans j⟩
  · let i := monomialGraphCoordSwap (K := K) m n r s
    obtain ⟨j⟩ := classify_even_last h2 hne hr hs hm hn (i.girth_eq ▸ hg)
    exact ⟨i.trans j⟩
  · let i := monomialGraphSideSwap (K := K) m n r s
    obtain ⟨j⟩ := classify_even_last h2 hne hn hm hs hr (i.girth_eq ▸ hg)
    exact ⟨i.trans j⟩
  · exact classify_even_last h2 hne hm hn hr hs hg

-- The proof needs only a finite field of odd characteristic. Keep the frozen hypotheses.
set_option linter.unusedVariables false in
/--
**Monomial graphs of girth eight.** Let $p$ be an odd prime, $e$ a natural number, $q = p^e$, and
$\mathbb{F}$ a field with $q$ elements, and suppose that either $p \ge 5$ and $e = 2^a 3^b$ for
some natural numbers $a, b$, or $3 \le q \le 10^{10}$. For natural numbers $m_2, n_2, m_3, n_3$,
let $G$ be the bipartite graph with two copies of $\mathbb{F}^3$ as its parts, in which
$(x_1, x_2, x_3)$ in the first part is adjacent to $(y_1, y_2, y_3)$ in the second part exactly
when $x_2 + y_2 = x_1^{m_2} y_1^{n_2}$ and $x_3 + y_3 = x_1^{m_3} y_1^{n_3}$, and let $\Gamma_3$
be the graph defined in the same way by $x_2 + y_2 = x_1 y_1$ and $x_3 + y_3 = x_1 y_1^2$. If
the girth of $G$ is at least $8$, then $G$ is isomorphic to $\Gamma_3$ and the girth of $G$ is
exactly $8$.

Source: V. Dmytrenko, F. Lazebnik, and J. Williford, "On monomial graphs of girth eight",
Finite Fields Appl. 13 (2007), 828–842, Theorem 3.
-/
public theorem monomialGraph_girth_eight_classification
    (p e q : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [CharP 𝔽 p]
    (hp : p.Prime) (hp_odd : Odd p) (hq : q = p ^ e)
    (hcard : Fintype.card 𝔽 = q)
    (hcase : (5 ≤ p ∧ ∃ a b : ℕ, e = 2 ^ a * 3 ^ b) ∨ (3 ≤ q ∧ q ≤ 10 ^ 10)) :
    ∀ m₂ n₂ m₃ n₃ : ℕ,
      let G : SimpleGraph (Sum (𝔽 × 𝔽 × 𝔽) (𝔽 × 𝔽 × 𝔽)) :=
        SimpleGraph.fromRel fun u v ↦
          match u, v with
          | Sum.inl (x₁, x₂, x₃), Sum.inr (y₁, y₂, y₃) =>
              x₂ + y₂ = x₁ ^ m₂ * y₁ ^ n₂ ∧
                x₃ + y₃ = x₁ ^ m₃ * y₁ ^ n₃
          | _, _ => False
      let Γ₃ : SimpleGraph (Sum (𝔽 × 𝔽 × 𝔽) (𝔽 × 𝔽 × 𝔽)) :=
        SimpleGraph.fromRel fun u v ↦
          match u, v with
          | Sum.inl (x₁, x₂, x₃), Sum.inr (y₁, y₂, y₃) =>
              x₂ + y₂ = x₁ * y₁ ∧ x₃ + y₃ = x₁ * y₁ ^ 2
          | _, _ => False
      8 ≤ G.girth → Nonempty (G ≃g Γ₃) ∧ G.girth = 8 := by
  intro m₂ n₂ m₃ n₃
  change 8 ≤ (explicitMonomialGraph 𝔽 m₂ n₂ m₃ n₃).girth →
    Nonempty (explicitMonomialGraph 𝔽 m₂ n₂ m₃ n₃ ≃g standardGraph 𝔽) ∧
      (explicitMonomialGraph 𝔽 m₂ n₂ m₃ n₃).girth = 8
  rw [← monomialGraph_eq (K := 𝔽) m₂ n₂ m₃ n₃, ← standardGraph_eq]
  have h2 : (2 : 𝔽) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff 𝔽 p 2).mp (by exact_mod_cast h)
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    exact (by decide : ¬Odd (2 : ℕ)) hp_odd
  have hne : (1 : 𝔽) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  intro hg
  exact ⟨monomial_isomorphic h2 hne hg, (monomialGraph_girth_le_eight_of_ge hne hg).antisymm hg⟩

end MetaMathlibExt
