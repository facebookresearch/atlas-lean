/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Binary Reed–Muller parameters -/

public section

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial Finset
open scoped ENat

private abbrev B := ZMod 2
private abbrev Terms (m r : ℕ) := {s : Finset (Fin m) // s.card ≤ r}
private def ones {m : ℕ} (x : Fin m → B) : Finset (Fin m) := univ.filter (x · ≠ 0)
private def pt {m : ℕ} (s : Finset (Fin m)) (i : Fin m) : B := if i ∈ s then 1 else 0
private lemma ones_pt {m : ℕ} (s : Finset (Fin m)) : ones (pt s) = s := by ext; simp [ones, pt]
private lemma pt_ones {m : ℕ} (x : Fin m → B) : pt (ones x) = x := by
  funext i; by_cases h : x i = 0
  · simp [ones, pt, h]
  · have h1 : x i = 1 := (by decide : ∀ a : B, a ≠ 0 → a = 1) _ h
    simp [ones, pt, h1]

private noncomputable def table (m r : ℕ) : (Terms m r → B) →ₗ[B] ((Fin m → B) → B) where
  toFun c x := ∑ s : Terms m r, if s.val ⊆ ones x then c s else 0
  map_add' c d := by
    ext x; simp only [Pi.add_apply, ← sum_add_distrib]; apply sum_congr rfl
    intro s _; split <;> simp_all
  map_smul' a c := by ext x; simp [Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite]

private lemma table_single {m r : ℕ} (s : Terms m r) (a : B) (x : Fin m → B) :
    table m r (Pi.single s a) x = if s.val ⊆ ones x then a else 0 := by
  classical
  change (∑ t : Terms m r, if t.val ⊆ ones x then Pi.single s a t else 0) = _
  rw [sum_eq_single s] <;> aesop (add simp Pi.single_apply)

/-- For exponents `e` nonzero on `s`, `∏ i ∈ s, x i ^ e i` is `1` if `s ⊆ ones x`, else `0`. -/
private lemma prod_pow_ones {m : ℕ} (x : Fin m → B) (s : Finset (Fin m)) (e : Fin m → ℕ)
    (he : ∀ i ∈ s, e i ≠ 0) : ∏ i ∈ s, x i ^ e i = if s ⊆ ones x then 1 else 0 := by
  calc ∏ i ∈ s, x i ^ e i = ∏ i ∈ s, if i ∈ ones x then (1 : B) else 0 := by
        refine prod_congr rfl fun i hi => ?_
        rw [← congrFun (pt_ones x) i, pt]
        split_ifs <;> simp [he i hi]
    _ = if s ⊆ ones x then 1 else 0 := by simp [prod_boole, subset_iff]

private lemma eval_powTerm {m : ℕ} (x : Fin m → B) (d : Fin m →₀ ℕ) (a : B) :
    eval x (monomial d a) = if d.support ⊆ ones x then a else 0 := by
  rw [eval_monomial, Finsupp.prod,
    prod_pow_ones x d.support d fun i hi => Finsupp.mem_support_iff.mp hi]
  split_ifs <;> simp

private lemma code_le_table {m r : ℕ} : code B (Fin m) r ≤ LinearMap.range (table m r) := by
  intro w hw
  obtain ⟨p, hp, he⟩ := mem_code_iff.mp hw
  have hdeg : p ∈ restrictTotalDegree (Fin m) B r := (mem_restrictTotalDegree (Fin m) r p).2 hp
  have eqn : w = ∑ d ∈ p.support, fun x => eval x (monomial d (p.coeff d)) := by
    funext x; rw [← he x]; conv_lhs => rw [p.as_sum, map_sum]
    simp
  rw [eqn]; apply Submodule.sum_mem; intro d hd
  have hsize : d.support.card ≤ r := calc
    _ = ∑ _i ∈ d.support, 1 := by simp
    _ ≤ ∑ i ∈ d.support, d i := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi)
    _ ≤ r := hdeg hd
  refine ⟨Pi.single (⟨d.support, hsize⟩ : Terms m r) (p.coeff d), ?_⟩
  funext x
  rw [table_single, eval_powTerm]

private noncomputable def poly {m r : ℕ} (c : Terms m r → B) : MvPolynomial (Fin m) B :=
  ∑ s : Terms m r, C (c s) * ∏ i ∈ s.val, X i

private lemma poly_spec {m r : ℕ} (c : Terms m r → B) :
    (poly c).totalDegree ≤ r ∧ (∀ i, (poly c).degreeOf i ≤ 1) ∧
      ∀ x, eval x (poly c) = table m r c x := by
  classical
  refine ⟨totalDegree_finsetSum_le fun s _ => ?_, fun i => (degreeOf_sum_le i _ _).trans
    (Finset.sup_le fun s _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add]
    exact (totalDegree_finsetProd _ _).trans (by simpa [totalDegree_X] using s.property)
  · refine (degreeOf_mul_le _ _ _).trans ?_
    simp only [degreeOf_C, zero_add]
    exact (degreeOf_prod_le _ _ _).trans (by
      by_cases hi : i ∈ s.val <;> simp [degreeOf_X, hi])
  · intro x; rw [poly, map_sum]; apply sum_congr rfl
    intro s _
    simpa [mul_ite] using
      congrArg (c s * ·) (prod_pow_ones x s.val (fun _ => 1) fun _ _ => one_ne_zero)

private lemma code_eq_table (m r : ℕ) : code B (Fin m) r = LinearMap.range (table m r) := by
  apply le_antisymm code_le_table
  rintro w ⟨c, rfl⟩
  exact mem_code_iff.mpr ⟨poly c, (poly_spec c).1, (poly_spec c).2.2⟩

/-- On the binary face with free coordinates `S` and fixed ones `U` disjoint from `S`,
a squarefree monomial with support `T` of size at most `S.card` sums to its coefficient if
`T = S`, and to zero otherwise. -/
lemma monomial_face {ι : Type*} [DecidableEq ι] (S U T : Finset ι) (hU : Disjoint S U)
    (hT : T.card ≤ S.card) (c : ZMod 2) :
    (∑ v ∈ S.powerset, if T ⊆ v ∪ U then c else 0) = if T = S then c else 0 := by
  have hinter : S.powerset.filter (fun v ↦ T ⊆ v ∪ U) = Icc (T \ U) S := by
    ext v
    simp only [mem_filter, mem_powerset, mem_Icc]
    grind
  rw [← sum_filter, hinter, sum_const, nsmul_eq_mul]
  by_cases he : T = S
  · subst T
    simp [sdiff_eq_self_of_disjoint hU]
  rw [ite_eq_right he]
  by_cases hsub : T \ U ⊆ S
  · have hlt : (T \ U).card < S.card := by
      apply card_lt_card (ssubset_of_subset_of_ne hsub ?_)
      intro h
      exact he ((eq_of_subset_of_card_le (h ▸ sdiff_subset : S ⊆ T) hT).symm)
    rw [card_Icc_finset hsub, Nat.cast_pow]
    simp [show (2 : ZMod 2) = 0 by decide, Nat.sub_ne_zero_of_lt hlt]
  · have hem : Icc (T \ U) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      exact hsub ((mem_Icc.mp hX).1.trans (mem_Icc.mp hX).2)
    simp [hem]

-- On a face with free coordinates s, a monomial sums to zero unless it uses all s.
-- The surviving term of largest size is consequently isolated, for every outside assignment.
private lemma face_sum {m r : ℕ} (c : Terms m r → B) (s : Terms m r)
    (hmax : ∀ t, c t ≠ 0 → t.val.card ≤ s.val.card)
    (u : Finset (Fin m)) (hu : Disjoint s.val u) :
    ∑ v ∈ s.val.powerset, table m r c (pt (v ∪ u)) = c s := by
  classical
  change (∑ v ∈ s.val.powerset, ∑ t : Terms m r, if t.val ⊆ ones (pt (v ∪ u)) then c t else 0) = _
  simp_rw [ones_pt]; rw [sum_comm]
  have calcTerm (t : Terms m r) :
      (∑ v ∈ s.val.powerset, if t.val ⊆ v ∪ u then c t else 0) = if t = s then c t else 0 := by
    by_cases h0 : c t = 0
    · simp [h0]
    · simpa only [Subtype.val_inj] using monomial_face s.val u t.val hu (hmax t h0) (c t)
  simp_rw [calcTerm]; simp

private lemma leading_term {m r : ℕ} {c : Terms m r → B} (hc : c ≠ 0) :
    ∃ s, c s ≠ 0 ∧ ∀ t, c t ≠ 0 → t.val.card ≤ s.val.card := by
  classical
  let S := univ.filter (fun t => c t ≠ 0)
  have hs : S.Nonempty := by
    by_contra! h
    apply hc; ext t; by_contra h0
    have ht : t ∈ S := mem_filter.mpr ⟨mem_univ _, h0⟩
    simp [h] at ht
  obtain ⟨s, hs, hmax⟩ := exists_max_image S (fun t => t.val.card) hs
  exact ⟨s, (mem_filter.mp hs).2, fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

private lemma table_inj (m r : ℕ) : Function.Injective (table m r) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc; by_contra hn
  obtain ⟨s, hs, hmax⟩ := leading_term hn
  have h := face_sum c s hmax ∅ (by simp)
  simp [hc] at h
  exact hs h.symm

private lemma terms_card (m r : ℕ) :
    Fintype.card (Terms m r) = ∑ i ∈ range (r + 1), m.choose i := by
  classical
  rw [Fintype.card_subtype]
  let S := (univ : Finset (Finset (Fin m))).filter (fun s => s.card ≤ r)
  change S.card = _
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (r + 1)) (fun s hs =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2))]
  apply sum_congr rfl; intro i hi
  have he : S.filter (fun s => s.card = i) = univ.powersetCard i := by
    have hi' : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    ext s; simp [S]; omega
  rw [he, card_powersetCard, card_univ, Fintype.card_fin]

private lemma weight_lower {m r : ℕ} {w : (Fin m → B) → B}
    (hw : w ∈ code B (Fin m) r) (hne : w ≠ 0) : 2 ^ (m - r) ≤ hammingNorm w := by
  classical
  obtain ⟨c, rfl⟩ := code_le_table hw
  have hc : c ≠ 0 := fun h => hne (h ▸ map_zero _)
  obtain ⟨s, hs, hmax⟩ := leading_term hc
  have hcard := card_le_card_of_surjOn (s := univ.filter (fun x => table m r c x ≠ 0))
    (t := s.valᶜ.powerset) (fun x => ones x \ s.val) (by
      intro u hu
      have hsub := mem_powerset.mp hu
      have hd : Disjoint s.val u := disjoint_left.mpr (fun i hi h => (mem_compl.mp (hsub h)) hi)
      have hsum := face_sum c s hmax u hd
      obtain ⟨v, hv, hvw⟩ := exists_ne_zero_of_sum_ne_zero (hsum ▸ hs)
      refine ⟨pt (v ∪ u), mem_filter.mpr ⟨mem_univ _, hvw⟩, ?_⟩
      dsimp only; rw [ones_pt]
      have hv' : v ⊆ s.val := mem_powerset.mp hv
      ext i; simp; grind [Finset.disjoint_left])
  rw [card_powerset, card_compl, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left s.property m)).trans hcard

private lemma weight_single {m r : ℕ} (s : Terms m r) :
    hammingNorm (table m r (Pi.single s 1)) = 2 ^ (m - s.val.card) := by
  classical
  rw [hammingNorm]
  calc
    _ = (Icc s.val univ).card := by
      apply card_bij (fun x _ => ones x)
      · intro x hx; simpa [table_single] using (mem_filter.mp hx).2
      · intro x _ y _ he; simpa [pt_ones] using congrArg pt he
      · intro t ht; use pt t; refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ones_pt t⟩
        simp [table_single, ones_pt, (mem_Icc.mp ht).1]
    _ = _ := by simp [card_Icc_finset (subset_univ s.val)]

/-- **Binary Reed–Muller parameters.** For $0 ≤ r ≤ m$, the binary Reed–Muller code of order
$r$ consists of the evaluations on the binary $m$-cube of multilinear polynomials of total
degree at most $r$. Its length is $2^m$, its dimension is $\sum_{i=0}^r \binom{m}{i}$, and
its minimum Hamming distance is $2^{m-r}$. This includes $m=r=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 9.1.3 and Theorem 9.3.3. Section 9.1 assumes positive $m$
and $r$; the order-zero case, including $m=0$, is proved here as well. -/
theorem binary_parameters (m r : ℕ) (hr : r ≤ m) :
    Fintype.card (Fin m → ZMod 2) = 2 ^ m ∧
    (∀ w : (Fin m → ZMod 2) → ZMod 2, w ∈ code (ZMod 2) (Fin m) r ↔
      ∃ p : MvPolynomial (Fin m) (ZMod 2), p.totalDegree ≤ r ∧
        (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x, MvPolynomial.eval x p = w x) ∧
    Module.finrank (ZMod 2) (code (ZMod 2) (Fin m) r) =
      ∑ i ∈ Finset.range (r + 1), m.choose i ∧
    (code (ZMod 2) (Fin m) r).minDist = ((2 ^ (m - r) : ℕ) : ℕ∞) := by
  classical
  refine ⟨by simp [ZMod.card], fun w => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hw; obtain ⟨c, rfl⟩ := code_le_table hw; exact ⟨poly c, poly_spec c⟩
  · rintro ⟨p, hp, _, he⟩; exact mem_code_iff.mpr ⟨p, hp, he⟩
  · rw [code_eq_table, LinearMap.finrank_range_of_inj (table_inj m r), Module.finrank_pi,
      terms_card]
  · rw [LinearCode.minDist_eq_minWeight]; apply le_antisymm
    · obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using hr)
      let t : Terms m r := ⟨s, hs.le⟩
      have hw := weight_single t
      have hne : table m r (Pi.single t 1) ≠ 0 := hammingNorm_pos_iff.mp (hw ▸ by positivity)
      have hm : table m r (Pi.single t 1) ∈ code B (Fin m) r := code_eq_table m r ▸ ⟨_, rfl⟩
      exact (LinearCode.minWeight_le hm hne).trans_eq (by simp [hw, t, hs])
    · apply LinearCode.le_minWeight_iff.mpr; intro w hw hne; exact_mod_cast weight_lower hw hne

end Cslib.CodingTheory.ReedMuller
