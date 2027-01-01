/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.ClosedSupport
public import MathlibExt.GroupTheory.SimplyReducible.CharacterCounts
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Normalizers
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Induced class functions for the dihedral centralizer
-/

namespace NilpotentMaximal.Internal

open SimplyReducible (rep deg deg_pos)
open BrauerSuzuki (coord)

/-! ## Averaging traces -/

open Finset

/-- For an endomorphism `T` of a finite-dimensional complex vector space with `T ^ h = 1` and
`h > 0`, the average of the traces of `T ^ i` for `0 ≤ i < h` is a natural number. -/
public theorem exists_nat_trace_average {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) {h : ℕ} (hh : 0 < h) (hT : T ^ h = 1) :
    ∃ m : ℕ, (h : ℂ)⁻¹ * ∑ i ∈ range h, LinearMap.trace ℂ V (T ^ i) = m := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set P : V →ₗ[ℂ] V := (h : ℂ)⁻¹ • ∑ i ∈ range h, T ^ i with hP
  have hTP : T * P = P := by
    have h1 : T * ∑ i ∈ range h, T ^ i = ∑ i ∈ range h, T ^ i := by
      rw [mul_sum]
      have h2 : ∑ i ∈ range h, T * T ^ i = ∑ i ∈ range h, T ^ (i + 1) :=
        sum_congr rfl fun i _ ↦ (pow_succ' T i).symm
      rw [h2]
      have h3 := sum_range_succ' (fun i ↦ T ^ i) h
      have h4 := sum_range_succ (fun i ↦ T ^ i) h
      rw [hT] at h4
      rw [h4, pow_zero] at h3
      exact (add_right_cancel h3).symm
    rw [hP, mul_smul_comm, h1]
  have hproj : LinearMap.IsProj (LinearMap.ker (T - 1)) P := by
    constructor
    · intro x
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      have := LinearMap.congr_fun hTP x
      rw [mul_apply_eq_comp] at this
      rw [this, one_apply_eq_self, sub_self]
    · intro x hx
      have hx' : T x = x := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx
        exact hx
      have hpow : ∀ i : ℕ, (T ^ i) x = x := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, mul_apply_eq_comp, hx', ih]
      rw [hP, LinearMap.smul_apply, LinearMap.sum_apply, sum_congr rfl fun i _ ↦ hpow i, sum_const,
        card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hh0, one_smul]
  refine ⟨Module.finrank ℂ (LinearMap.ker (T - 1)), ?_⟩
  rw [← hproj.trace, hP, map_smul, map_sum, smul_eq_mul]

/-! ## Small integral norms -/

open Finset

/-- If the squares of integers indexed by a finite set sum to one, one of them has square one and
all the others vanish on the set. -/
public lemma sum_sq_one {I : Type*} (s : Finset I) (f : I → ℤ)
    (h : ∑ i ∈ s, f i ^ 2 = 1) :
    ∃ p ∈ s, f p ^ 2 = 1 ∧ ∀ i ∈ s, i ≠ p → f i = 0 := by
  classical
  have hex : ∃ p ∈ s, f p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_congr rfl fun i hi ↦ by rw [hcon i hi]] at h
    simp at h
  obtain ⟨p, hp, hfp⟩ := hex
  have hsplit := add_sum_erase s (fun i ↦ f i ^ 2) hp
  rw [h] at hsplit
  have hnn : 0 ≤ ∑ i ∈ s.erase p, f i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hpos : 1 ≤ f p ^ 2 := by
    have := sq_nonneg (f p)
    have h0 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hfp
    omega
  have hzero : ∑ i ∈ s.erase p, f i ^ 2 = 0 := by omega
  refine ⟨p, hp, by omega, fun i hi hip ↦ ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i)).mp hzero i
    (mem_erase.mpr ⟨hip, hi⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

lemma sum_sq_two {I : Type*} (s : Finset I) (f : I → ℤ)
    (h : ∑ i ∈ s, f i ^ 2 = 2) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ f p ^ 2 = 1 ∧ f q ^ 2 = 1 ∧ ∀ i ∈ s, i ≠ p → i ≠ q → f i = 0 := by
  classical
  have hex : ∃ p ∈ s, f p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_congr rfl fun i hi ↦ by rw [hcon i hi]] at h
    simp at h
  obtain ⟨p, hp, hfp⟩ := hex
  have hsplit := add_sum_erase s (fun i ↦ f i ^ 2) hp
  rw [h] at hsplit
  have hnn : 0 ≤ ∑ i ∈ s.erase p, f i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hle : f p ^ 2 ≤ 2 := by omega
  have hbd : f p = 1 ∨ f p = -1 := by
    have h1 : -2 < f p := by nlinarith
    have h2 : f p < 2 := by nlinarith
    omega
  have hp1 : f p ^ 2 = 1 := by rcases hbd with h | h <;> rw [h] <;> norm_num
  obtain ⟨q, hq, hq1, hrest⟩ := sum_sq_one (s.erase p) f (by omega)
  refine ⟨p, hp, q, (mem_erase.mp hq).2, (mem_erase.mp hq).1.symm, hp1, hq1, fun i hi hip hiq ↦ ?_⟩
  exact hrest i (mem_erase.mpr ⟨hip, hi⟩) hiq

/- A row of integers with leading entry `1`, square sum `3` and orthogonal to positive degrees has
one more entry `1` and one entry `-1`. -/
lemma row_shape {I : Type*} [Fintype I] (o : I) (f : I → ℤ) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (hdo : d o = 1) (ho : f o = 1) (h3 : ∑ i, f i ^ 2 = 3)
    (h0 : ∑ i, f i * d i = 0) :
    ∃ p q : I, p ≠ o ∧ q ≠ o ∧ p ≠ q ∧ f p = 1 ∧ f q = -1 ∧
      ∀ i, i ≠ o → i ≠ p → i ≠ q → f i = 0 := by
  classical
  have hs := add_sum_erase univ (fun i ↦ f i ^ 2) (mem_univ o)
  simp only [ho] at hs
  rw [h3] at hs
  obtain ⟨p, hp, q, hq, hpq, hp1, hq1, hrest⟩ := sum_sq_two (univ.erase o) f (by omega)
  have hpo := (mem_erase.mp hp).1
  have hqo := (mem_erase.mp hq).1
  have hrest' : ∀ i, i ≠ o → i ≠ p → i ≠ q → f i = 0 := fun i h1 h2 h3 ↦
    hrest i (mem_erase.mpr ⟨h1, mem_univ _⟩) h2 h3
  have hsum : f o * d o + (f p * d p + f q * d q) = 0 := by
    rw [← h0]
    have e1 := add_sum_erase univ (fun i ↦ f i * (d i : ℤ)) (mem_univ o)
    have e2 := add_sum_erase (univ.erase o) (fun i ↦ f i * (d i : ℤ)) hp
    have hq' : q ∈ (univ.erase o).erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    have e3 := add_sum_erase ((univ.erase o).erase p) (fun i ↦ f i * (d i : ℤ)) hq'
    have e4 : ∑ i ∈ ((univ.erase o).erase p).erase q, f i * (d i : ℤ) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp only [mem_erase, mem_univ, and_true] at hi
      rw [hrest' i hi.2.2 hi.2.1 hi.1, zero_mul]
    rw [← e1, ← e2, ← e3, e4]
    ring
  rw [ho, hdo] at hsum
  have hsq : ∀ x : ℤ, x ^ 2 = 1 → x = 1 ∨ x = -1 := fun x hx ↦ by
    have : (x - 1) * (x + 1) = 0 := by ring_nf; omega
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hdp := hd p
  have hdq := hd q
  rcases hsq _ hp1 with hp' | hp' <;> rcases hsq _ hq1 with hq' | hq'
  · rw [hp', hq'] at hsum; push_cast at hsum; omega
  · exact ⟨p, q, hpo, hqo, hpq, hp', hq', hrest'⟩
  · exact ⟨q, p, hqo, hpo, hpq.symm, hq', hp', fun i h1 h2 h3 ↦ hrest' i h1 h3 h2⟩
  · rw [hp', hq'] at hsum; push_cast at hsum; omega

/- The common part of a family of rows. -/
lemma family_shape {I : Type*} [Fintype I] (o : I) (J : Finset ℕ)
    (M : ℕ → I → ℤ) (d : I → ℕ) (hd : ∀ i, 0 < d i) (hdo : d o = 1)
    (ho : ∀ j ∈ J, M j o = 1) (h3 : ∀ j ∈ J, ∑ i, M j i ^ 2 = 3)
    (h2 : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → ∑ i, M j i * M l i = 2)
    (h0 : ∀ j ∈ J, ∑ i, M j i * d i = 0) (hJ : 3 ≤ J.card) :
    ∃ (ε : ℤ) (Φ : I) (X : ℕ → I), (ε = 1 ∨ ε = -1) ∧ Φ ≠ o ∧
      (∀ j ∈ J, X j ≠ o ∧ X j ≠ Φ ∧ M j Φ = ε ∧ M j (X j) = -ε ∧
        ∀ i, i ≠ o → i ≠ Φ → i ≠ X j → M j i = 0) ∧
      ∀ j ∈ J, ∀ l ∈ J, j ≠ l → X j ≠ X l := by
  classical
  have hrow : ∀ j ∈ J, ∃ p q : I, p ≠ o ∧ q ≠ o ∧ p ≠ q ∧ M j p = 1 ∧ M j q = -1 ∧
      ∀ i, i ≠ o → i ≠ p → i ≠ q → M j i = 0 := fun j hj ↦
    row_shape o (M j) d hd hdo (ho j hj) (h3 j hj) (h0 j hj)
  have : Nonempty I := ⟨o⟩
  choose! p q hpo hqo hpq hp hq hr using hrow
  have hdot : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → M l (p j) - M l (q j) = 1 := by
    intro j hj l hl hjl
    have hs := h2 j hj l hl hjl
    have e1 := add_sum_erase univ (fun i ↦ M j i * M l i) (mem_univ o)
    have hp' : p j ∈ univ.erase o := mem_erase.mpr ⟨hpo j hj, mem_univ _⟩
    have e2 := add_sum_erase (univ.erase o) (fun i ↦ M j i * M l i) hp'
    have hq' : q j ∈ (univ.erase o).erase (p j) :=
      mem_erase.mpr ⟨(hpq j hj).symm, mem_erase.mpr ⟨hqo j hj, mem_univ _⟩⟩
    have e3 := add_sum_erase ((univ.erase o).erase (p j)) (fun i ↦ M j i * M l i) hq'
    have e4 : ∑ i ∈ ((univ.erase o).erase (p j)).erase (q j), M j i * M l i = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp only [mem_erase, mem_univ, and_true] at hi
      rw [hr j hj i hi.2.2 hi.2.1 hi.1, zero_mul]
    rw [← e1, ← e2, ← e3, e4, ho j hj, ho l hl, hp j hj, hq j hj] at hs
    linarith
  -- two rows share exactly one of the two entries
  have hxor : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → (p j = p l ∧ q j ≠ q l) ∨ (p j ≠ p l ∧ q j = q l) := by
    intro j hj l hl hjl
    have hs := hdot j hj l hl hjl
    have hval : ∀ i, i ≠ o → M l i = 1 ∧ i = p l ∨ M l i = -1 ∧ i = q l ∨
        M l i = 0 ∧ i ≠ p l ∧ i ≠ q l := by
      intro i hi
      by_cases h1 : i = p l
      · left; exact ⟨h1 ▸ hp l hl, h1⟩
      · by_cases h2 : i = q l
        · right; left; exact ⟨h2 ▸ hq l hl, h2⟩
        · right; right; exact ⟨hr l hl i hi h1 h2, h1, h2⟩
    have hne := hpq l hl
    rcases hval (p j) (hpo j hj) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩ <;>
      rcases hval (q j) (hqo j hj) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2', h2''⟩ <;>
      rw [h1, h2] at hs <;> try omega
    · exact Or.inl ⟨h1', h2''⟩
    · exact Or.inr ⟨h1', h2'⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hJ
  by_cases hcase : p a = p b
  · -- the common entry is `+1`
    have hall : ∀ l ∈ J, p l = p a := by
      intro l hl
      by_contra hne
      have hla : l ≠ a := fun h ↦ hne (h ▸ rfl)
      have hlb : l ≠ b := fun h ↦ hne (h ▸ hcase.symm)
      have h1 := hxor l hl a ha hla
      have h2 := hxor l hl b hb hlb
      have h3 := hxor a ha b hb hab
      rw [← hcase] at h2
      have q1 : q l = q a := by rcases h1 with h | h; exacts [absurd h.1 hne, h.2]
      have q2 : q l = q b := by rcases h2 with h | h; exacts [absurd h.1 hne, h.2]
      rcases h3 with h | h
      · exact h.2 (q1.symm.trans q2)
      · exact h.1 hcase
    refine ⟨1, p a, q, Or.inl rfl, hpo a ha, fun j hj ↦ ?_, fun j hj l hl hjl ↦ ?_⟩
    · have := hall j hj
      exact ⟨hqo j hj, this ▸ (hpq j hj).symm, this ▸ hp j hj, hq j hj, fun i h1 h2 h3 ↦
        hr j hj i h1 (this ▸ h2) h3⟩
    · rcases hxor j hj l hl hjl with h | h
      · exact h.2
      · exact absurd ((hall j hj).trans (hall l hl).symm) h.1
  · -- the common entry is `-1`
    have hall : ∀ l ∈ J, q l = q a := by
      intro l hl
      by_contra hne
      have hqab : q a = q b := by
        rcases hxor a ha b hb hab with h | h; exacts [absurd h.1 hcase, h.2]
      have hla : l ≠ a := fun h ↦ hne (h ▸ rfl)
      have hlb : l ≠ b := fun h ↦ hne (h ▸ hqab.symm)
      have q1 : p l = p a := by
        rcases hxor l hl a ha hla with h | h; exacts [h.1, absurd h.2 hne]
      have q2 : p l = p b := by
        rcases hxor l hl b hb hlb with h | h; exacts [h.1, absurd (h.2.trans hqab.symm) hne]
      exact hcase (q1.symm.trans q2)
    refine ⟨-1, q a, p, Or.inr rfl, hqo a ha, fun j hj ↦ ?_, fun j hj l hl hjl ↦ ?_⟩
    · have := hall j hj
      refine ⟨hpo j hj, this ▸ hpq j hj, this ▸ hq j hj, by rw [hp j hj]; norm_num, fun i h1 h2 h3 ↦
        hr j hj i h1 h3 (this ▸ h2)⟩
    · rcases hxor j hj l hl hjl with h | h
      · exact absurd ((hall j hj).trans (hall l hl).symm) h.2
      · exact h.1

/- The extra row attached to the character of order two has the same entry at `Φ`. -/
lemma extra_row {I : Type*} [Fintype I] (o : I) (J : Finset ℕ)
    (M : ℕ → I → ℤ) (d : I → ℕ) (hd : ∀ i, 0 < d i) (hdo : d o = 1) (hJ : 3 ≤ J.card)
    (ε : ℤ) (Φ : I) (X : ℕ → I) (hε : ε = 1 ∨ ε = -1) (hΦ : Φ ≠ o)
    (ho : ∀ j ∈ J, M j o = 1)
    (hX : ∀ j ∈ J, X j ≠ o ∧ X j ≠ Φ ∧ M j Φ = ε ∧ M j (X j) = -ε ∧
        ∀ i, i ≠ o → i ≠ Φ → i ≠ X j → M j i = 0)
    (hinj : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → X j ≠ X l)
    (N : I → ℤ) (hNo : N o = 1) (hN4 : ∑ i, N i ^ 2 = 4)
    (hN2 : ∀ j ∈ J, ∑ i, N i * M j i = 2) (hN0 : ∑ i, N i * d i = 0) : N Φ = ε := by
  classical
  have hμ : ∀ j ∈ J, N (X j) = N Φ - ε := by
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX j hj
    have hs := hN2 j hj
    have e1 := add_sum_erase univ (fun i ↦ N i * M j i) (mem_univ o)
    have hp' : Φ ∈ univ.erase o := mem_erase.mpr ⟨hΦ, mem_univ _⟩
    have e2 := add_sum_erase (univ.erase o) (fun i ↦ N i * M j i) hp'
    have hq' : X j ∈ (univ.erase o).erase Φ :=
      mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ _⟩⟩
    have e3 := add_sum_erase ((univ.erase o).erase Φ) (fun i ↦ N i * M j i) hq'
    have e4 : ∑ i ∈ ((univ.erase o).erase Φ).erase (X j), N i * M j i = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp only [mem_erase, mem_univ, and_true] at hi
      rw [h5 i hi.2.2 hi.2.1 hi.1, mul_zero]
    rw [← e1, ← e2, ← e3, e4, ho j hj, hNo, h3, h4] at hs
    rcases hε with rfl | rfl <;> linarith
  by_contra hne
  have hinjOn : Set.InjOn X J := fun a ha b hb hab ↦ by
    by_contra hn
    exact hinj a ha b hb hn hab
  have hne1 : ∀ j ∈ J, 1 ≤ N (X j) ^ 2 := by
    intro j hj
    rw [hμ j hj]
    have h0 : (N Φ - ε) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
    have := sq_nonneg (N Φ - ε)
    omega
  have e1 := add_sum_erase univ (fun i ↦ N i ^ 2) (mem_univ o)
  have hp' : Φ ∈ univ.erase o := mem_erase.mpr ⟨hΦ, mem_univ _⟩
  have e2 := add_sum_erase (univ.erase o) (fun i ↦ N i ^ 2) hp'
  have hsub : J.image X ⊆ (univ.erase o).erase Φ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(hX j hj).2.1, mem_erase.mpr ⟨(hX j hj).1, mem_univ _⟩⟩
  have e3 := sum_sdiff (f := fun i ↦ N i ^ 2) hsub
  rw [sum_image hinjOn] at e3
  have hge : (J.card : ℤ) ≤ ∑ j ∈ J, N (X j) ^ 2 := by
    calc (J.card : ℤ) = ∑ j ∈ J, 1 := by simp
      _ ≤ _ := sum_le_sum hne1
  have hrest : 0 ≤ ∑ i ∈ (univ.erase o).erase Φ \ J.image X, N i ^ 2 :=
    sum_nonneg fun i _ ↦ sq_nonneg _
  have hJ' : (3 : ℤ) ≤ J.card := by exact_mod_cast hJ
  have hΦ0 := sq_nonneg (N Φ)
  rw [hN4, ← e2, ← e3, hNo] at e1
  have hu : N Φ ^ 2 = 0 := by linarith
  have hu0 : N Φ = 0 := by simpa using hu
  have hr0 : ∑ i ∈ (univ.erase o).erase Φ \ J.image X, N i ^ 2 = 0 := by linarith
  have hz : ∀ i ∈ (univ.erase o).erase Φ \ J.image X, N i = 0 := fun i hi ↦ by
    have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (N i)).mp hr0 i hi
    simpa using this
  have f1 := add_sum_erase univ (fun i ↦ N i * (d i : ℤ)) (mem_univ o)
  have f2 := add_sum_erase (univ.erase o) (fun i ↦ N i * (d i : ℤ)) hp'
  have f3 := sum_sdiff (f := fun i ↦ N i * (d i : ℤ)) hsub
  rw [sum_image hinjOn] at f3
  have f4 : ∑ i ∈ (univ.erase o).erase Φ \ J.image X, N i * (d i : ℤ) = 0 :=
    sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
  have f5 : ∑ j ∈ J, N (X j) * (d (X j) : ℤ) = -ε * ∑ j ∈ J, (d (X j) : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hμ j hj, hu0, zero_sub]
  rw [hN0, ← f2, ← f3, f4, f5, hNo, hu0, hdo] at f1
  have hd3 : (J.card : ℤ) ≤ ∑ j ∈ J, (d (X j) : ℤ) := by
    calc (J.card : ℤ) = ∑ j ∈ J, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ ↦ by exact_mod_cast hd (X j)
  rcases hε with rfl | rfl
  · push_cast at f1; linarith
  · push_cast at f1; linarith

/-! ## Cyclic character sums -/

open Finset BurnsidePaqb

namespace DihedralOrder

/- Sums over a period may be reflected. -/
lemma sum_range_neg {h : ℕ} (hh : 0 < h) (f : ℤ → ℂ) (hf : ∀ i, f (i + h) = f i) :
    ∑ i ∈ range h, f (-(i : ℤ)) = ∑ i ∈ range h, f i := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ' (fun i : ℕ ↦ f i)]
  congr 1
  rw [← sum_range_reflect (fun i : ℕ ↦ f ((i + 1 : ℕ) : ℤ)) n]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n := mem_range.mp hi
  rw [← hf (-((i + 1 : ℕ) : ℤ))]
  congr 1
  push_cast
  have : ((n - 1 - i : ℕ) : ℤ) = n - 1 - i := by omega
  rw [this]
  ring

/-- The function `theta h j` subtracts two mutually inverse character values from two. -/
@[expose] public noncomputable def theta (h : ℕ) (j i : ℤ) : ℂ :=
  2 - Complex.exp (2 * Real.pi * Complex.I / h) ^ (i * j) -
    Complex.exp (2 * Real.pi * Complex.I / h) ^ (-(i * j))

/-- For `h > 0`, raising `exp (2πi / h)` to any integer multiple of `h` gives one. -/
public lemma zeta_zpow_h {h : ℕ} (hh : 0 < h) (a : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / h) ^ ((h : ℤ) * a) = 1 := by
  rw [zpow_mul, zpow_natCast, (Complex.isPrimitiveRoot_exp h hh.ne').pow_eq_one, one_zpow]

/-- For `h > 0`, adding `h` to the last argument of `theta h j` leaves it unchanged. -/
public lemma theta_add {h : ℕ} (hh : 0 < h) (j i : ℤ) : theta h j (i + h) = theta h j i := by
  unfold theta
  have hz : Complex.exp (2 * Real.pi * Complex.I / h) ≠ 0 := Complex.exp_ne_zero _
  have e1 : (i + h) * j = i * j + h * j := by ring
  have e2 : -(i * j + h * j) = -(i * j) + h * (-j) := by ring
  rw [e1, zpow_add₀ hz, zeta_zpow_h hh, e2, zpow_add₀ hz, zeta_zpow_h hh, mul_one, mul_one]

/-- Negating the argument leaves the cyclic character expression unchanged. -/
public lemma theta_neg (h : ℕ) (j i : ℤ) : theta h j (-i) = theta h j i := by
  unfold theta
  have e1 : -i * j = -(i * j) := by ring
  rw [e1, neg_neg]
  ring

/-- The cyclic expression vanishes at zero. -/
public lemma theta_zero (h : ℕ) (j : ℤ) : theta h j 0 = 0 := by
  unfold theta
  norm_num

lemma theta_add_mul {h : ℕ} (hh : 0 < h) (j i a : ℤ) : theta h j (i + h * a) = theta h j i := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← theta_add hh j (i + h * n)]
    congr 1; ring
  | pred n ih =>
    rw [← ih, ← theta_add hh j (i + h * (-n - 1))]
    congr 1; ring

lemma theta_emod {h : ℕ} (hh : 0 < h) (j i : ℤ) : theta h j (i % h) = theta h j i := by
  conv_rhs => rw [← Int.emod_add_mul_ediv i h]
  rw [theta_add_mul hh]

/-- For `h > 0`, the sum of `exp (2πi / h) ^ (k * a)` over `0 ≤ k < h` is `h` if `h ∣ a` and zero
otherwise. -/
public lemma sum_zeta {h : ℕ} (hh : 0 < h) (a : ℤ) :
    ∑ i ∈ range h, Complex.exp (2 * Real.pi * Complex.I / h) ^ ((i : ℤ) * a) =
      if (h : ℤ) ∣ a then (h : ℂ) else 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  have hp : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hterm : ∀ i ∈ range h, ζ ^ ((i : ℤ) * a) = (ζ ^ a) ^ i := by
    intro i _
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [sum_congr rfl hterm]
  split_ifs with hd
  · obtain ⟨b, rfl⟩ := hd
    rw [hζ, zeta_zpow_h hh]
    simp
  · have hne : ζ ^ a ≠ 1 := fun h1 ↦ hd ((hp.zpow_eq_one_iff_dvd a).mp h1)
    have hpow : (ζ ^ a) ^ h = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, hζ, zeta_zpow_h hh]
    have := mul_neg_geom_sum (ζ ^ a) h
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.symm)

/-- For `h > 0` not dividing `j`, the sum of `theta h j` over a period is `2h`. -/
public lemma sum_theta {h : ℕ} (hh : 0 < h) (j : ℤ) (hj : ¬ (h : ℤ) ∣ j) :
    ∑ i ∈ range h, theta h j i = 2 * h := by
  have h1 := sum_zeta hh j
  have h2 := sum_zeta hh (-j)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at h1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd ((dvd_neg).mp h) hj] at h2
  unfold theta
  rw [sum_sub_distrib, sum_sub_distrib, h1]
  have h3 : ∑ i ∈ range h, Complex.exp (2 * Real.pi * Complex.I / h) ^ (-((i : ℤ) * j)) = 0 := by
    rw [← h2]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1; ring
  rw [h3, sum_const, card_range]
  simp
  ring

/- The sum of a product of two `theta`s over a period. -/
lemma sum_theta_mul {h : ℕ} (hh : 0 < h) (j l : ℤ) (hj : ¬ (h : ℤ) ∣ j) (hl : ¬ (h : ℤ) ∣ l) :
    ∑ i ∈ range h, theta h j i * theta h l i =
      4 * h + (if (h : ℤ) ∣ j + l then 2 * (h : ℂ) else 0) +
        (if (h : ℤ) ∣ j - l then 2 * (h : ℂ) else 0) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  have hz : ζ ≠ 0 := Complex.exp_ne_zero _
  have hexp : ∀ i ∈ range h, theta h j i * theta h l i =
      4 - 2 * ζ ^ ((i : ℤ) * j) - 2 * ζ ^ ((i : ℤ) * (-j)) - 2 * ζ ^ ((i : ℤ) * l) -
        2 * ζ ^ ((i : ℤ) * (-l)) + ζ ^ ((i : ℤ) * (j + l)) + ζ ^ ((i : ℤ) * (j - l)) +
        ζ ^ ((i : ℤ) * (-(j - l))) + ζ ^ ((i : ℤ) * (-(j + l))) := by
    intro i _
    have e1 : ζ ^ ((i : ℤ) * (j + l)) = ζ ^ ((i : ℤ) * j) * ζ ^ ((i : ℤ) * l) := by
      rw [← zpow_add₀ hz]; congr 1; ring
    have e2 : ζ ^ ((i : ℤ) * (j - l)) = ζ ^ ((i : ℤ) * j) * ζ ^ ((i : ℤ) * (-l)) := by
      rw [← zpow_add₀ hz]; congr 1; ring
    have e3 : ζ ^ ((i : ℤ) * (-(j - l))) = ζ ^ ((i : ℤ) * (-j)) * ζ ^ ((i : ℤ) * l) := by
      rw [← zpow_add₀ hz]; congr 1; ring
    have e4 : ζ ^ ((i : ℤ) * (-(j + l))) = ζ ^ ((i : ℤ) * (-j)) * ζ ^ ((i : ℤ) * (-l)) := by
      rw [← zpow_add₀ hz]; congr 1; ring
    have e5 : -((i : ℤ) * j) = (i : ℤ) * (-j) := by ring
    have e6 : -((i : ℤ) * l) = (i : ℤ) * (-l) := by ring
    unfold theta
    rw [← hζ, e5, e6, e1, e2, e3, e4]
    ring
  rw [sum_congr rfl hexp]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range]
  rw [hζ, sum_zeta hh, sum_zeta hh, sum_zeta hh, sum_zeta hh, sum_zeta hh, sum_zeta hh,
    sum_zeta hh, sum_zeta hh]
  simp only [dvd_neg, hj, hl, ite_false]
  split_ifs <;> simp <;> ring

end DihedralOrder

/-! ## The fusion conditions and the induced class function -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G]

/-- The dihedral setup specifies a rotation of order `h ≥ 8` divisible by four, an inverting
involution outside the rotation subgroup, control of fusion on nonidentity rotations by the two
cosets, and conjugacy of all involutions to the half-turn. -/
public structure Setup (r s : G) (h : ℕ) : Prop where
  /-- The rotation order `h` is at least eight. -/
  h8 : 8 ≤ h
  /-- The rotation order `h` is divisible by four. -/
  h4 : 4 ∣ h
  /-- The element `r` has order `h`. -/
  order : orderOf r = h
  /-- The square of `s` is the identity. -/
  sq : s * s = 1
  /-- Conjugation by `s` inverts `r`. -/
  conj : s * r * s⁻¹ = r⁻¹
  /-- The element `s` is not a power of `r`. -/
  notMem : s ∉ Subgroup.zpowers r
  /-- Any element conjugating a nonidentity rotation to a rotation belongs to one of the cosets
  `⟨r⟩` and `s⁻¹⟨r⟩`. -/
  norm : ∀ (u : G) (i l : ℤ), ¬ (h : ℤ) ∣ i → u * r ^ i * u⁻¹ = r ^ l →
    u ∈ Subgroup.zpowers r ∨ s * u ∈ Subgroup.zpowers r
  /-- Every nonidentity element squaring to one is conjugate to `r ^ (h / 2)`. -/
  involution : ∀ t : G, t * t = 1 → t ≠ 1 → IsConj (r ^ (h / 2)) t

variable {r s : G} {h : ℕ}

omit [Fintype G] in
/-- In the dihedral setup the rotation order is positive. -/
public lemma Setup.pos (H : Setup r s h) : 0 < h := by have := H.h8; omega

omit [Fintype G] in
/-- In `Setup r s h`, two powers of `r` agree exactly when their exponents agree modulo `h`. -/
public lemma Setup.zpow_eq_iff (H : Setup r s h) (a b : ℤ) : r ^ a = r ^ b ↔ (h : ℤ) ∣ a - b := by
  rw [← H.order, orderOf_dvd_sub_iff_zpow_eq_zpow]

omit [Fintype G] in
/-- In `Setup r s h`, conjugation by `s` inverts every rotation. -/
public lemma Setup.conj_zpow (H : Setup r s h) (i : ℤ) : s * r ^ i * s⁻¹ = r ^ (-i) := by
  rw [← _root_.conj_zpow, H.conj, inv_zpow, zpow_neg]

open Classical in
/-- Sum `theta h j i` over `0 ≤ i < h` with `r ^ i = x`, giving zero off the rotation subgroup. -/
@[expose] public noncomputable def Theta (r : G) (h : ℕ) (j : ℤ) (x : G) : ℂ :=
  ∑ i ∈ range h, if r ^ i = x then theta h j i else 0

omit [Fintype G] in
lemma Theta_zpow (H : Setup r s h) (j i : ℤ) : Theta r h j (r ^ i) = theta h j i := by
  classical
  have hh := H.pos
  have h0 : 0 ≤ i % h := Int.emod_nonneg _ (by omega)
  have h1 : i % h < h := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hnh : n < h := by omega
  have hrn : r ^ n = r ^ i := by
    rw [← zpow_natCast, H.zpow_eq_iff, ← hn]
    exact ⟨-(i / h), by rw [Int.emod_def]; ring⟩
  unfold Theta
  rw [sum_eq_single n]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrn h, ← hn, theta_emod hh]
  · intro b hb hbn
    refine ite_eq_right_iff.mpr fun he ↦ absurd ?_ hbn
    have : r ^ b = r ^ n := he.trans hrn.symm
    exact pow_injOn_Iio_orderOf (by rw [H.order]; exact mem_range.mp hb)
      (by rw [H.order]; exact hnh)
      this
  · intro hcon
    exact absurd (mem_range.mpr hnh) hcon

omit [Fintype G] in
/-- The extended function vanishes outside the cyclic subgroup. -/
public lemma Theta_of_notMem (j : ℤ) {x : G} (hx : x ∉ Subgroup.zpowers r) : Theta r h j x = 0 := by
  classical
  refine sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun he ↦ absurd ?_ hx
  rw [← he]
  exact Subgroup.npow_mem_zpowers r i

/-- For a finite group, `Psi r h j` sums `Theta r h j` over conjugators and scales by `(2h)⁻¹`. -/
@[expose] public noncomputable def Psi (r : G) (h : ℕ) (j : ℤ) (g : G) : ℂ :=
  (2 * h : ℂ)⁻¹ * ∑ u : G, Theta r h j (u * g * u⁻¹)

/-- In a finite group, `Psi r h j` is invariant under conjugation. -/
public lemma Psi_isClassFun (r : G) (h : ℕ) (j : ℤ) : IsClassFun G (Psi r h j) := by
  intro g x
  unfold Psi
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulRight, mul_inv_rev]
  congr 1
  group

/-- In a finite group, pairing `Psi r h j` with a class function `F` by summing their product
gives the cyclic sum of `theta h j i * F (r ^ i)` for `0 ≤ i < h`, scaled by `|G| / (2h)`. -/
public lemma sum_Psi_mul (r : G) (h : ℕ) (j : ℤ) {F : G → ℂ} (hF : IsClassFun G F) :
    ∑ g, Psi r h j g * F g =
      (Nat.card G : ℂ) * (2 * h : ℂ)⁻¹ * ∑ i ∈ range h, theta h j i * F (r ^ i) := by
  classical
  have h1 : ∀ u : G, ∑ g, Theta r h j (u * g * u⁻¹) * F g = ∑ g, Theta r h j g * F g := by
    intro u
    refine Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun g ↦ ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
    rw [hF g u]
  have h2 : ∑ g, Theta r h j g * F g = ∑ i ∈ range h, theta h j i * F (r ^ i) := by
    unfold Theta
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_eq_single (r ^ i)]
    · simp
    · intro x hx
      rw [ite_eq_right_iff.mpr fun he ↦ absurd he.symm hx, zero_mul]
  calc ∑ g, Psi r h j g * F g
      = (2 * h : ℂ)⁻¹ * ∑ g, ∑ u : G, Theta r h j (u * g * u⁻¹) * F g := by
        unfold Psi
        rw [mul_sum]
        refine sum_congr rfl fun g _ ↦ ?_
        rw [mul_assoc, sum_mul]
    _ = (2 * h : ℂ)⁻¹ * ∑ u : G, ∑ g, Theta r h j (u * g * u⁻¹) * F g := by rw [sum_comm]
    _ = _ := by
        rw [sum_congr rfl fun u _ ↦ (h1 u).trans h2, sum_const, card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
        ring

open Classical in
/-- In a finite group with `Setup r s h`, summing `c` over a translate of `⟨r⟩` gives `h * c`. -/
public lemma sum_mem_zpowers (H : Setup r s h) (c : ℂ) (a : G) :
    ∑ u : G, (if a * u ∈ Subgroup.zpowers r then c else 0) = h * c := by
  have h1 : ∑ u : G, (if a * u ∈ Subgroup.zpowers r then c else 0) =
      ∑ u : G, (if u ∈ Subgroup.zpowers r then c else 0) :=
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun u ↦ by
      simp only [Equiv.coe_mulLeft]; split_ifs <;> simp_all
  rw [h1, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [← H.order, ← Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a finite group with `Setup r s h`, `Psi r h j` at `r ^ i` equals `theta h j i`. -/
public lemma Psi_zpow (H : Setup r s h) (j i : ℤ) : Psi r h j (r ^ i) = theta h j i := by
  classical
  have hh := H.pos
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold Psi
  by_cases hi : (h : ℤ) ∣ i
  · have h1 : r ^ i = 1 := by
      have := (H.zpow_eq_iff i 0).mpr (by simpa using hi)
      simpa using this
    have h2 : theta h j i = 0 := by
      rw [← theta_emod hh, Int.emod_eq_zero_of_dvd hi, theta_zero]
    have h3 : ∀ u : G, Theta r h j (u * r ^ i * u⁻¹) = 0 := by
      intro u
      rw [h1, mul_one, mul_inv_cancel, ← h1, Theta_zpow H, h2]
    rw [sum_congr rfl fun u _ ↦ h3 u, h2]
    simp
  · have h1 : ∀ u : G, Theta r h j (u * r ^ i * u⁻¹) =
        (if 1 * u ∈ Subgroup.zpowers r then theta h j i else 0) +
          (if s * u ∈ Subgroup.zpowers r then theta h j i else 0) := by
      intro u
      rw [one_mul]
      by_cases hu : u ∈ Subgroup.zpowers r
      · obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
        have hsu : s * r ^ a ∉ Subgroup.zpowers r := fun hcon ↦
          H.notMem ((Subgroup.mul_mem_cancel_right _ hu).mp hcon)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, ite_eq_right_iff.mpr fun h ↦ absurd h hsu,
          add_zero]
        have : r ^ a * r ^ i * (r ^ a)⁻¹ = r ^ i := by
          rw [← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
        rw [this, Theta_zpow H]
      · by_cases hsu : s * u ∈ Subgroup.zpowers r
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, ite_eq_left_iff.mpr fun h ↦ absurd hsu h,
            zero_add]
          obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hsu
          have hu' : u = s⁻¹ * r ^ a := by rw [ha]; group
          have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_left H.sq
          have : u * r ^ i * u⁻¹ = r ^ (-i) := by
            rw [← H.conj_zpow, hu', hs']
            have : s * r ^ a * r ^ i * (s * r ^ a)⁻¹ = s * (r ^ a * r ^ i * (r ^ a)⁻¹) * s⁻¹ := by
              group
            rw [this, ← zpow_add, add_comm, zpow_add, mul_inv_cancel_right, hs']
          rw [this, Theta_zpow H, theta_neg]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, ite_eq_right_iff.mpr fun h ↦ absurd h hsu,
            add_zero]
          refine Theta_of_notMem j fun hcon ↦ ?_
          obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp hcon
          rcases H.norm u i l hi hl.symm with h | h
          · exact hu h
          · exact hsu h
    rw [sum_congr rfl fun u _ ↦ h1 u, sum_add_distrib, sum_mem_zpowers H, sum_mem_zpowers H]
    field_simp
    ring

end DihedralOrder

/-! ## Integral coefficients in the irreducible basis -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

omit [Fintype G] in
lemma isClassFun_inv {F : G → ℂ} (hF : IsClassFun G F) : IsClassFun G fun g ↦ F g⁻¹ := by
  intro g u
  have : (u * g * u⁻¹)⁻¹ = u * g⁻¹ * u⁻¹ := by group
  simp only [this]
  exact hF _ _

/-- In a finite group the coefficient of `c` in `Psi r h j` is the sum over `0 ≤ i < h` of
`theta h j i` times the character at `(r ^ i)⁻¹`, scaled by `(2h)⁻¹`. -/
public lemma coeff_eq (r : G) (h : ℕ) (j : ℤ) (c : Irr G) :
    coord c (Psi r h j) =
      (2 * h : ℂ)⁻¹ * ∑ i ∈ range h, theta h j i * Irr.charFun G c (r ^ i)⁻¹ := by
  change (Nat.card G : ℂ)⁻¹ * ∑ g, Psi r h j g * Irr.charFun G c g⁻¹ = _
  rw [sum_Psi_mul r h j (isClassFun_inv fun g u ↦ Irr.charFun_classfun G c g u)]
  have := (NeZero.ne (Nat.card G : ℂ))
  field_simp

omit [Fintype G] in
/-- In `Setup r s h`, an irreducible character agrees on inverse rotations. -/
public lemma Setup.charFun_inv (H : Setup r s h) (c : Irr G) (i : ℤ) :
    Irr.charFun G c (r ^ (-i)) = Irr.charFun G c (r ^ i) := by
  rw [← H.conj_zpow, Irr.charFun_classfun]

omit [Fintype G] in
/- The multiplicity of a linear character of the cyclic group is a natural number. -/
lemma exists_nat_mult [Finite G] (H : Setup r s h) (j : ℤ) (c : Irr G) :
    ∃ m : ℕ, (h : ℂ)⁻¹ * ∑ i ∈ range h,
      Complex.exp (2 * Real.pi * Complex.I / h) ^ ((i : ℤ) * j)
        * Irr.charFun G c (r ^ i)⁻¹ = m := by
  let _ : Fintype G := Fintype.ofFinite G
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  set V := (Irr.repBundle G c).1
  let ρ : Representation ℂ G V := V.ρ
  let T : V →ₗ[ℂ] V := (ζ ^ j) • ρ r⁻¹
  have hpow : ∀ i : ℕ, T ^ i = (ζ ^ ((i : ℤ) * j)) • ρ (r ^ i)⁻¹ := by
    intro i
    have : T ^ i = (ζ ^ j) ^ i • (ρ r⁻¹) ^ i := smul_pow _ _ _
    rw [this, ← map_pow, inv_pow, mul_comm (i : ℤ) j, zpow_mul, zpow_natCast]
  have hT : T ^ h = 1 := by
    rw [hpow, hζ, zeta_zpow_h H.pos, one_smul, ← H.order, pow_orderOf_eq_one, inv_one, map_one]
  obtain ⟨m, hm⟩ := exists_nat_trace_average T H.pos hT
  refine ⟨m, hm ▸ ?_⟩
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hpow, map_smul, smul_eq_mul, Irr.charFun_eq_repBundle_char]
  rfl

/- The coefficients of `Psi` are integers. -/
lemma exists_int_coeff (H : Setup r s h) (j : ℤ) (c : Irr G) :
    ∃ m : ℤ, coord c (Psi r h j) = m := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  obtain ⟨a, ha⟩ := exists_nat_mult H 0 c
  obtain ⟨b, hb⟩ := exists_nat_mult H j c
  have hinv : ∀ i : ℕ, (r ^ i)⁻¹ = r ^ (-(i : ℤ)) := fun i ↦ by rw [zpow_neg, zpow_natCast]
  have hb' : (h : ℂ)⁻¹ * ∑ i ∈ range h, ζ ^ (-((i : ℤ) * j)) * Irr.charFun G c (r ^ i)⁻¹ = b := by
    rw [← hb]
    congr 1
    have h1 := sum_range_neg H.pos (fun i : ℤ ↦ ζ ^ (i * j) * Irr.charFun G c (r ^ (-i))) (by
      intro i
      have e1 : (i + h) * j = i * j + h * j := by ring
      have e2 : r ^ (-(i + h)) = r ^ (-i) := (H.zpow_eq_iff _ _).mpr ⟨-1, by ring⟩
      rw [e1, zpow_add₀ (Complex.exp_ne_zero _), hζ, zeta_zpow_h H.pos, mul_one, e2])
    simp only [hinv]
    rw [← h1]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [neg_neg]
    rw [H.charFun_inv, neg_mul]
  refine ⟨a - b, ?_⟩
  rw [coeff_eq]
  have h2 : ∑ i ∈ range h, theta h j i * Irr.charFun G c (r ^ i)⁻¹ =
      2 * ∑ i ∈ range h, ζ ^ ((i : ℤ) * 0) * Irr.charFun G c (r ^ i)⁻¹ -
        ∑ i ∈ range h, ζ ^ ((i : ℤ) * j) * Irr.charFun G c (r ^ i)⁻¹ -
        ∑ i ∈ range h, ζ ^ (-((i : ℤ) * j)) * Irr.charFun G c (r ^ i)⁻¹ := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold theta
    rw [mul_zero, zpow_zero]
    ring
  have e1 := (inv_mul_eq_iff_eq_mul₀ hh0).mp ha
  have e2 := (inv_mul_eq_iff_eq_mul₀ hh0).mp hb
  have e3 := (inv_mul_eq_iff_eq_mul₀ hh0).mp hb'
  rw [h2, e1, e2, e3]
  push_cast
  field_simp
  ring

lemma coeff_triv (H : Setup r s h) {j : ℤ} (hj : ¬ (h : ℤ) ∣ j) :
    coord (Irr.triv G) (Psi r h j) = 1 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'
  rw [coeff_eq]
  simp only [Irr.charFun_triv, mul_one]
  rw [sum_theta H.pos j hj]
  field_simp

lemma Psi_expand (r : G) (h : ℕ) (j : ℤ) (g : G) :
    Psi r h j g = ∑ c : Irr G, coord c (Psi r h j) * Irr.charFun G c g := by
  have h1 := congrFun (classfun_expand G (Psi_isClassFun r h j)) g
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

lemma sum_coeff_mul (H : Setup r s h) (j l : ℤ) :
    ∑ c : Irr G, coord c (Psi r h j) * coord c (Psi r h l) =
      (2 * h : ℂ)⁻¹ * ∑ i ∈ range h, theta h j i * theta h l i := by
  have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g, Psi r h j g * Psi r h l g⁻¹ =
      ∑ c : Irr G, coord c (Psi r h j) * coord c (Psi r h l) := by
    have : ∀ g, Psi r h j g * Psi r h l g⁻¹ =
        ∑ c : Irr G, coord c (Psi r h l) * (Psi r h j g * Irr.charFun G c g⁻¹) := by
      intro g
      rw [Psi_expand r h l g⁻¹, mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      ring
    rw [sum_congr rfl fun g _ ↦ this g, sum_comm, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [← mul_sum]
    conv_rhs => lhs; change (Nat.card G : ℂ)⁻¹ * ∑ g, Psi r h j g * Irr.charFun G c g⁻¹
    ring
  rw [← h1, sum_Psi_mul r h j (isClassFun_inv (Psi_isClassFun r h l))]
  have hc := (NeZero.ne (Nat.card G : ℂ))
  have h2 : ∀ i ∈ range h, theta h j i * Psi r h l (r ^ i)⁻¹ = theta h j i * theta h l i := by
    intro i _
    have : (r ^ i)⁻¹ = r ^ (-(i : ℤ)) := by rw [zpow_neg, zpow_natCast]
    rw [this, Psi_zpow H, theta_neg]
  rw [sum_congr rfl h2]
  field_simp

end DihedralOrder

/-! ## The family of irreducible characters -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

lemma not_dvd_of_mem {j : ℕ} (hj : j ∈ Icc 1 (h / 2 - 1)) : ¬ (h : ℤ) ∣ j := by
  rw [mem_Icc] at hj
  intro hd
  have h1 : (h : ℤ) ≤ j := Int.le_of_dvd (by omega) hd
  omega

/-- For a finite group with `Setup r s h`, there are a sign `ε`, a nontrivial irreducible `Φ` and
irreducibles `X j` with `Psi r h j = 1 + ε Φ - ε (X j)` for `1 ≤ j < h/2`, where `Φ` alone among
nontrivial irreducibles has coefficient `ε` throughout that range and its coefficient is also `ε` at
`h/2`. -/
public theorem exists_irr_family (H : Setup r s h) :
    ∃ (ε : ℤ) (Φ : Irr G) (X : ℕ → Irr G), (ε = 1 ∨ ε = -1) ∧ Φ ≠ Irr.triv G ∧
      (∀ j ∈ Icc 1 (h / 2 - 1), ∀ g, Psi r h j g =
        1 + ε * Irr.charFun G Φ g - ε * Irr.charFun G (X j) g) ∧
      (∀ j ∈ Icc 1 (h / 2), coord Φ (Psi r h j) = ε) ∧
      (∀ c, c ≠ Irr.triv G → (∀ j ∈ Icc 1 (h / 2 - 1), coord c (Psi r h j) = ε) → c = Φ) := by
  classical
  have hh := H.pos
  have h8 := H.h8
  have h4 := H.h4
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  choose M hM using fun (j : ℕ) (c : Irr G) ↦ exists_int_coeff H (j : ℤ) c
  have hhalf : ¬ (h : ℤ) ∣ ((h / 2 : ℕ) : ℤ) := by
    intro hd
    have h1 : (h : ℤ) ≤ (h / 2 : ℕ) := Int.le_of_dvd (by omega) hd
    omega
  have hpair : ∀ j l : ℕ, ¬ (h : ℤ) ∣ j → ¬ (h : ℤ) ∣ l →
      ((∑ c, M j c * M l c : ℤ) : ℂ) = 2 + (if (h : ℤ) ∣ (j : ℤ) + l then 1 else 0) +
        (if (h : ℤ) ∣ (j : ℤ) - l then 1 else 0) := by
    intro j l hj hl
    have h1 := sum_coeff_mul H (j : ℤ) l
    simp only [hM] at h1
    push_cast
    rw [h1, sum_theta_mul hh _ _ hj hl]
    split_ifs <;> field_simp <;> ring
  have ho : ∀ j : ℕ, ¬ (h : ℤ) ∣ j → M j (Irr.triv G) = 1 := by
    intro j hj
    have := coeff_triv H hj
    rw [hM] at this
    exact_mod_cast this
  have h0 : ∀ j : ℕ, ∑ c, M j c * (deg (rep c) : ℤ) = 0 := by
    intro j
    have h1 := Psi_expand r h j (1 : G)
    have h2 := Psi_zpow H j 0
    rw [zpow_zero, theta_zero] at h2
    rw [h2] at h1
    simp only [hM, Irr.charFun_one] at h1
    exact_mod_cast h1.symm
  have hdo : deg (rep (Irr.triv G)) = 1 := by
    have := Irr.charFun_one G (Irr.triv G)
    rw [Irr.charFun_triv] at this
    exact_mod_cast this.symm
  have hcard : 3 ≤ (Icc 1 (h / 2 - 1)).card := by rw [Nat.card_Icc]; omega
  have hrange : ∀ j ∈ Icc 1 (h / 2 - 1), 1 ≤ j ∧ j ≤ h / 2 - 1 := fun j hj ↦ mem_Icc.mp hj
  have hsq : ∀ j ∈ Icc 1 (h / 2 - 1), ∑ c, M j c ^ 2 = 3 := by
    intro j hj
    have hr := hrange j hj
    have h1 := hpair j j (not_dvd_of_mem hj) (not_dvd_of_mem hj)
    have h2 : ¬ (h : ℤ) ∣ (j : ℤ) + j := by
      intro hd
      have := Int.le_of_dvd (by omega) hd
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, sub_self,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero _) h] at h1
    have h3 : ((∑ c, M j c * M j c : ℤ) : ℂ) = (3 : ℤ) := by rw [h1]; norm_num
    have h4 := Int.cast_injective h3
    simpa [sq] using h4
  have hne : ∀ j ∈ Icc 1 (h / 2 - 1), ∀ l ∈ Icc 1 (h / 2 - 1), j ≠ l →
      ∑ c, M j c * M l c = 2 := by
    intro j hj l hl hjl
    have hr := hrange j hj
    have hr' := hrange l hl
    have h1 := hpair j l (not_dvd_of_mem hj) (not_dvd_of_mem hl)
    have h2 : ¬ (h : ℤ) ∣ (j : ℤ) + l := by
      intro hd
      have := Int.le_of_dvd (by omega) hd
      omega
    have h3 : ¬ (h : ℤ) ∣ (j : ℤ) - l := by
      intro hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3] at h1
    have h4 : ((∑ c, M j c * M l c : ℤ) : ℂ) = (2 : ℤ) := by rw [h1]; norm_num
    exact Int.cast_injective h4
  obtain ⟨ε, Φ, X, hε, hΦ, hX, hinj⟩ := family_shape (Irr.triv G) (Icc 1 (h / 2 - 1)) M
    (fun c ↦ deg (rep c))
    (fun c ↦ deg_pos (rep c)) hdo (fun j hj ↦ ho j (not_dvd_of_mem hj))
    hsq hne (fun j _ ↦ h0 j) hcard
  -- the extra row
  have hN4 : ∑ c, M (h / 2) c ^ 2 = 4 := by
    have h1 := hpair (h / 2) (h / 2) hhalf hhalf
    have h2 : (h : ℤ) ∣ ((h / 2 : ℕ) : ℤ) + (h / 2 : ℕ) := ⟨1, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, sub_self,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero _) h] at h1
    have h3 : ((∑ c, M (h / 2) c * M (h / 2) c : ℤ) : ℂ) = (4 : ℤ) := by rw [h1]; norm_num
    have h4 := Int.cast_injective h3
    simpa [sq] using h4
  have hN2 : ∀ j ∈ Icc 1 (h / 2 - 1), ∑ c, M (h / 2) c * M j c = 2 := by
    intro j hj
    have hr := hrange j hj
    have h1 := hpair (h / 2) j hhalf (not_dvd_of_mem hj)
    have h2 : ¬ (h : ℤ) ∣ ((h / 2 : ℕ) : ℤ) + j := by
      intro hd
      have h5 := Int.le_of_dvd (by omega) hd
      omega
    have h3 : ¬ (h : ℤ) ∣ ((h / 2 : ℕ) : ℤ) - j := by
      intro hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h3] at h1
    have h4 : ((∑ c, M (h / 2) c * M j c : ℤ) : ℂ) = (2 : ℤ) := by rw [h1]; norm_num
    exact Int.cast_injective h4
  have hNΦ := extra_row (Irr.triv G) (Icc 1 (h / 2 - 1)) M (fun c ↦ deg (rep c))
    (fun c ↦ deg_pos (rep c)) hdo hcard ε Φ X hε hΦ
    (fun j hj ↦ ho j (not_dvd_of_mem hj)) hX hinj (M (h / 2)) (ho _ hhalf) hN4 hN2 (h0 _)
  refine ⟨ε, Φ, X, hε, hΦ, fun j hj g ↦ ?_, fun j hj ↦ ?_, fun c hc hcε ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hX j hj
    rw [Psi_expand]
    simp only [hM]
    have e1 := add_sum_erase univ (fun c ↦ (M j c : ℂ) * Irr.charFun G c g) (mem_univ (Irr.triv G))
    have hp' : Φ ∈ univ.erase (Irr.triv G) := mem_erase.mpr ⟨hΦ, mem_univ _⟩
    have e2 := add_sum_erase (univ.erase (Irr.triv G))
      (fun c ↦ (M j c : ℂ) * Irr.charFun G c g) hp'
    have hq' : X j ∈ (univ.erase (Irr.triv G)).erase Φ :=
      mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ _⟩⟩
    have e3 := add_sum_erase ((univ.erase (Irr.triv G)).erase Φ)
      (fun c ↦ (M j c : ℂ) * Irr.charFun G c g) hq'
    have e4 : ∑ c ∈ ((univ.erase (Irr.triv G)).erase Φ).erase (X j),
        (M j c : ℂ) * Irr.charFun G c g = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      simp only [mem_erase, mem_univ, and_true] at hi
      rw [h5 i hi.2.2 hi.2.1 hi.1, Int.cast_zero, zero_mul]
    rw [← e1, ← e2, ← e3, e4, h3, h4, ho j (not_dvd_of_mem hj), Irr.charFun_triv]
    push_cast
    ring
  · rw [hM]
    have hr := mem_Icc.mp hj
    by_cases hj' : j = h / 2
    · rw [hj', hNΦ]
    · rw [(hX j (mem_Icc.mpr ⟨hr.1, by omega⟩)).2.2.1]
  · by_contra hcΦ
    -- choose an index for which `c` is not `X j`
    have h1m : 1 ∈ Icc 1 (h / 2 - 1) := mem_Icc.mpr ⟨le_refl _, by omega⟩
    have h2m : 2 ∈ Icc 1 (h / 2 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have key : ∀ j ∈ Icc 1 (h / 2 - 1), c = X j := by
      intro j hj
      by_contra hcj
      have h1 := (hX j hj).2.2.2.2 c hc hcΦ hcj
      have h2 := hcε j hj
      rw [hM, h1] at h2
      exact hε0 (by exact_mod_cast h2.symm)
    exact hinj 1 h1m 2 h2m (by norm_num) ((key 1 h1m).symm.trans (key 2 h2m))

end DihedralOrder

end NilpotentMaximal.Internal
