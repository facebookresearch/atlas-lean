/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.FormalGroup.LazardRing
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! # Graded polynomiality of the Lazard ring

This module proves `LazardRing.gradedPolynomiality`.
-/

@[expose] public section

namespace LazardRing

/-- The image of the integral weight-`k` coefficient polynomials in the relation ring.
This definition alone makes no assertion that the images form a direct-sum grading. -/
noncomputable def weightPiece (k : ℕ) : Set Ring :=
  (Ideal.Quotient.mk relationIdeal) ''
    {p : CoeffRing | MvPolynomial.IsWeightedHomogeneous weight p k}

section Helpers

section Weights

open MvPolynomial

private def CoeffWeight {σ : Type*} (shift : ℕ) (f : MvPowerSeries σ CoeffRing) : Prop :=
  ∀ d, MvPowerSeries.coeff d f ≠ 0 →
    shift ≤ d.degree ∧ IsWeightedHomogeneous weight (MvPowerSeries.coeff d f) (d.degree - shift)

private theorem CoeffWeight.homogeneous {σ : Type*} {s : ℕ} {f : MvPowerSeries σ CoeffRing}
    (h : CoeffWeight s f) (d : σ →₀ ℕ) :
    IsWeightedHomogeneous weight (MvPowerSeries.coeff d f) (d.degree - s) := by
  by_cases hd : MvPowerSeries.coeff d f = 0
  · rw [hd]
    exact isWeightedHomogeneous_zero _ _ _
  · exact (h d hd).2

private theorem CoeffWeight.one {σ : Type*} : CoeffWeight 0 (1 : MvPowerSeries σ CoeffRing) := by
  classical
  intro d hd
  rw [MvPowerSeries.coeff_one] at hd ⊢
  split_ifs at hd ⊢ with h
  · subst d
    simpa using (isWeightedHomogeneous_one (R := ℤ) weight)
  · exact (hd rfl).elim

private theorem CoeffWeight.X {σ : Type*} (i : σ) :
    CoeffWeight 1 (MvPowerSeries.X i : MvPowerSeries σ CoeffRing) := by
  classical
  intro d hd
  rw [MvPowerSeries.coeff_X] at hd ⊢
  split_ifs at hd ⊢ with h
  · subst d
    simpa using (isWeightedHomogeneous_one (R := ℤ) weight)
  · exact (hd rfl).elim

private theorem CoeffWeight.mul {σ : Type*} {s t : ℕ} {f g : MvPowerSeries σ CoeffRing}
    (hf : CoeffWeight s f) (hg : CoeffWeight t g) : CoeffWeight (s + t) (f * g) := by
  classical
  intro d hd
  rw [MvPowerSeries.coeff_mul] at hd ⊢
  have hdegree (p : (σ →₀ ℕ) × (σ →₀ ℕ)) (hp : p ∈ Finset.antidiagonal d) :
      p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  refine ⟨?_, IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_⟩
  · by_contra! h
    apply hd
    apply Finset.sum_eq_zero
    intro p hp
    by_contra hne
    have h₁ := (hf _ (left_ne_zero_of_mul hne)).1
    have h₂ := (hg _ (right_ne_zero_of_mul hne)).1
    have := hdegree p hp
    omega
  · by_cases h : MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g = 0
    · rw [h]
      exact isWeightedHomogeneous_zero _ _ _
    · obtain ⟨h₁, h₁'⟩ := hf _ (left_ne_zero_of_mul h)
      obtain ⟨h₂, h₂'⟩ := hg _ (right_ne_zero_of_mul h)
      have := hdegree p hp
      convert h₁'.mul h₂' using 1
      omega

private theorem CoeffWeight.pow {σ : Type*} {f : MvPowerSeries σ CoeffRing}
    (hf : CoeffWeight 1 f) (n : ℕ) : CoeffWeight n (f ^ n) := by
  induction n with
  | zero => simpa using (CoeffWeight.one (σ := σ))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem CoeffWeight.prod {σ τ : Type*} (a : σ → MvPowerSeries τ CoeffRing)
    (ha : ∀ i, CoeffWeight 1 (a i)) (d : σ →₀ ℕ) :
    CoeffWeight d.degree (d.prod fun i n => a i ^ n) := by
  classical
  have h (s : Finset σ) : CoeffWeight (∑ i ∈ s, d i) (∏ i ∈ s, a i ^ d i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using (CoeffWeight.one (σ := τ))
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using ((ha i).pow (d i)).mul ih
  exact h d.support

private theorem CoeffWeight.subst {σ τ : Type*} [Finite σ]
    {a : σ → MvPowerSeries τ CoeffRing} (ha : ∀ i, CoeffWeight 1 (a i))
    {f : MvPowerSeries σ CoeffRing} (hf : CoeffWeight 1 f) :
    CoeffWeight 1 (f.subst a) := by
  classical
  have hs : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    by_contra h
    have hi := (ha i 0 h).1
    simp at hi
  intro d hd
  rw [MvPowerSeries.coeff_subst hs] at hd ⊢
  have hfinite := MvPowerSeries.coeff_subst_finite hs f d
  rw [finsum_eq_sum _ hfinite] at hd ⊢
  refine ⟨?_, IsWeightedHomogeneous.sum _ _ _ fun e _ => ?_⟩
  · by_contra! h
    apply hd
    apply Finset.sum_eq_zero
    intro e _
    rw [smul_eq_mul]
    by_contra hne
    have h₁ := (hf e (left_ne_zero_of_mul hne)).1
    have h₂ := (CoeffWeight.prod a ha e d (right_ne_zero_of_mul hne)).1
    omega
  · rw [smul_eq_mul]
    by_cases h : MvPowerSeries.coeff e f *
        MvPowerSeries.coeff d (e.prod fun i n => a i ^ n) = 0
    · rw [h]
      exact isWeightedHomogeneous_zero _ _ _
    · obtain ⟨h₁, h₁'⟩ := hf e (left_ne_zero_of_mul h)
      obtain ⟨h₂, h₂'⟩ := CoeffWeight.prod a ha e d (right_ne_zero_of_mul h)
      convert h₁'.mul h₂' using 1
      omega

private theorem coeffWeight_generic : CoeffWeight 1 generic := by
  intro d hd
  have hdeg : d.degree = d 0 + d 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  change series (R := CoeffRing) MvPolynomial.X d ≠ 0 at hd
  change 1 ≤ d.degree ∧ IsWeightedHomogeneous weight (series MvPolynomial.X d) (d.degree - 1)
  rw [hdeg]
  unfold series at hd ⊢
  generalize d 0 = i at hd ⊢
  generalize d 1 = j at hd ⊢
  cases i with
  | zero =>
    change (if j = 1 then (1 : CoeffRing) else 0) ≠ 0 at hd
    change 1 ≤ 0 + j ∧
      IsWeightedHomogeneous weight (if j = 1 then 1 else 0 : CoeffRing) (0 + j - 1)
    split_ifs at hd ⊢ with h
    · subst j
      exact ⟨by decide, isWeightedHomogeneous_one ℤ weight⟩
    · exact (hd rfl).elim
  | succ i =>
    cases j with
    | zero =>
      change (if i = 0 then (1 : CoeffRing) else 0) ≠ 0 at hd
      change 1 ≤ i + 1 + 0 ∧
        IsWeightedHomogeneous weight (if i = 0 then 1 else 0 : CoeffRing) (i + 1 + 0 - 1)
      split_ifs at hd ⊢ with h
      · subst i
        exact ⟨by decide, isWeightedHomogeneous_one ℤ weight⟩
      · exact (hd rfl).elim
    | succ j =>
      refine ⟨by omega, ?_⟩
      change IsWeightedHomogeneous weight (X (i, j) : CoeffRing) (i + 1 + (j + 1) - 1)
      convert isWeightedHomogeneous_X (R := ℤ) weight (i, j) using 1
      change i + 1 + (j + 1) - 1 = i + j + 1
      omega

private theorem relation_homogeneous (e : (Fin 2 →₀ ℕ) ⊕ (Fin 3 →₀ ℕ)) :
    ∃ k, IsWeightedHomogeneous weight (relation e) k := by
  cases e with
  | inl d =>
    have hs : CoeffWeight 1 (swapSeries generic) := coeffWeight_generic.subst (by
      intro i
      fin_cases i <;> exact CoeffWeight.X _)
    exact ⟨d.degree - 1, (coeffWeight_generic.homogeneous d).sub (hs.homogeneous d)⟩
  | inr d =>
    have hi : CoeffWeight 1 (generic.subst ![MvPowerSeries.X (0 : Fin 3), MvPowerSeries.X 1]) :=
      coeffWeight_generic.subst (by intro i; fin_cases i <;> exact CoeffWeight.X _)
    have hl : CoeffWeight 1 (assocLeft generic) :=
      coeffWeight_generic.subst (by
        intro i
        fin_cases i
        · exact hi
        · exact CoeffWeight.X _)
    have hj : CoeffWeight 1 (generic.subst ![MvPowerSeries.X (1 : Fin 3), MvPowerSeries.X 2]) :=
      coeffWeight_generic.subst (by intro i; fin_cases i <;> exact CoeffWeight.X _)
    have hr : CoeffWeight 1 (assocRight generic) :=
      coeffWeight_generic.subst (by
        intro i
        fin_cases i
        · exact CoeffWeight.X _
        · exact hj)
    exact ⟨d.degree - 1, (hl.homogeneous d).sub (hr.homogeneous d)⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem relationIdeal_homogeneous :
    relationIdeal.IsHomogeneous (weightedHomogeneousSubmodule ℤ weight) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨r, rfl⟩
  obtain ⟨k, hk⟩ := relation_homogeneous r
  exact ⟨k, hk⟩

private theorem aeval_monomial_weight (x : ℕ → CoeffRing)
    (hx : ∀ i, IsWeightedHomogeneous weight (x i) (i + 1))
    (d : ℕ →₀ ℕ) (r : ℤ) :
    IsWeightedHomogeneous weight (aeval x (monomial d r))
      (Finsupp.weight (fun i : ℕ => i + 1) d) := by
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  have h := IsWeightedHomogeneous.prod d.support (fun i => x i ^ d i)
    (fun i => d i • (i + 1)) (fun i _ => (hx i).pow (d i))
  simpa only [zero_add, Finsupp.prod, Finsupp.sum] using (isWeightedHomogeneous_C weight r).mul h

private theorem weightedComponent_aeval (x : ℕ → CoeffRing)
    (hx : ∀ i, IsWeightedHomogeneous weight (x i) (i + 1))
    (p : MvPolynomial ℕ ℤ) (k : ℕ) :
    weightedHomogeneousComponent weight k (aeval x p) =
      aeval x (weightedHomogeneousComponent (fun i : ℕ => i + 1) k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have h₁ := isWeightedHomogeneous_monomial (fun i : ℕ => i + 1) d r rfl
    have h₂ := aeval_monomial_weight x hx d r
    by_cases h : k = Finsupp.weight (fun i : ℕ => i + 1) d
    · subst k
      rw [h₁.weightedHomogeneousComponent_same, h₂.weightedHomogeneousComponent_same]
    · rw [h₁.weightedHomogeneousComponent_ne k h, h₂.weightedHomogeneousComponent_ne k h,
        map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem graded_of_bijective_aeval (x : ℕ → CoeffRing)
    (hx : ∀ i, IsWeightedHomogeneous weight (x i) (i + 1))
    (hb : Function.Bijective ((Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval x))) :
    ∃ e : MvPolynomial ℕ ℤ ≃ₐ[ℤ] Ring,
      ∀ (k : ℕ) (p : MvPolynomial ℕ ℤ),
        IsWeightedHomogeneous (fun n : ℕ => n + 1) p k ↔ e p ∈ weightPiece k := by
  classical
  let f := (Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval x)
  refine ⟨AlgEquiv.ofBijective f hb, fun k p => ?_⟩
  change IsWeightedHomogeneous (fun n : ℕ => n + 1) p k ↔ f p ∈ weightPiece k
  constructor
  · intro hp
    refine ⟨aeval x p, ?_, rfl⟩
    have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := weight) k (aeval x p)
    rw [weightedComponent_aeval x hx, hp.weightedHomogeneousComponent_same] at h
    exact h
  · rintro ⟨q, hq, heq⟩
    change IsWeightedHomogeneous weight q k at hq
    have hmem : aeval x p - q ∈ relationIdeal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact heq.symm
    have hcomp := weightedHomogeneousComponent_mem_of_mem ℤ weight
      relationIdeal_homogeneous hmem k
    rw [map_sub, hq.weightedHomogeneousComponent_same, weightedComponent_aeval x hx] at hcomp
    have hq' := Ideal.Quotient.eq_zero_iff_mem.mpr hcomp
    rw [map_sub, sub_eq_zero, heq] at hq'
    have hp : weightedHomogeneousComponent (fun n : ℕ => n + 1) k p = p := hb.1 hq'
    rw [← hp]
    exact weightedHomogeneousComponent_isWeightedHomogeneous k p

end Weights

private def BinomialCocycle {K : Type*} [Semiring K] (n : ℕ) (c : ℕ → ℕ → K) : Prop :=
  (∀ i j, 0 < i → 0 < j → i + j = n → c i j = c j i) ∧
  (∀ i j k, 0 < i → 0 < j → 0 < k → i + j + k = n →
    ((i + j).choose i : K) * c (i + j) k = ((j + k).choose j : K) * c i (j + k))

private theorem BinomialCocycle.linear_term {K : Type*} [Semiring K] {n : ℕ} {c : ℕ → ℕ → K}
    (hc : BinomialCocycle n c) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i + j = n) :
    (j : K) * c i j = ((n - 1).choose i : K) * c (n - 1) 1 := by
  obtain _ | j := j
  · omega
  by_cases hj' : j = 0
  · subst j
    have he : n - 1 = i := by omega
    simp [he]
  · have h := hc.2 i j 1 hi (Nat.pos_of_ne_zero hj') Nat.one_pos (by omega)
    have he : i + j = n - 1 := by omega
    rw [Nat.choose_symm_add (a := j) (b := 1), Nat.choose_one_right, he] at h
    exact h.symm

private theorem binomialCocycle_detected (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 2 ≤ n) :
    ∃ i j, 0 < i ∧ 0 < j ∧ i + j = n ∧
      ∀ c : ℕ → ℕ → ZMod p, BinomialCocycle n c → c i j = 0 →
        ∀ a b, 0 < a → 0 < b → a + b = n → c a b = 0 := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiv (c : ℕ → ℕ → ZMod p) (hc : BinomialCocycle n c) (hz : c (n - 1) 1 = 0)
        {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = n) (hne : c a b ≠ 0) :
        p ∣ a ∧ p ∣ b := by
      have key {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i + j = n)
          (hij' : c i j ≠ 0) : p ∣ j := by
        have h := hc.linear_term hi hj hij
        rw [hz, mul_zero] at h
        exact (ZMod.natCast_eq_zero_iff j p).mp ((mul_eq_zero.mp h).resolve_right hij')
      refine ⟨key hb ha (by omega) ?_, key ha hb hab hne⟩
      rwa [← hc.1 a b ha hb hab]
    -- In this case the equations force the cocycle to descend along the Frobenius.
    by_cases hd : p ∣ n ∧ p < n
    · obtain ⟨⟨m, rfl⟩, hlt⟩ := hd
      have hp0 := hp.pos
      have hm : 2 ≤ m := by
        by_contra! hm
        interval_cases m <;> simp_all
      have hmn : m < p * m := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega : 0 < m)
      obtain ⟨i, j, hi, hj, hij, hdetect⟩ := ih m hmn hm
      refine ⟨p * i, p * j, Nat.mul_pos hp0 hi, Nat.mul_pos hp0 hj, by rw [← Nat.mul_add, hij], ?_⟩
      intro c hc hzero a b ha hb hab
      have hz : c (p * m - 1) 1 = 0 := by
        have hm' : p * m = p * (m - 1) + p := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        have hrem : p * m - 1 = p - 1 + p * (m - 1) := by omega
        have hchoose :
            (((p * m - 1).choose (p * (m - 1)) : ℕ) : ZMod p) = 1 := by
          have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
            (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * m - 1)
              (k := p * (m - 1)))
          rw [h]
          rw [hrem]
          rw [Nat.add_mul_div_left _ _ hp0,
            Nat.div_eq_of_lt (by omega : p - 1 < p)]
          simp [hp0]
        have h := hc.linear_term (Nat.mul_pos hp0 (by omega : 0 < m - 1)) hp0 hm'.symm
        have hpc : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
        rwa [hpc, zero_mul, hchoose, one_mul, eq_comm] at h
      by_contra hne
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdiv c hc hz ha hb hab hne
      have hred : BinomialCocycle m (fun a b => c (p * a) (p * b)) := by
        constructor
        · intro a b ha hb hab
          exact hc.1 _ _ (Nat.mul_pos hp0 ha) (Nat.mul_pos hp0 hb) (by rw [← Nat.mul_add, hab])
        · intro a b d ha hb hd hab
          have h := hc.2 _ _ _ (Nat.mul_pos hp0 ha) (Nat.mul_pos hp0 hb) (Nat.mul_pos hp0 hd)
            (by rw [← Nat.mul_add, ← Nat.mul_add, hab])
          have choose_mul (a b : ℕ) : ((p * a).choose (p * b) : ZMod p) = (a.choose b : ZMod p) :=
            (ZMod.natCast_eq_natCast_iff _ _ p).mpr
              (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := a) (b := b))
          rw [← Nat.mul_add, ← Nat.mul_add, choose_mul, choose_mul] at h
          exact h
      apply hne
      apply hdetect _ hred hzero a' b'
        (Nat.pos_of_mul_pos_left ha) (Nat.pos_of_mul_pos_left hb)
      exact Nat.eq_of_mul_eq_mul_left hp0 (by rwa [Nat.mul_add])
    · refine ⟨n - 1, 1, by omega, Nat.one_pos, by omega, fun c hc hz a b ha hb hab => ?_⟩
      by_contra hne
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdiv c hc hz ha hb hab hne
      exact hd ⟨⟨a' + b', by rwa [Nat.mul_add, eq_comm]⟩, by
        have hle : p ≤ p * a' := by
          have ha' : 1 ≤ a' := Nat.pos_of_mul_pos_left ha
          simpa only [mul_one] using Nat.mul_le_mul_left p ha'
        omega⟩

private theorem exists_primitive_binomialCocycle (n : ℕ) (hn : 2 ≤ n) :
    ∃ (q t : ℕ → ℤ) (g : ℤ), g ≠ 0 ∧
      (∀ i, 0 < i → i < n → (n.choose i : ℤ) = g * q i) ∧
      (∑ i ∈ Finset.Icc 1 (n - 1), q i * t i) = 1 := by
  let s := Finset.Icc 1 (n - 1)
  have hs : 1 ∈ s := by simp [s]; omega
  let f := fun i : ℕ => (n.choose i : ℤ)
  have hg : s.gcd f ≠ 0 := by
    apply Finset.gcd_ne_zero_iff.mpr
    exact ⟨1, hs, by simp [f, Nat.ne_of_gt (by omega : 0 < n)]⟩
  obtain ⟨q, hq, hqgcd⟩ := Finset.extract_gcd f (⟨1, hs⟩ : s.Nonempty)
  obtain ⟨t, ht⟩ := Finset.gcd_eq_sum_mul s q
  exact ⟨q, t, s.gcd f, hg, fun i hi hin => hq i (by simp [s]; omega), ht.symm.trans hqgcd⟩

private theorem primitive_binomialCocycle {n : ℕ} {q : ℕ → ℤ} {g : ℤ} (hg : g ≠ 0)
    (hq : ∀ i, 0 < i → i < n → (n.choose i : ℤ) = g * q i) :
    BinomialCocycle n (fun i _ => q i) := by
  constructor
  · intro i j hi hj h
    apply mul_left_cancel₀ hg
    rw [← hq i hi (by omega), ← hq j hj (by omega)]
    exact_mod_cast Nat.choose_symm_of_eq_add h.symm
  · intro i j k hi hj hk h
    apply mul_left_cancel₀ hg
    rw [mul_left_comm g, ← hq (i + j) (by omega) (by omega), mul_left_comm g,
      ← hq i hi (by omega)]
    exact_mod_cast (show (i + j).choose i * n.choose (i + j) =
        (j + k).choose j * n.choose i from by
      rw [mul_comm ((i + j).choose i), Nat.choose_mul (by omega), mul_comm ((j + k).choose j),
        show n - i = j + k by omega, Nat.add_sub_cancel_left])

private theorem primitive_binomialCocycle_cast {K : Type*} [_root_.Ring K] {n : ℕ} {q : ℕ → ℤ}
    (hq : BinomialCocycle n (fun i _ => q i)) :
    BinomialCocycle n (fun i _ => (q i : K)) := by
  exact ⟨fun i j hi hj h => congrArg (Int.castRingHom K) (hq.1 i j hi hj h),
    fun i j k hi hj hk h => by
      simpa only [map_mul, map_natCast, Int.coe_castRingHom] using
        congrArg (Int.castRingHom K) (hq.2 i j k hi hj hk h)⟩

private theorem binomialCocycle_proportional (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    {q : ℕ → ℤ} (hq : BinomialCocycle n (fun i _ => q i))
    (t : ℕ → ℤ) (ht : (∑ i ∈ Finset.Icc 1 (n - 1), q i * t i) = 1)
    {c : ℕ → ℕ → ZMod p} (hc : BinomialCocycle n c) :
    ∃ z : ZMod p, ∀ i j, 0 < i → 0 < j → i + j = n → c i j = (q i : ZMod p) * z := by
  obtain ⟨i, j, hi, hj, hij, hdetect⟩ := binomialCocycle_detected p n hn
  have hqi : (q i : ZMod p) ≠ 0 := by
    intro hz
    have h := hdetect _ (primitive_binomialCocycle_cast hq) hz
    have ht' := congrArg (Int.castRingHom (ZMod p)) ht
    simp only [map_sum, map_mul, map_one] at ht'
    change (∑ a ∈ Finset.Icc 1 (n - 1), (q a : ZMod p) * (t a : ZMod p)) = 1 at ht'
    have hsum : (∑ a ∈ Finset.Icc 1 (n - 1), (q a : ZMod p) * (t a : ZMod p)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp only [Finset.mem_Icc] at ha
      have hz' : (q a : ZMod p) = 0 := h a (n - a) (by omega) (by omega) (by omega)
      rw [hz', zero_mul]
    exact zero_ne_one (hsum.symm.trans ht')
  let z := c i j / (q i : ZMod p)
  refine ⟨z, fun a b ha hb hab => ?_⟩
  let d := fun a b => c a b - (q a : ZMod p) * z
  have hq' : BinomialCocycle n (fun a _ => (q a : ZMod p)) := primitive_binomialCocycle_cast hq
  have hd : BinomialCocycle n d := by
    constructor
    · intro a b ha hb hab
      simp only [d, hc.1 a b ha hb hab]
      have hqeq : (q a : ZMod p) = (q b : ZMod p) := hq'.1 a b ha hb hab
      rw [hqeq]
    · intro a b e ha hb he habe
      have heq : ((a + b).choose a : ZMod p) * (q (a + b) : ZMod p) =
          ((b + e).choose b : ZMod p) * (q a : ZMod p) := hq'.2 a b e ha hb he habe
      simp only [d, mul_sub, ← mul_assoc, hc.2 a b e ha hb he habe, heq]
  have hz : d i j = 0 := by
    dsimp [d, z]
    rw [mul_comm, div_mul_cancel₀ _ hqi, sub_self]
  exact sub_eq_zero.mp (hdetect d hd hz a b ha hb hab)

private theorem exists_nonzero_zmod_hom (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    [Nontrivial A] : ∃ p : ℕ, p.Prime ∧ ∃ f : A →ₗ[ℤ] ZMod p, f ≠ 0 := by
  classical
  let : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  let D := DFinsupp (fun i => ZMod (p i ^ e i))
  by_cases hn : 0 < n
  · let i : Fin n := ⟨0, hn⟩
    let f' := (Int.castAddHom (ZMod 2)).comp
      ((Finsupp.applyAddHom i).comp (AddMonoidHom.fst (Fin n →₀ ℤ) D))
    refine ⟨2, Nat.prime_two, (f'.comp f.toAddMonoidHom).toIntLinearMap, ?_⟩
    intro h
    have heq := DFunLike.congr_fun h (f.symm (Finsupp.single i 1, 0))
    simp [f'] at heq
    change (((Finsupp.single i (1 : ℤ)) i : ℤ) : ZMod 2) = 0 at heq
    rw [Finsupp.single_eq_same, Int.cast_one] at heq
    exact one_ne_zero heq
  · have hn' : IsEmpty (Fin n) := ⟨fun i => hn (Nat.zero_lt_of_lt i.isLt)⟩
    have he : ∃ i, 0 < e i := by
      by_contra! h
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      apply hab
      apply f.injective
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · ext i
        have hi : e i = 0 := Nat.eq_zero_of_le_zero (h i)
        have hsub : Subsingleton (ZMod (p i ^ e i)) := by rw [hi, pow_zero]; infer_instance
        exact Subsingleton.elim _ _
    obtain ⟨i, hi⟩ := he
    let : Fact (p i).Prime := ⟨hp i⟩
    let f' := (ZMod.castHom (dvd_pow_self (p i) (Nat.ne_of_gt hi)) (ZMod (p i))).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom (β := fun i => ZMod (p i ^ e i)) i).comp
        (AddMonoidHom.snd (Fin n →₀ ℤ) D))
    refine ⟨p i, hp i, (f'.comp f.toAddMonoidHom).toIntLinearMap, ?_⟩
    intro h
    have heq := DFunLike.congr_fun h (f.symm (0, DFinsupp.single i 1))
    have hi' : (DFinsupp.evalAddMonoidHom i) (DFinsupp.single i 1 : D) = 1 := by
      change (DFinsupp.single i 1 : D) i = 1
      simp
    let castHom := ZMod.castHom (dvd_pow_self (p i) (Nat.ne_of_gt hi)) (ZMod (p i))
    have hcast : castHom 1 = 0 := by simpa [f', hi', castHom] using heq
    exact one_ne_zero ((map_one castHom).symm.trans hcast)

private theorem binomialCocycle_span {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 2 ≤ n)
    {q t : ℕ → ℤ} (hq : BinomialCocycle n (fun i _ => q i))
    (ht : (∑ i ∈ Finset.Icc 1 (n - 1), q i * t i) = 1)
    (c : ℕ → ℕ → A)
    (hsym : ∀ i j, 0 < i → 0 < j → i + j = n → c i j = c j i)
    (hassoc : ∀ i j k, 0 < i → 0 < j → 0 < k → i + j + k = n →
      (i + j).choose i • c (i + j) k = (j + k).choose j • c i (j + k)) :
    ∀ i j, 0 < i → 0 < j → i + j = n →
      ∃ a : ℤ, c i j = a • ∑ k ∈ Finset.Icc 1 (n - 1), t k • c k (n - k) := by
  classical
  let s := Finset.Icc 1 (n - 1)
  let F := (↥s →₀ ℤ)
  let v (i : ℕ) : F := if h : i ∈ s then Finsupp.single ⟨i, h⟩ 1 else 0
  let l : F →ₗ[ℤ] A := Finsupp.linearCombination ℤ (fun k : ↥s => c k (n - k))
  have lv (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i + j = n) : l (v i) = c i j := by
    have hm : i ∈ s := by simp [s]; omega
    simp only [v, dite_eq_left hm]
    change (Finsupp.linearCombination ℤ (fun k : ↥s => c k (n - k)))
      (Finsupp.single ⟨i, hm⟩ 1) = c i j
    rw [Finsupp.linearCombination_single, one_smul]
    change c i (n - i) = c i j
    congr 1
    omega
  let w : F := ∑ i ∈ s, t i • v i
  let P := LinearMap.ker l ⊔ Submodule.span ℤ {w}
  have hw : w ∈ P := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  -- A nonzero quotient of the finite presentation has a nonzero map to a prime field.
  have hP : P = ⊤ := by
    by_contra h
    let : Nontrivial (F ⧸ P) := Submodule.Quotient.nontrivial_iff.mpr h
    let : Module.Finite ℤ F := inferInstanceAs (Module.Finite ℤ (↥s →₀ ℤ))
    obtain ⟨p, hp, f, hf⟩ := exists_nonzero_zmod_hom (F ⧸ P)
    let : Fact p.Prime := ⟨hp⟩
    let ψ := f.comp P.mkQ
    have hz (u : F) (hu : u ∈ P) : ψ u = 0 := by
      change f (P.mkQ u) = 0
      have hzero : P.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hu
      rw [hzero, map_zero]
    have hk (u : F) (hu : l u = 0) : ψ u = 0 :=
      hz u (Submodule.mem_sup_left (LinearMap.mem_ker.mpr hu))
    have hc : BinomialCocycle n (fun i _ => ψ (v i)) := by
      constructor
      · intro i j hi hj hij
        have he := hk (v i - v j) (by
          rw [map_sub, lv i j hi hj hij, lv j i hj hi (by omega), hsym i j hi hj hij, sub_self])
        rwa [map_sub, sub_eq_zero] at he
      · intro i j k hi hj hk' hijk
        have he := hk ((i + j).choose i • v (i + j) - (j + k).choose j • v i) (by
          rw [map_sub, map_nsmul, map_nsmul, lv (i + j) k (by omega) hk' hijk,
            lv i (j + k) hi (by omega) (by omega), hassoc i j k hi hj hk' hijk, sub_self])
        rwa [map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, sub_eq_zero] at he
    obtain ⟨z, hprop⟩ := binomialCocycle_proportional p hn hq t ht hc
    have hprop' (k : ℕ) (hk : k ∈ s) : ψ (v k) = (q k : ZMod p) * z := by
      have hm : 1 ≤ k ∧ k ≤ n - 1 := Finset.mem_Icc.mp hk
      exact hprop k (n - k) (by omega) (by omega) (by omega)
    have hsum : (∑ i ∈ s, (q i : ZMod p) * (t i : ZMod p)) = 1 := by
      simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
        congrArg (Int.castRingHom (ZMod p)) ht
    have hw' : ψ w = z := by
      rw [show w = ∑ i ∈ s, t i • v i from rfl, map_sum]
      calc
        _ = (∑ i ∈ s, (q i : ZMod p) * (t i : ZMod p)) * z := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul, hprop' i hi, zsmul_eq_mul]
          ring
        _ = z := by rw [hsum, one_mul]
    have hz' : z = 0 := hw'.symm.trans (hz w hw)
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨u, rfl⟩ := P.mkQ_surjective x
    change ψ u = 0
    induction u using Finsupp.induction with
    | zero => exact map_zero ψ
    | single_add i a u _ _ ih =>
      have he : Finsupp.single i a = a • v i := by
        simp only [v, dite_eq_left i.property]
        change Finsupp.single i a = a • Finsupp.single i 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [map_add, he, map_smul, hprop' i i.property, hz', mul_zero, smul_zero, ih, add_zero]
  intro i j hi hj hij
  obtain ⟨u, hu, v', hv', huv⟩ := Submodule.mem_sup.mp (show v i ∈ P by rw [hP]; trivial)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  refine ⟨a, ?_⟩
  rw [← lv i j hi hj hij, ← huv, map_add, LinearMap.mem_ker.mp hu, zero_add, map_smul]
  congr 1
  rw [show w = ∑ i ∈ s, t i • v i from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hm : 1 ≤ k ∧ k ≤ n - 1 := Finset.mem_Icc.mp hk
  rw [map_smul, lv k (n - k) (by omega) (by omega) (by omega)]

section Substitution

open MvPowerSeries

variable {R : Type*} [_root_.CommRing R] {σ : Type*}

private theorem le_order_add_of_le {N : ℕ∞} {f g : MvPowerSeries σ R}
    (hf : N ≤ f.order) (hg : N ≤ g.order) : N ≤ (f + g).order :=
  (le_min hf hg).trans min_order_le_add

private theorem le_order_pow_difference {f g : MvPowerSeries σ R} {shift : ℕ}
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0)
    (hd : ((shift + 1 : ℕ) : ℕ∞) ≤ (f - g).order) (m : ℕ) :
    ((m + shift : ℕ) : ℕ∞) ≤ (f ^ m - g ^ m).order := by
  induction m with
  | zero => simp [order_zero]
  | succ m ih =>
    rw [pow_succ, pow_succ, show f ^ m * f - g ^ m * g =
      (f ^ m - g ^ m) * f + g ^ m * (f - g) by ring]
    apply le_order_add_of_le
    · have h := (add_le_add ih (one_le_order_iff_constCoeff_eq_zero.mpr hf)).trans
        (le_order_mul (f := f ^ m - g ^ m) (g := f))
      simpa only [Nat.cast_add, Nat.cast_succ, add_right_comm] using h
    · have h := (add_le_add (le_order_pow_of_constantCoeff_eq_zero m hg) hd).trans
        (le_order_mul (f := g ^ m) (g := f - g))
      simpa only [Nat.cast_add, Nat.cast_succ, Nat.cast_zero, add_zero, zero_add, add_assoc,
        add_comm (1 : ℕ∞)] using h

private theorem le_order_prod_difference {shift : ℕ} (a b : Fin 2 → MvPowerSeries σ R)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (hab : ∀ i, ((shift + 1 : ℕ) : ℕ∞) ≤ (a i - b i).order) (d : Fin 2 →₀ ℕ) :
    ((d.degree + shift : ℕ) : ℕ∞) ≤
      ((d.prod fun i m => a i ^ m) - (d.prod fun i m => b i ^ m)).order := by
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [show a 0 ^ d 0 * a 1 ^ d 1 - b 0 ^ d 0 * b 1 ^ d 1 =
    (a 0 ^ d 0 - b 0 ^ d 0) * a 1 ^ d 1 + b 0 ^ d 0 * (a 1 ^ d 1 - b 1 ^ d 1) by ring]
  apply le_order_add_of_le
  · have h := (add_le_add (le_order_pow_difference (ha 0) (hb 0) (hab 0) (d 0))
      (le_order_pow_of_constantCoeff_eq_zero (d 1) (ha 1))).trans le_order_mul
    simpa only [Nat.cast_add, add_right_comm] using h
  · have h := (add_le_add (le_order_pow_of_constantCoeff_eq_zero (d 0) (hb 0))
      (le_order_pow_difference (ha 1) (hb 1) (hab 1) (d 1))).trans le_order_mul
    simpa only [Nat.cast_add, add_assoc] using h

private theorem coeff_subst_eq_of_le_order {shift low : ℕ} (f : MvPowerSeries (Fin 2) R)
    (a b : Fin 2 → MvPowerSeries σ R)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (hab : ∀ i, ((shift + 1 : ℕ) : ℕ∞) ≤ (a i - b i).order) (d : σ →₀ ℕ)
    (hf : (low : ℕ∞) ≤ f.order) (hd : d.degree < low + shift) :
    (f.subst a).coeff d = (f.subst b).coeff d := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext e
  by_cases he : e.degree < low
  · rw [coeff_of_lt_order ((by exact_mod_cast he : (e.degree : ℕ∞) < low).trans_le hf),
      zero_smul, zero_smul]
  · congr 1
    apply coeff_eq_of_lt_order_sub
    have hlt : (d.degree : ℕ∞) < ((e.degree + shift : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : d.degree < e.degree + shift)
    exact hlt.trans_le (le_order_prod_difference a b ha hb hab e)

private noncomputable abbrev binaryIndex (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private noncomputable abbrev ternaryIndex (x y z : Fin 3) (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single x i + Finsupp.single y j + Finsupp.single z k

private theorem binaryIndex_eta (d : Fin 2 →₀ ℕ) : binaryIndex (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

private theorem coeff_series_sub_additive (a : ℕ × ℕ → R) (i j : ℕ) :
    (series a - (X 0 + X 1)).coeff (binaryIndex i j) =
      match i, j with
      | 0, _ => 0
      | _, 0 => 0
      | i + 1, j + 1 => a (i, j) := by
  classical
  rw [map_sub, map_add, coeff_X, coeff_X]
  have hX (x : Fin 2) : binaryIndex i j = Finsupp.single x 1 ↔
      i = (Finsupp.single x 1 : Fin 2 →₀ ℕ) 0 ∧ j = (Finsupp.single x 1 : Fin 2 →₀ ℕ) 1 := by
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h,
        by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h⟩
    · rintro ⟨hi, hj⟩
      rw [hi, hj, binaryIndex_eta]
  simp only [hX 0, hX 1]
  change (series a) (binaryIndex i j) - _ = _
  cases i <;> cases j <;> simp [series]

private theorem le_order_series_sub_additive (a : ℕ × ℕ → R) (n : ℕ)
    (ha : ∀ i j, i + j + 2 < n → a (i, j) = 0) :
    (n : ℕ∞) ≤ (series a - (X 0 + X 1)).order := by
  apply nat_le_order
  intro d hd
  rw [← binaryIndex_eta d, coeff_series_sub_additive]
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  generalize d 0 = i at hd ⊢
  generalize d 1 = j at hd ⊢
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · exact ha _ _ (by omega)

private theorem coeff_linear_pair_pow (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (i j k u v : ℕ) :
    (((X x + X y : MvPowerSeries (Fin 3) R) ^ u) * X z ^ v).coeff
      (ternaryIndex x y z i j k) =
    if u = i + j ∧ v = k then ((i + j).choose i : R) else 0 := by
  classical
  rw [(Commute.all (X x : MvPowerSeries (Fin 3) R) (X y)).add_pow', Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_nsmul, X_pow_eq, monomial_mul_monomial, mul_one, coeff_monomial]
  have hind (a b : ℕ) : ternaryIndex x y z i j k = ternaryIndex x y z a b v ↔
      i = a ∧ j = b ∧ k = v := by
    constructor
    · intro h
      exact ⟨by simpa [hxy, hxz] using congrArg (fun d : Fin 3 →₀ ℕ => d x) h,
        by simpa [hxy.symm, hyz] using congrArg (fun d : Fin 3 →₀ ℕ => d y) h,
        by simpa [hxz.symm, hyz.symm] using congrArg (fun d : Fin 3 →₀ ℕ => d z) h⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [hind]
  by_cases h : u = i + j ∧ v = k
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single (i, j)]
    · simp
    · rintro ⟨a, b⟩ _ hab
      have hn : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩
        exact hab rfl
      simp [hn]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hab' := Finset.mem_antidiagonal.mp hab
    have hn : ¬ (i = a ∧ j = b ∧ k = v) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h ⟨hab'.symm, rfl⟩
    simp [hn]

private theorem subst_rename_pair (f : MvPowerSeries (Fin 2) R) (e : Fin 2 ↪ Fin 3) :
    rename e f = f.subst ![X (e 0), X (e 1)] := by
  rw [rename_eq_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem coeff_assoc_renamed
    (a : ℕ × ℕ → R) (e : Fin 2 ↪ Fin 3) (z : Fin 3)
    (hz₀ : e 0 ≠ z) (hz₁ : e 1 ≠ z)
    (i j k : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ha : ∀ u v, u + v + 2 < i + j + k → a (u, v) = 0) :
    ((series a).subst ![rename e (series a), X z]).coeff (ternaryIndex (e 0) (e 1) z i j k) =
      (i + j).choose i • a (i + j - 1, k - 1) := by
  classical
  let f := series a
  let L : MvPowerSeries (Fin 2) R := X 0 + X 1
  let A : Fin 2 → MvPowerSeries (Fin 3) R := ![rename e f, X z]
  let B : Fin 2 → MvPowerSeries (Fin 3) R := ![X (e 0) + X (e 1), X z]
  let d := ternaryIndex (e 0) (e 1) z i j k
  have hconst : f.constantCoeff = 0 := by
    change (series a) 0 = 0
    simp [series]
  have hA : ∀ s, (A s).constantCoeff = 0 := by
    intro s
    fin_cases s <;> simp [A, hconst]
  have hB : ∀ s, (B s).constantCoeff = 0 := by
    intro s
    fin_cases s <;> simp [B]
  have hc : ∀ s, (2 : ℕ∞) ≤ (A s - B s).order := by
    intro s
    fin_cases s
    · change (2 : ℕ∞) ≤ (rename e f - (X (e 0) + X (e 1))).order
      have hL : rename e L = X (e 0) + X (e 1) := by simp [L]
      rw [← hL, ← map_sub, subst_rename_pair]
      apply le_trans _ (le_order_subst HasSubst.X_X _)
      have ho : (1 : ℕ∞) ≤
        ⨅ s : Fin 2, (![X (e 0), X (e 1)] s : MvPowerSeries (Fin 3) R).order :=
        le_iInf fun s => one_le_order_iff_constCoeff_eq_zero.mpr (by fin_cases s <;> simp)
      have hg : (2 : ℕ∞) ≤ (f - L).order :=
        le_order_series_sub_additive a 2 (fun _ _ hh => by omega)
      simpa only [one_mul] using mul_le_mul' ho hg
    · change (2 : ℕ∞) ≤ (X z - X z : MvPowerSeries (Fin 3) R).order
      simp [order_zero]
  have hdeg : d.degree = i + j + k := by simp [d]
  have hdiff : (d.degree : ℕ∞) ≤ (f - L).order := by
    rw [hdeg]
    exact le_order_series_sub_additive a _ ha
  have hAz : (rename e f).coeff d = 0 := by
    apply coeff_rename_eq_zero
    rintro ⟨d', hd'⟩
    have hz : z ∉ Set.range e := by
      rintro ⟨s, hs⟩
      fin_cases s
      · exact hz₀ hs
      · exact hz₁ hs
    have hh := Finsupp.mapDomain_of_notMem_range d' z hz
    rw [hd'] at hh
    have : d z = k := by simp [d, hz₀.symm, hz₁.symm]
    omega
  have hXz : (X z : MvPowerSeries (Fin 3) R).coeff d = 0 := by
    rw [coeff_X, ite_eq_right]
    intro he
    have hh := congrArg (fun d : Fin 3 →₀ ℕ => d (e 0)) he
    have : e 0 ≠ e 1 := fun hh' => Fin.zero_ne_one (e.injective hh')
    simp [d, this, hz₀] at hh
    omega
  have hleft : (L.subst A).coeff d = 0 := by
    dsimp [L]
    rw [subst_add (hasSubst_of_constantCoeff_zero hA),
      subst_X (hasSubst_of_constantCoeff_zero hA), subst_X (hasSubst_of_constantCoeff_zero hA),
      map_add]
    change (rename e f).coeff d + (X z).coeff d = 0
    rw [hAz, hXz, add_zero]
  change (f.subst A).coeff d = _
  rw [← sub_add_cancel f L, subst_add (hasSubst_of_constantCoeff_zero hA), map_add,
    hleft, add_zero, coeff_subst_eq_of_le_order (shift := 1) (f - L) A B hA hB
      (by exact hc) d hdiff (Nat.lt_succ_self _),
    coeff_subst (hasSubst_of_constantCoeff_zero hB)]
  have hprod (u : Fin 2 →₀ ℕ) :
      (u.prod fun s m => B s ^ m).coeff d =
        if u 0 = i + j ∧ u 1 = k then ((i + j).choose i : R) else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    exact coeff_linear_pair_pow _ _ _ (fun he => Fin.zero_ne_one (e.injective he))
      hz₀ hz₁ i j k (u 0) (u 1)
  simp_rw [hprod]
  rw [finsum_eq_single _ (binaryIndex (i + j) k)]
  · have hi' : i + j = (i + j - 1) + 1 := by omega
    have hk' : k = (k - 1) + 1 := by omega
    have hcoef : (f - L).coeff (binaryIndex (i + j) k) = a (i + j - 1, k - 1) := by
      conv_lhs => rw [hi', hk']
      exact coeff_series_sub_additive a _ _
    rw [ite_eq_left (by simp), hcoef, smul_eq_mul, nsmul_eq_mul, mul_comm]
  · intro u hu
    rw [ite_eq_right, smul_zero]
    intro he
    apply hu
    rw [← binaryIndex_eta u, he.1, he.2]

private theorem coeff_swapSeries (f : MvPowerSeries (Fin 2) R) (i j : ℕ) :
    (swapSeries f).coeff (binaryIndex i j) = f.coeff (binaryIndex j i) := by
  let e := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  have he₀ : e 0 = 1 := by decide
  have he₁ : e 1 = 0 := by decide
  have he : swapSeries f = rename e f := by
    rw [rename_eq_subst]
    unfold swapSeries
    congr 1
    funext k
    fin_cases k
    · exact (congrArg X he₀).symm
    · exact (congrArg X he₁).symm
  have hd : Finsupp.embDomain e (binaryIndex j i) = binaryIndex i j := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, he₀, he₁, add_comm]
  rw [he, ← hd, coeff_embDomain_rename]

private theorem mixed_cocycle_of_series (a : ℕ × ℕ → R) (n : ℕ)
    (hcomm : series a = swapSeries (series a))
    (hassoc : assocLeft (series a) = assocRight (series a))
    (ha : ∀ i j, i + j + 2 < n → a (i, j) = 0) :
    let c := fun i j : ℕ => a (i - 1, j - 1)
    (∀ i j, 0 < i → 0 < j → i + j = n → c i j = c j i) ∧
    (∀ i j k, 0 < i → 0 < j → 0 < k → i + j + k = n →
      (i + j).choose i • c (i + j) k = (j + k).choose j • c i (j + k)) := by
  have hsym (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
      a (i - 1, j - 1) = a (j - 1, i - 1) := by
    have h := congrArg (coeff (binaryIndex i j)) hcomm
    rw [coeff_swapSeries] at h
    obtain _ | i := i
    · omega
    obtain _ | j := j
    · omega
    simpa only [coeff_series_mixed, Nat.succ_sub_one] using h
  refine ⟨fun i j hi hj _ => hsym i j hi hj, ?_⟩
  intro i j k hi hj hk hijk
  let f := series a
  let e₁ : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
  let e₂ : Fin 2 ↪ Fin 3 := Fin.succEmb 2
  have hconst : f.constantCoeff = 0 := by
    change (series a) 0 = 0
    simp [series]
  have hswap : f.subst ![X (0 : Fin 3), rename e₂ f] =
      f.subst ![rename e₂ f, X (0 : Fin 3)] := by
    let b : Fin 2 → MvPowerSeries (Fin 3) R := ![X 0, rename e₂ f]
    have hb : HasSubst b := hasSubst_of_constantCoeff_zero (by
      intro s
      fin_cases s <;> simp [b, hconst])
    change f.subst b = _
    have hcomm' : f = swapSeries f := hcomm
    nth_rw 1 [hcomm']
    unfold swapSeries
    rw [subst_comp_subst_apply HasSubst.X_X hb]
    congr 1
    funext s
    fin_cases s <;> simp [b, subst_X hb]
  have h₁ : e₁ 0 = 0 := rfl
  have h₂ : e₁ 1 = 1 := rfl
  have h₃ : e₂ 0 = 1 := rfl
  have h₄ : e₂ 1 = 2 := rfl
  have hl := coeff_assoc_renamed a e₁ 2 (by decide) (by decide) i j k hi hj hk
    (by simpa only [hijk] using ha)
  have hr := coeff_assoc_renamed a e₂ 0 (by decide) (by decide) j k i hj hk hi
    (by simpa only [show j + k + i = n by omega] using ha)
  rw [subst_rename_pair f e₁, h₁, h₂] at hl
  rw [← hswap, subst_rename_pair f e₂, h₃, h₄] at hr
  rw [hsym (j + k) i (by omega) hi] at hr
  have hd : ternaryIndex 1 2 0 j k i = ternaryIndex 0 1 2 i j k := by
    unfold ternaryIndex
    ac_rfl
  rw [hd] at hr
  exact hl.symm.trans ((congrArg (coeff (ternaryIndex 0 1 2 i j k)) hassoc).trans hr)

private theorem series_map_coeffs {S : Type*} [_root_.CommRing S]
    (a : ℕ × ℕ → R) (f : R →+* S) :
    (series a).map f = series (fun p => f (a p)) := by
  ext1 d
  rw [coeff_map]
  change f (series a d) = series (fun p => f (a p)) d
  unfold series
  cases d 0 <;> cases d 1 <;> simp

private theorem series_map_universal (f : Ring →+* R) :
    (universal.map f).toPowerSeries = series (fun p => f (generator p)) := by
  change (generic.map (Ideal.Quotient.mk relationIdeal)).map f = _
  unfold generic
  rw [series_map_coeffs, series_map_coeffs]
  rfl

end Substitution

section Generators

open MvPolynomial

private noncomputable def candidate (t : ℕ → ℕ → ℤ) (n : ℕ) : CoeffRing :=
  ∑ i ∈ Finset.Icc 1 (n + 1), t n i • X (i - 1, n + 2 - i - 1)

private theorem candidate_homogeneous (t : ℕ → ℕ → ℤ) (n : ℕ) :
    IsWeightedHomogeneous weight (candidate t n) (n + 1) := by
  apply (weightedHomogeneousSubmodule ℤ weight (n + 1)).sum_mem
  intro i hi
  apply Submodule.smul_mem
  have hm := Finset.mem_Icc.mp hi
  have h : weight (i - 1, n + 2 - i - 1) = n + 1 := by
    unfold weight
    dsimp
    omega
  rw [← h]
  exact isWeightedHomogeneous_X ℤ weight _

private theorem quotient_mem_of_homogeneous (B : Subalgebra ℤ Ring) (k : ℕ)
    (hb : ∀ i, weight i ≤ k → generator i ∈ B) {p : CoeffRing}
    (hp : IsWeightedHomogeneous weight p k) : Ideal.Quotient.mk relationIdeal p ∈ B := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact (map_zero (Ideal.Quotient.mk relationIdeal)).symm ▸ B.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
  | monomial d r hd =>
    rw [monomial_eq, map_mul]
    apply B.mul_mem
    · exact B.algebraMap_mem r
    · rw [Finsupp.prod, map_prod]
      apply B.prod_mem
      intro i hi
      rw [map_pow]
      have hwi := Finsupp.le_weight_of_ne_zero (w := weight) (fun _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mp hi)
      exact B.pow_mem (hb i (hd ▸ hwi)) _

private theorem quotient_component_mem_of_mem_lower (B : Subalgebra ℤ Ring) (k : ℕ)
    (hb : ∀ i, weight i < k → generator i ∈ B) (p : CoeffRing)
    (hp : p ∈ Ideal.span (X '' {i | weight i < k})) :
    Ideal.Quotient.mk relationIdeal (weightedHomogeneousComponent weight k p) ∈ B := by
  change p ∈ Submodule.span CoeffRing (X '' {i | weight i < k}) at hp
  rw [Finsupp.span_eq_range_linearCombination] at hp
  obtain ⟨r, rfl⟩ := hp
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  apply B.sum_mem
  intro i _
  obtain ⟨i', hi', hi⟩ := i.property
  have hwi : weight i' ≤ k := (show weight i' < k from hi').le
  change Ideal.Quotient.mk relationIdeal (weightedHomogeneousComponent weight k (r i * i)) ∈ B
  rw [← hi, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
    (isWeightedHomogeneous_X ℤ weight i') hwi, map_mul]
  refine B.mul_mem (quotient_mem_of_homogeneous B _ (fun j hj => hb j (by
    have hw : 0 < weight i' := by simp [weight]
    omega)) (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) (hb _ hi')

private theorem candidate_surjective (q t : ℕ → ℕ → ℤ)
    (hq : ∀ n, BinomialCocycle (n + 2) (fun i _ => q n i))
    (ht : ∀ n, (∑ i ∈ Finset.Icc 1 (n + 1), q n i * t n i) = 1) :
    Function.Surjective ((Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval (candidate t))) := by
  classical
  let f := (Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval (candidate t))
  let B := f.range
  have hB (i : ℕ × ℕ) : generator i ∈ B := by
    induction h : weight i using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      let n := k - 1
      have hpos : 0 < weight i := by simp [weight]
      have hk : k = n + 1 := by dsimp [n]; omega
      -- Kill lower weights to isolate the linear part of associativity in weight `k`.
      let L : Ideal CoeffRing := Ideal.span (X '' {i | weight i < k})
      let mk := Ideal.Quotient.mk relationIdeal
      let J := L.map mk
      let proj := Ideal.Quotient.mk J
      let φ := proj.comp mk
      let F : FormalGroup (Ring ⧸ J) := universal.map proj
      let a := fun j => proj (generator j)
      have hF : F.toPowerSeries = series a :=
        series_map_universal (R := Ring ⧸ J) proj
      have hcomm : series a = swapSeries (series a) := by
        rw [← hF]
        exact (comm_map_universal (R := Ring ⧸ J) proj).comm
      have hassoc : assocLeft (series a) = assocRight (series a) := by
        rw [← hF]
        exact F.assoc
      have ha : ∀ u v, u + v + 2 < n + 2 → a (u, v) = 0 := by
        intro u v huv
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_map_of_mem mk
        refine Ideal.subset_span ⟨(u, v), ?_, rfl⟩
        change weight (u, v) < k
        simp only [weight]
        omega
      obtain ⟨hsym, hassoc'⟩ := mixed_cocycle_of_series a (n + 2) hcomm hassoc ha
      have h1 : n + 2 - 1 = n + 1 := by omega
      have hcoeff := binomialCocycle_span (by omega : 2 ≤ n + 2) (hq n)
        (by simpa only [h1] using ht n) (fun u v => a (u - 1, v - 1))
        hsym hassoc' (i.1 + 1) (i.2 + 1) (by omega) (by omega) (by simp [weight] at h; omega)
      obtain ⟨z, hz⟩ := hcoeff
      have hc : proj (mk (X i - z • candidate t n)) = 0 := by
        change φ (X i - z • candidate t n) = 0
        rw [map_sub, sub_eq_zero, map_zsmul]
        simpa only [a, candidate, φ, mk, RingHom.comp_apply, generator, Nat.add_sub_cancel, h1,
          map_sum, map_zsmul] using hz
      obtain ⟨p, hp, hmk⟩ := (Ideal.mem_map_iff_of_surjective mk
        (Ideal.Quotient.mk_surjective (I := relationIdeal))).mp
          (Ideal.Quotient.eq_zero_iff_mem.mp hc)
      have hd : p - (X i - z • candidate t n) ∈ relationIdeal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, sub_eq_zero]
        exact hmk
      have he := weightedHomogeneousComponent_mem_of_mem ℤ weight relationIdeal_homogeneous hd k
      have hx : IsWeightedHomogeneous weight (X i - z • candidate t n) k := by
        have hi := isWeightedHomogeneous_X ℤ weight i
        rw [h] at hi
        apply hi.sub
        rw [hk]
        exact (weightedHomogeneousSubmodule ℤ weight (n + 1)).smul_mem z
          (candidate_homogeneous t n)
      rw [map_sub, hx.weightedHomogeneousComponent_same] at he
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr he
      rw [map_sub, sub_eq_zero] at hh
      have hp' := quotient_component_mem_of_mem_lower B k (fun j hj => ih _ hj j rfl) p hp
      rw [hh, map_sub, map_zsmul] at hp'
      have hm : mk (candidate t n) ∈ B := ⟨X n, by simp [f, mk]⟩
      change mk (X i) ∈ B
      suffices hm' : mk (X i) - z • mk (candidate t n) + z • mk (candidate t n) ∈ B by
        simpa only [sub_add_cancel] using hm'
      exact B.add_mem hp' (B.zsmul_mem hm z)
  intro r
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change Ideal.Quotient.mk relationIdeal p ∈ B
  induction p using MvPolynomial.induction_on with
  | C a => exact B.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p n hp => rw [map_mul]; exact B.mul_mem hp (hB n)

end Generators

section Independence

open MvPowerSeries

variable {R : Type*} [_root_.CommRing R]

private theorem series_eq_mixed (F : FormalGroup R) [F.IsComm] :
    F.toPowerSeries = series (mixedCoeff F) := by
  have h := series_map_universal (classify F)
  rw [map_classify] at h
  simpa only [classify_generator] using h

private theorem coeff_binary_add_pow (m i j : ℕ) :
    ((X 0 + X 1 : MvPowerSeries (Fin 2) R) ^ m).coeff (binaryIndex i j) =
      if i + j = m then (m.choose i : R) else 0 := by
  let L := (X 0 + X 1 : MvPowerSeries (Fin 2) R)
  have h : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [L])
  change (L ^ m).coeff (binaryIndex i j) = _
  have hx : PowerSeries.subst L (PowerSeries.X : PowerSeries R) = L := PowerSeries.subst_X h
  have hp : PowerSeries.subst L ((PowerSeries.X : PowerSeries R) ^ m) = L ^ m := by
    rw [PowerSeries.subst_pow h, hx]
  rw [← hp, PowerSeries.coeff_subst_X_zero_add_X_one]
  have h₀ : binaryIndex i j 0 = i := by simp
  have h₁ : binaryIndex i j 1 = j := by simp
  rw [h₀, h₁, PowerSeries.coeff_X_pow]
  by_cases h' : i + j = m <;> simp [h']

private theorem unary_then_subst {σ τ : Type} (x : MvPowerSeries σ R)
    (hx : x.constantCoeff = 0) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (u : PowerSeries R) : (PowerSeries.subst x u).subst a = PowerSeries.subst (x.subst a) u := by
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero hx).const ha, ← PowerSeries.subst_def]

private theorem exists_polynomial_coordinate (F : FormalGroup R) [F.IsComm]
    (m : ℕ) (hm : 2 ≤ m) (b : R) :
    let φ : PowerSeries R := PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ m
    ∃ G : FormalGroup R, G.IsComm ∧
      PowerSeries.subst F.toPowerSeries φ =
        G.toPowerSeries.subst (fun s => PowerSeries.subst (X s) φ) := by
  classical
  let φ : PowerSeries R := PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ m
  have hφ₀ : φ.constantCoeff = 0 := by simp [φ, zero_pow (by omega : m ≠ 0)]
  have hφ₁ : φ.coeff 1 = 1 := by
    simp [φ, PowerSeries.coeff_X_pow, show (1 : ℕ) ≠ m by omega]
  have hu : IsUnit (φ.coeff 1) := hφ₁ ▸ isUnit_one
  let ψ := φ.substInvOfIsUnit hu
  have hψ₀ : ψ.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit φ hu
  have hψ₁ : ψ.coeff 1 = 1 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    have he : hu.unit = 1 := Units.ext (hu.unit_spec.trans hφ₁)
    rw [he, inv_one, Units.val_one]
  let forward {σ : Type} (x : MvPowerSeries σ R) := PowerSeries.subst x φ
  let backward {σ : Type} (x : MvPowerSeries σ R) := PowerSeries.subst x ψ
  let compose {σ : Type} (x y : MvPowerSeries σ R) := F.toPowerSeries.subst ![x, y]
  let T {σ : Type} (x y : MvPowerSeries σ R) := forward (compose (backward x) (backward y))
  have pair_subst {σ : Type} {x y : MvPowerSeries σ R}
      (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) : HasSubst ![x, y] :=
    hasSubst_of_constantCoeff_zero (by intro s; fin_cases s <;> assumption)
  have hf {σ : Type} (x : MvPowerSeries σ R) (hx : x.constantCoeff = 0) :
      (forward x).constantCoeff = 0 := PowerSeries.constantCoeff_subst_eq_zero hx φ hφ₀
  have hb {σ : Type} (x : MvPowerSeries σ R) (hx : x.constantCoeff = 0) :
      (backward x).constantCoeff = 0 := PowerSeries.constantCoeff_subst_eq_zero hx ψ hψ₀
  have hc {σ : Type} {x y : MvPowerSeries σ R}
      (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
      (compose x y).constantCoeff = 0 :=
    constantCoeff_subst_eq_zero (pair_subst hx hy)
      (by intro s; fin_cases s <;> assumption) F.zero_constantCoeff
  have ht {σ : Type} {x y : MvPowerSeries σ R}
      (hx : x.constantCoeff = 0) (hy : y.constantCoeff = 0) :
      (T x y).constantCoeff = 0 := hf _ (hc (hb _ hx) (hb _ hy))
  have hbf {σ : Type} (x : MvPowerSeries σ R) (hx : x.constantCoeff = 0) :
      backward (forward x) = x := by
    let hs := PowerSeries.HasSubst.of_constantCoeff_zero hx
    change PowerSeries.subst (PowerSeries.subst x φ) ψ = x
    rw [← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero hφ₀) hs,
      PowerSeries.subst_substInvOfIsUnit_left φ hφ₀ hu, PowerSeries.subst_X hs]
  have hT {σ : Type} (x y : MvPowerSeries σ R) (hx : x.constantCoeff = 0)
      (hy : y.constantCoeff = 0) :
      (T (X 0) (X 1)).subst ![x, y] = T x y := by
    let hxy := pair_subst hx hy
    have hX (s : Fin 2) : (X s : MvPowerSeries (Fin 2) R).constantCoeff = 0 :=
      constantCoeff_X s
    dsimp only [T, forward, compose, backward]
    rw [unary_then_subst _ (hc (hb _ (hX 0)) (hb _ (hX 1))) hxy,
      MvPowerSeries.subst_comp_subst_apply (pair_subst (hb _ (hX 0)) (hb _ (hX 1))) hxy]
    congr 2
    funext s
    dsimp only [backward]
    fin_cases s <;>
      simp [unary_then_subst _ (constantCoeff_X _) hxy, MvPowerSeries.subst_X hxy]
  have hcommT {σ : Type} (x y : MvPowerSeries σ R) (hx : x.constantCoeff = 0)
      (hy : y.constantCoeff = 0) : T x y = T y x := by
    dsimp only [T]
    congr 1
    exact F.comm' (PowerSeries.HasSubst.of_constantCoeff_zero (hb _ hx))
      (PowerSeries.HasSubst.of_constantCoeff_zero (hb _ hy))
  have hassocT {σ : Type} (x y z : MvPowerSeries σ R) (hx : x.constantCoeff = 0)
      (hy : y.constantCoeff = 0) (hz : z.constantCoeff = 0) :
      T (T x y) z = T x (T y z) := by
    dsimp only [T]
    rw [hbf _ (hc (hb _ hx) (hb _ hy)), hbf _ (hc (hb _ hy) (hb _ hz))]
    congr 1
    exact F.assoc' (PowerSeries.HasSubst.of_constantCoeff_zero (hb _ hx))
      (PowerSeries.HasSubst.of_constantCoeff_zero (hb _ hy))
      (PowerSeries.HasSubst.of_constantCoeff_zero (hb _ hz))
  let x (s : Fin 2) : MvPowerSeries (Fin 2) R := X s
  have hlin (s : Fin 2) : (T (x 0) (x 1)).coeff (Finsupp.single s 1) = 1 := by
    let a : Fin 2 → MvPowerSeries (Fin 2) R := ![backward (x 0), backward (x 1)]
    let L := x 0 + x 1
    let B := compose (backward (x 0)) (backward (x 1))
    have ha (i : Fin 2) : (a i).constantCoeff = 0 := by
      fin_cases i
      · exact hb _ (constantCoeff_X _)
      · exact hb _ (constantCoeff_X _)
    have hB : B.constantCoeff = 0 :=
      hc (hb _ (constantCoeff_X _)) (hb _ (constantCoeff_X _))
    have hL : (2 : ℕ∞) ≤ (F.toPowerSeries - L).order := by
      rw [series_eq_mixed F]
      exact le_order_series_sub_additive _ 2 (by intro i j h; omega)
    have hdiff : (2 : ℕ∞) ≤ ((F.toPowerSeries - L).subst a).order := by
      apply le_trans _ (le_order_subst (hasSubst_of_constantCoeff_zero ha) _)
      have hmin : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
        le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
      simpa only [one_mul] using mul_le_mul' hmin hL
    have he : B = (F.toPowerSeries - L).subst a + backward (x 0) + backward (x 1) := by
      have h := subst_add (hasSubst_of_constantCoeff_zero ha) (F.toPowerSeries - L) L
      rw [sub_add_cancel] at h
      have hL' : L.subst a = backward (x 0) + backward (x 1) := by
        change (X 0 + X 1 : MvPowerSeries (Fin 2) R).subst a = _
        rw [subst_add (hasSubst_of_constantCoeff_zero ha),
          subst_X (hasSubst_of_constantCoeff_zero ha), subst_X (hasSubst_of_constantCoeff_zero ha)]
        rfl
      rw [hL'] at h
      rw [add_assoc]
      exact h
    let d := Finsupp.single s 1
    have hd : d.degree = 1 := Finsupp.degree_single _ _
    have hcoeff : ((F.toPowerSeries - L).subst a).coeff d = 0 :=
      coeff_of_lt_order (by rw [hd]; exact (by decide : (1 : ℕ∞) < 2).trans_le hdiff)
    have hp : (B ^ m).coeff d = 0 := coeff_of_lt_order (by
      rw [hd]
      exact (by exact_mod_cast (by omega : 1 < m) : (1 : ℕ∞) < (m : ℕ∞)).trans_le
        (le_order_pow_of_constantCoeff_eq_zero m hB))
    let hBs := PowerSeries.HasSubst.of_constantCoeff_zero hB
    change (PowerSeries.subst B φ).coeff d = 1
    dsimp only [φ]
    rw [PowerSeries.subst_add hBs, PowerSeries.subst_mul hBs, PowerSeries.subst_C,
      PowerSeries.subst_pow hBs, PowerSeries.subst_X hBs, map_add, coeff_C_mul, hp, mul_zero,
      add_zero, he, map_add, map_add, hcoeff, zero_add]
    change (PowerSeries.subst (X 0) ψ).coeff d + (PowerSeries.subst (X 1) ψ).coeff d = 1
    fin_cases s <;> simp [d, PowerSeries.coeff_subst_single, hψ₁]
  let G : FormalGroup R :=
    { toPowerSeries := T (x 0) (x 1)
      zero_constantCoeff := ht (constantCoeff_X _) (constantCoeff_X _)
      lin_coeff_X := hlin 0
      lin_coeff_Y := hlin 1
      assoc := by
        rw [hT _ _ (constantCoeff_X _) (constantCoeff_X _),
          hT _ _ (constantCoeff_X _) (constantCoeff_X _),
          hT _ _ (ht (constantCoeff_X _) (constantCoeff_X _)) (constantCoeff_X _),
          hT _ _ (constantCoeff_X _) (ht (constantCoeff_X _) (constantCoeff_X _))]
        exact hassocT _ _ _ (constantCoeff_X _) (constantCoeff_X _) (constantCoeff_X _) }
  refine ⟨G, ⟨?_⟩, ?_⟩
  · change T (x 0) (x 1) = (T (x 0) (x 1)).subst ![x 1, x 0]
    rw [hT _ _ (constantCoeff_X _) (constantCoeff_X _)]
    exact hcommT _ _ (constantCoeff_X _) (constantCoeff_X _)
  · have hvec : (fun s : Fin 2 => forward (x s)) = ![forward (x 0), forward (x 1)] := by
      funext s
      fin_cases s <;> rfl
    change forward F.toPowerSeries = (T (x 0) (x 1)).subst (fun s => forward (x s))
    rw [hvec, hT _ _ (hf _ (constantCoeff_X _)) (hf _ (constantCoeff_X _))]
    dsimp only [T]
    rw [hbf _ (constantCoeff_X _), hbf _ (constantCoeff_X _)]
    congr 1
    have hx : (![x 0, x 1] : Fin 2 → MvPowerSeries (Fin 2) R) = X := by
      funext s
      fin_cases s <;> rfl
    exact (congrFun subst_self F.toPowerSeries).symm.trans (by rw [← hx]; rfl)

private theorem change_coordinate_coeff (F : FormalGroup R) [F.IsComm] (m : ℕ) (hm : 2 ≤ m)
    (b : R) :
    ∃ G : FormalGroup R, G.IsComm ∧ ∀ u v, u + v + 2 ≤ m →
      mixedCoeff G (u, v) = mixedCoeff F (u, v) +
        if u + v + 2 = m then b * (m.choose (u + 1) : R) else 0 := by
  classical
  let φ := PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ m
  obtain ⟨G, hcomm, hiso⟩ := exists_polynomial_coordinate F m hm b
  let := hcomm
  refine ⟨G, inferInstance, fun u v huv => ?_⟩
  let d := binaryIndex (u + 1) (v + 1)
  let L : MvPowerSeries (Fin 2) R := X 0 + X 1
  let A : Fin 2 → MvPowerSeries (Fin 2) R := fun s => X s + C b * X s ^ m
  have hA : ∀ s, (A s).constantCoeff = 0 := by
    intro s
    simp [A, zero_pow (by omega : m ≠ 0)]
  have hX : ∀ s : Fin 2, (X s : MvPowerSeries (Fin 2) R).constantCoeff = 0 :=
    constantCoeff_X
  have hne (s : Fin 2) (k : ℕ) : d ≠ Finsupp.single s k := by
    intro h
    fin_cases s
    · have he := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
      simp [d] at he
    · have he := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
      simp [d] at he
  have hAZ (s : Fin 2) : (A s).coeff d = 0 := by
    rw [show A s = X s + C b * X s ^ m from rfl, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
    simp only [ite_eq_right (hne _ _), mul_zero, add_zero]
  have hL : L.coeff d = 0 := by
    dsimp [L]
    rw [map_add, coeff_X, coeff_X, ite_eq_right (hne _ _), ite_eq_right (hne _ _), add_zero]
  have hd : d.degree = u + v + 2 := by
    simp only [d, binaryIndex, map_add, Finsupp.degree_single]
    omega
  have hAd (s : Fin 2) : (m : ℕ∞) ≤ (A s - X s).order := by
    rw [show A s - X s = C b * X s ^ m by simp [A]]
    have h := le_order_pow_of_constantCoeff_eq_zero m (hX s)
    exact h.trans (by simpa only [smul_eq_C_mul] using
      (le_order_smul (a := b) (f := (X s : MvPowerSeries (Fin 2) R) ^ m)))
  have hG : (2 : ℕ∞) ≤ (G.toPowerSeries - L).order := by
    rw [series_eq_mixed G]
    exact le_order_series_sub_additive _ 2 (fun _ _ hh => by omega)
  have hshift : ∀ s, (((m - 1) + 1 : ℕ) : ℕ∞) ≤ (A s - X s).order := by
    intro s
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact hAd s
  have hsub : (G.toPowerSeries.subst A).coeff d = G.toPowerSeries.coeff d := by
    nth_rw 1 [← sub_add_cancel G.toPowerSeries L]
    rw [subst_add (hasSubst_of_constantCoeff_zero hA), map_add,
      coeff_subst_eq_of_le_order (low := 2) (G.toPowerSeries - L) A X hA hX hshift d hG
        (by omega)]
    have hs : (G.toPowerSeries - L).subst X = G.toPowerSeries - L :=
      congrFun subst_self _
    rw [hs, map_sub, hL, sub_zero]
    change _ + ((X 0 + X 1 : MvPowerSeries (Fin 2) R).subst A).coeff d = _
    rw [subst_add (hasSubst_of_constantCoeff_zero hA),
      subst_X (hasSubst_of_constantCoeff_zero hA), subst_X (hasSubst_of_constantCoeff_zero hA),
      map_add, hAZ, hAZ, add_zero, add_zero]
  have hfsub : (PowerSeries.subst F.toPowerSeries φ) =
      F.toPowerSeries + C b * F.toPowerSeries ^ m := by
    let h := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
    dsimp [φ]
    rw [PowerSeries.subst_add h, PowerSeries.subst_mul h, PowerSeries.subst_C,
      PowerSeries.subst_pow h, PowerSeries.subst_X h]
  have harg : (fun s : Fin 2 => PowerSeries.subst (X s) φ) = A := by
    funext s
    simp [φ, A, PowerSeries.subst_add, PowerSeries.subst_mul, PowerSeries.subst_pow,
      PowerSeries.subst_X, PowerSeries.HasSubst.X]
  change PowerSeries.subst F.toPowerSeries φ =
    G.toPowerSeries.subst (fun s : Fin 2 => PowerSeries.subst (X s) φ) at hiso
  rw [hfsub, harg] at hiso
  have h := congrArg (coeff d) hiso
  rw [hsub, map_add, coeff_C_mul] at h
  have hF : (2 : ℕ∞) ≤ (F.toPowerSeries - L).order := by
    rw [series_eq_mixed F]
    exact le_order_series_sub_additive _ 2 (fun _ _ hh => by omega)
  have hpower : (F.toPowerSeries ^ m).coeff d = (L ^ m).coeff d := by
    apply coeff_eq_of_lt_order_sub
    apply lt_of_lt_of_le _ (le_order_pow_difference (shift := 1) F.zero_constantCoeff
      (by simp [L]) (by exact hF) m)
    rw [hd]
    exact_mod_cast (by omega : u + v + 2 < m + 1)
  rw [hpower, coeff_binary_add_pow] at h
  change mixedCoeff F (u, v) + b * (if u + 1 + (v + 1) = m then (m.choose (u + 1) : R)
    else 0) = mixedCoeff G (u, v) at h
  rw [show u + 1 + (v + 1) = u + v + 2 by omega] at h
  exact h.symm.trans (by split_ifs <;> simp)

end Independence

section Evaluation

open MvPolynomial

private abbrev RationalPolynomials := MvPolynomial ℕ ℚ

private noncomputable def candidateValue (t : ℕ → ℕ → ℤ)
    (F : {F : FormalGroup RationalPolynomials // F.IsComm}) (n : ℕ) : RationalPolynomials :=
  letI := F.2
  classify F.1 (Ideal.Quotient.mk relationIdeal (candidate t n))

private theorem candidateValue_eq_sum (t : ℕ → ℕ → ℤ)
    (F : {F : FormalGroup RationalPolynomials // F.IsComm}) (n : ℕ) :
    candidateValue t F n =
      ∑ i ∈ Finset.Icc 1 (n + 1), t n i • mixedCoeff F.1 (i - 1, n + 2 - i - 1) := by
  let := F.2
  unfold candidateValue candidate
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Ideal.Quotient.mk relationIdeal (X (i - 1, n + 2 - i - 1)) =
    generator (i - 1, n + 2 - i - 1) from rfl, classify_generator]

private theorem realize_prefix (q t : ℕ → ℕ → ℤ) (g : ℕ → ℤ)
    (hg : ∀ n, g n ≠ 0)
    (hq : ∀ n i, 0 < i → i < n + 2 → ((n + 2).choose i : ℤ) = g n * q n i)
    (ht : ∀ n, (∑ i ∈ Finset.Icc 1 (n + 1), q n i * t n i) = 1)
    (N : ℕ) :
    ∃ F : {F : FormalGroup RationalPolynomials // F.IsComm},
      ∀ i < N, candidateValue t F i = X i := by
  induction N with
  | zero => exact ⟨⟨FormalGroup.𝔾ₐ, inferInstance⟩, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    let := F.2
    let γ : RationalPolynomials := algebraMap ℚ _ ((g n : ℚ)⁻¹)
    let b := (X n - candidateValue t F n) * γ
    obtain ⟨G, hG, hchange⟩ := change_coordinate_coeff F.1 (n + 2) (by omega) b
    let G' := (⟨G, hG⟩ : {F : FormalGroup RationalPolynomials // F.IsComm})
    refine ⟨G', fun j hj => ?_⟩
    by_cases hj' : j < n
    · rw [← hF j hj', candidateValue_eq_sum, candidateValue_eq_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hm := Finset.mem_Icc.mp hi
      have he : i - 1 + (j + 2 - i - 1) + 2 = j + 2 := by omega
      rw [hchange _ _ (by omega), ite_eq_right (by omega), add_zero]
    · have hje : j = n := by omega
      subst j
      have hcast (i : ℕ) (hi : i ∈ Finset.Icc 1 (n + 1)) :
          ((n + 2).choose i : RationalPolynomials) =
            (g n : RationalPolynomials) * (q n i : RationalPolynomials) := by
        have hm := Finset.mem_Icc.mp hi
        simpa only [map_natCast, map_mul, Int.coe_castRingHom] using
          congrArg (Int.castRingHom RationalPolynomials) (hq n i (by omega) (by omega))
      have hsum : (∑ i ∈ Finset.Icc 1 (n + 1),
          (q n i : RationalPolynomials) * (t n i : RationalPolynomials)) = 1 := by
        simpa only [map_sum, map_mul, map_one, Int.coe_castRingHom] using
          congrArg (Int.castRingHom RationalPolynomials) (ht n)
      have hv : candidateValue t G' n = candidateValue t F n + b * (g n : RationalPolynomials) := by
        rw [candidateValue_eq_sum, candidateValue_eq_sum]
        rw [← mul_one (b * (g n : RationalPolynomials)), ← hsum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hm := Finset.mem_Icc.mp hi
        have he : i - 1 + (n + 2 - i - 1) + 2 = n + 2 := by omega
        rw [hchange _ _ he.le, ite_eq_left he, Nat.sub_add_cancel hm.1, hcast i hi]
        simp only [zsmul_eq_mul]
        ring
      have hg' : (g n : ℚ) ≠ 0 := by exact_mod_cast hg n
      have hγ : γ * (g n : RationalPolynomials) = 1 := by
        change algebraMap ℚ RationalPolynomials ((g n : ℚ)⁻¹) * (g n : RationalPolynomials) = 1
        rw [← map_intCast (algebraMap ℚ RationalPolynomials), ← map_mul, inv_mul_cancel₀ hg',
          map_one]
      rw [hv]
      dsimp only [b]
      rw [mul_assoc, hγ, mul_one, add_sub_cancel]

private theorem candidate_injective (q t : ℕ → ℕ → ℤ) (g : ℕ → ℤ)
    (hg : ∀ n, g n ≠ 0)
    (hq : ∀ n i, 0 < i → i < n + 2 → ((n + 2).choose i : ℤ) = g n * q n i)
    (ht : ∀ n, (∑ i ∈ Finset.Icc 1 (n + 1), q n i * t n i) = 1) :
    Function.Injective ((Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval (candidate t))) := by
  classical
  let f := (Ideal.Quotient.mkₐ ℤ relationIdeal).comp (aeval (candidate t))
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  obtain ⟨F, hF⟩ := realize_prefix q t g hg hq ht (p.vars.sup id + 1)
  let := F.2
  let ψ := (classify F.1).comp f.toRingHom
  have he : ψ = eval₂Hom (Int.castRingHom RationalPolynomials) (candidateValue t F) := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    simp [ψ, f, candidateValue]
  have he' : eval₂Hom (Int.castRingHom RationalPolynomials) X =
      (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ℕ ℤ →+* RationalPolynomials) := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    simp
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [map_zero, ← he']
  calc
    eval₂Hom (Int.castRingHom RationalPolynomials) X p = ψ p := by
      rw [he]
      apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
      intro i hi _
      exact (hF i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))).symm
    _ = 0 := by change classify F.1 (f p) = 0; rw [hp, map_zero]

end Evaluation

end Helpers

/-- There exists an integral algebra equivalence from the polynomial ring with one variable
of each weight `1, 2, …` to the Lazard ring. For every `k`, it maps the homogeneous polynomials
of weight `k` onto `weightPiece k`: a polynomial has weight `k` exactly when its image belongs
to that piece. Variable `n` has weight `n + 1`; the equivalence need not be canonical. -/
public theorem gradedPolynomiality :
  ∃ e : MvPolynomial ℕ ℤ ≃ₐ[ℤ] Ring,
    ∀ (k : ℕ) (p : MvPolynomial ℕ ℤ),
      MvPolynomial.IsWeightedHomogeneous (fun n : ℕ => n + 1) p k ↔ e p ∈ weightPiece k
    := by
  classical
  choose q t g hg hq ht using fun n : ℕ => exists_primitive_binomialCocycle (n + 2) (by omega)
  have ht' n : (∑ i ∈ Finset.Icc 1 (n + 1), q n i * t n i) = 1 := by
    simpa only [show n + 2 - 1 = n + 1 by omega] using ht n
  exact graded_of_bijective_aeval (candidate t) (candidate_homogeneous t)
    ⟨candidate_injective q t g hg hq ht',
      candidate_surjective q t (fun n => primitive_binomialCocycle (hg n) (hq n)) ht'⟩

end LazardRing
