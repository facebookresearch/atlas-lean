/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WittVector_existsUnique_mvPowerSeries_coeff_single_eq_and_C_mul_add_
pow_card_eq_subst.lean`
and
`P2M/Sol/S_WittVector_existsUnique_mvPowerSeries_coeff_single_eq_and_C_mul_add_
pow_card_eq_subst.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Identities

import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.WittVector.Complete

@[expose] public section

open MvPowerSeries

universe u v

noncomputable section

namespace MvFormalGroup

variable {R : Type*} [CommRing R] {τ : Type*}

theorem coeff_pow_congr {c c' : MvPowerSeries τ R} {n : ℕ}
    (h : ∀ e : τ →₀ ℕ, e.degree ≤ n → coeff e c = coeff e c') {k : ℕ}
    {d : τ →₀ ℕ} (hd : d.degree ≤ n) :
    coeff d (c ^ k) = coeff d (c' ^ k) := by
  classical
  induction k generalizing d with
  | zero => rfl
  | succ k IH =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.1.degree ≤ n := by
      refine le_trans ?_ hd
      rw [← hp, map_add]
      exact Nat.le_add_right _ _
    have h2 : p.2.degree ≤ n := by
      refine le_trans ?_ hd
      rw [← hp, map_add]
      exact Nat.le_add_left _ _
    rw [IH h1, h p.2 h2]

theorem coeff_pow_eq_zero_of_degree_lt {c : MvPowerSeries τ R}
    (hc : c.constantCoeff = 0) {l : ℕ} {d : τ →₀ ℕ} (hd : d.degree < l) :
    coeff d (c ^ l) = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd)
    (le_order_pow_of_constantCoeff_eq_zero l hc))

theorem coeff_finsuppProd_pow_eq_zero_of_degree_lt {σ' : Type*}
    {c : σ' → MvPowerSeries τ R} (hc : ∀ j, (c j).constantCoeff = 0)
    {m : σ' →₀ ℕ} {d : τ →₀ ℕ} (hd : d.degree < m.degree) :
    coeff d (m.prod fun j l => c j ^ l) = 0 := by
  have hm : (m.degree : ℕ∞) ≤ (∏ j ∈ m.support, c j ^ m j).order := by
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact (Finset.sum_le_sum fun j _ => le_order_pow_of_constantCoeff_eq_zero (m j) (hc j)).trans
      (le_order_prod (fun j => c j ^ m j) m.support)
  rw [Finsupp.prod]
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hm)




theorem coeff_mul_congr_right {u c c' : MvPowerSeries τ R} {K r : ℕ}
    (hu : ∀ e : τ →₀ ℕ, e.degree < r → coeff e u = 0)
    (hcc : ∀ e : τ →₀ ℕ, e.degree ≤ K → coeff e c = coeff e c')
    {d : τ →₀ ℕ} (hd : d.degree ≤ K + r) :
    coeff d (u * c) = coeff d (u * c') := by
  have hur : (r : ℕ∞) ≤ u.order := nat_le_order hu
  have hcK : ((K + 1 : ℕ) : ℕ∞) ≤ (c - c').order :=
    nat_le_order fun e he => by rw [map_sub, hcc e (by omega), sub_self]
  refine coeff_eq_of_lt_order_sub ?_
  rw [← mul_sub]
  refine lt_of_lt_of_le ?_ ((add_le_add hur hcK).trans le_order_mul)
  exact_mod_cast (by omega : d.degree < r + (K + 1))

/-- Let `1 ≤ N`. If, for every `i ∈ s`, `a i` and `b i` have zero constant coefficient and agree
in all degrees `< N`, then `∏ i ∈ s, a i` and `∏ i ∈ s, b i` agree in every degree `d` with
`d.degree ≤ N + #s - 2`. -/
private theorem coeff_prod_congr {ι : Type*} {a b : ι → MvPowerSeries τ R} {s : Finset ι}
    {N : ℕ} (hN : 1 ≤ N)
    (ha : ∀ i ∈ s, (a i).constantCoeff = 0) (hb : ∀ i ∈ s, (b i).constantCoeff = 0)
    (hab : ∀ i ∈ s, ∀ e : τ →₀ ℕ, e.degree < N → coeff e (a i) = coeff e (b i))
    {d : τ →₀ ℕ} (hd : d.degree ≤ N + s.card - 2) :
    coeff d (∏ i ∈ s, a i) = coeff d (∏ i ∈ s, b i) := by
  have hord := add_nsmul_le_order_prod_sub_prod (n := N) (k := 1)
    (fun i hi => one_le_order_iff_constCoeff_eq_zero.mpr (ha i hi))
    (fun i hi => one_le_order_iff_constCoeff_eq_zero.mpr (hb i hi))
    (fun i hi => nat_le_order fun e he => by rw [map_sub, hab i hi e he, sub_self])
  refine coeff_eq_of_lt_order_sub (lt_of_lt_of_le ?_ hord)
  rw [nsmul_one]
  exact_mod_cast (by omega : d.degree < N + (s.card - 1))

theorem coeff_pow_sub_congr {c c' : MvPowerSeries τ R} {N : ℕ} (hN : 1 ≤ N)
    (hc : c.constantCoeff = 0) (hc' : c'.constantCoeff = 0)
    (hcc : ∀ e : τ →₀ ℕ, e.degree < N → coeff e c = coeff e c') {l : ℕ}
    {d : τ →₀ ℕ} (hd : d.degree ≤ N + l - 2) :
    coeff d (c ^ l) = coeff d (c' ^ l) := by
  have h := coeff_prod_congr (s := Finset.range l) (a := fun _ => c) (b := fun _ => c') hN
    (fun _ _ => hc) (fun _ _ => hc') (fun _ _ => hcc) (d := d) (by rwa [Finset.card_range])
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at h

theorem coeff_finsuppProd_pow_sub_congr {σ' : Type*} {c c' : σ' → MvPowerSeries τ R}
    {N : ℕ} (hN : 1 ≤ N)
    (hc : ∀ j, (c j).constantCoeff = 0) (hc' : ∀ j, (c' j).constantCoeff = 0)
    (hcc : ∀ j, ∀ e : τ →₀ ℕ, e.degree < N → coeff e (c j) = coeff e (c' j))
    {m : σ' →₀ ℕ} {d : τ →₀ ℕ} (hd : d.degree ≤ N + m.degree - 2) :
    coeff d (m.prod fun j l => c j ^ l) = coeff d (m.prod fun j l => c' j ^ l) := by
  have h := coeff_prod_congr (s := m.support.sigma fun j => Finset.range (m j))
    (a := fun x => c x.1) (b := fun x => c' x.1) hN (fun x _ => hc x.1) (fun x _ => hc' x.1)
    (fun x _ => hcc x.1) (d := d)
    (by simpa only [Finset.card_sigma, Finset.card_range, ← Finsupp.degree_apply] using hd)
  simpa only [Finsupp.prod, Finset.prod_sigma, Finset.prod_const, Finset.card_range] using h

end MvFormalGroup

namespace LubinTateAux

section LubinTate

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [CharP k p]

private theorem two_le_card : 2 ≤ Fintype.card k := Fintype.one_lt_card

omit [Fintype k] in
private theorem constantCoeff_natCast_p : WittVector.constantCoeff (p : WittVector p k) = 0 := by
  rw [WittVector.constantCoeff_apply, WittVector.coeff_p_zero]

omit [Fintype k] in
private theorem isUnit_one_sub_pow (r : ℕ) : IsUnit (1 - (p : WittVector p k) ^ (r + 1)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, map_pow, constantCoeff_natCast_p,
    zero_pow (Nat.succ_ne_zero r), sub_zero]
  exact one_ne_zero

variable (p k)

private def fvec (τ : Type*) : τ → MvPowerSeries τ (WittVector p k) :=
  fun s => C (p : WittVector p k) * X s + X s ^ Fintype.card k

private def Comm {τ : Type*} (φ : MvPowerSeries τ (WittVector p k)) : Prop :=
  C (p : WittVector p k) * φ + φ ^ Fintype.card k = subst (fvec p k τ) φ

private def defect {τ : Type*} (θ : MvPowerSeries τ (WittVector p k)) : MvPowerSeries τ
  (WittVector p k) :=
  C (p : WittVector p k) * θ + θ ^ Fintype.card k - subst (fvec p k τ) θ

variable {p k}

section Leading

variable {τ : Type*}
omit [CharP k p]

private theorem constantCoeff_fvec (s : τ) : constantCoeff (fvec p k τ s) = 0 := by
  simp only [fvec, map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, map_pow,
    zero_pow Fintype.card_ne_zero, add_zero]

private theorem hasSubst_fvec [Finite τ] : HasSubst (fvec p k τ) :=
  hasSubst_of_constantCoeff_zero constantCoeff_fvec

omit [Fintype k] in
private theorem finsuppProd_C_mul_X_pow (m : τ →₀ ℕ) :
    (m.prod fun s e => (C (p : WittVector p k) * (X s : MvPowerSeries τ (WittVector p k))) ^ e)
      = C ((p : WittVector p k) ^ m.degree) * monomial m 1 := by
  have h : (fun s e => (C (p : WittVector p k) * (X s : MvPowerSeries τ (WittVector p k))) ^ e)
      = fun s e => C ((p : WittVector p k) ^ e) * X s ^ e := by
    funext s e
    rw [mul_pow, map_pow]
  rw [h, Finsupp.prod_mul, ← monomial_one_eq, ← map_finsuppProd]
  congr 2
  rw [Finsupp.degree_apply, Finsupp.prod, Finset.prod_pow_eq_pow_sum]

private theorem coeff_finsuppProd_fvec_pow [DecidableEq τ] {d m : τ →₀ ℕ}
    (hdm : d.degree = m.degree) :
    coeff d (m.prod fun s e => (fvec p k τ s) ^ e)
      = if d = m then (p : WittVector p k) ^ m.degree else 0 := by
  have hcc : ∀ s, ∀ e : τ →₀ ℕ, e.degree < 2 →
      coeff e (fvec p k τ s) = coeff e (C (p : WittVector p k) * X s) := by
    intro s e he
    rw [fvec, map_add, add_eq_left]
    exact MvFormalGroup.coeff_pow_eq_zero_of_degree_lt (constantCoeff_X s)
      (he.trans_le two_le_card)
  have key := MvFormalGroup.coeff_finsuppProd_pow_sub_congr (N := 2) (by norm_num)
    (c := fvec p k τ) (c' := fun s => C (p : WittVector p k) * X s)
    constantCoeff_fvec (fun s => by rw [map_mul, constantCoeff_X, mul_zero]) hcc
    (m := m) (d := d) (by omega)
  rw [key, finsuppProd_C_mul_X_pow, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

variable [hτ : Finite τ]

private theorem coeff_subst_fvec {θ : MvPowerSeries τ (WittVector p k)} {n : ℕ}
    (hθ : ∀ e : τ →₀ ℕ, e.degree < n → coeff e θ = 0) {d : τ →₀ ℕ} (hd : d.degree ≤ n) :
    coeff d (subst (fvec p k τ) θ) = (p : WittVector p k) ^ d.degree * coeff d θ := by
  classical
  rw [coeff_subst hasSubst_fvec, finsum_eq_single _ d]
  · rw [coeff_finsuppProd_fvec_pow rfl, ite_eq_left rfl, smul_eq_mul, mul_comm]
  · intro m hm
    rcases lt_trichotomy m.degree d.degree with hlt | heq | hgt
    · rw [hθ m (by omega), zero_smul]
    · rw [coeff_finsuppProd_fvec_pow heq.symm, ite_eq_right (Ne.symm hm), smul_zero]
    · rw [MvFormalGroup.coeff_finsuppProd_pow_eq_zero_of_degree_lt constantCoeff_fvec hgt,
        smul_zero]

/-- Let `p` be prime and `k` a finite field. If two series over the `p`-typical Witt vectors
of `k` in finitely many variables have zero constant terms and agree below degree `n + 2`,
then at each index of degree at most `n + 2` the difference of their defect coefficients is
`p * (1 - p ^ (n + 1))` times the difference of their coefficients. -/
private theorem coeff_defect_sub {φ ψ : MvPowerSeries τ (WittVector p k)} {n : ℕ}
    (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0)
    (h : ∀ e : τ →₀ ℕ, e.degree < n + 2 → coeff e φ = coeff e ψ)
    {d : τ →₀ ℕ} (hd : d.degree ≤ n + 2) :
    coeff d (defect p k φ) - coeff d (defect p k ψ) =
      (p : WittVector p k) * (1 - (p : WittVector p k) ^ (n + 1)) * (coeff d φ - coeff d ψ) := by
  have hδ : ∀ e : τ →₀ ℕ, e.degree < n + 2 → coeff e (φ - ψ) = 0 :=
    fun e he => by rw [map_sub, h e he, sub_self]
  have hpow := MvFormalGroup.coeff_pow_sub_congr (N := n + 2) (l := Fintype.card k)
    (d := d) (by omega) hφ hψ h (by have := two_le_card (k := k); omega)
  simp only [defect, map_sub, map_add, coeff_C_mul, hpow]
  rw [sub_sub_sub_comm, add_sub_add_right_eq_sub, ← map_sub, ← subst_sub hasSubst_fvec,
    coeff_subst_fvec hδ hd, map_sub]
  rcases hd.lt_or_eq with hlt | heq
  · simp [h d hlt]
  · rw [heq]
    ring

end Leading

section Divisible

variable {τ : Type*}

private theorem pow_card_eq_subst_X_pow (g : MvPowerSeries τ k) :
    g ^ Fintype.card k = subst (fun s : τ => (X s : MvPowerSeries τ k) ^ Fintype.card k) g := by
  rw [← FiniteField.MvPowerSeries.expand_card g]
  unfold MvPowerSeries.expand
  rw [substAlgHom_apply]

private theorem map_defect_eq_zero [Finite τ] (θ : MvPowerSeries τ (WittVector p k)) :
    MvPowerSeries.map (WittVector.constantCoeff : WittVector p k →+* k) (defect p k θ) = 0 := by
  have hf : HasSubst (fvec p k τ) := hasSubst_fvec
  rw [defect, map_sub, map_add, map_mul, map_pow, map_C, constantCoeff_natCast_p, map_zero,
    zero_mul, zero_add, map_subst hf, sub_eq_zero]
  have hfam : (fun s => MvPowerSeries.map (WittVector.constantCoeff : WittVector p k →+* k)
      (fvec p k τ s)) = fun s : τ => (X s : MvPowerSeries τ k) ^ Fintype.card k := by
    funext s
    simp only [fvec, map_add, map_mul, map_C, constantCoeff_natCast_p, map_zero, zero_mul,
      zero_add, map_pow, map_X]
  rw [hfam]
  exact pow_card_eq_subst_X_pow _

private theorem exists_coeff_defect_eq_mul [Finite τ] (θ : MvPowerSeries τ (WittVector p k))
    (e : τ →₀ ℕ) : ∃ y : WittVector p k, coeff e (defect p k θ) = (p : WittVector p k) * y := by
  rw [← dvd_def, ← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  rw [← WittVector.constantCoeff_apply, ← MvPowerSeries.coeff_map, map_defect_eq_zero, map_zero]

end Divisible

section Unique

variable {τ : Type*}

private theorem eq_zero_or_single_of_degree_le_one {d : τ →₀ ℕ} (hd : d.degree ≤ 1) :
    d = 0 ∨ ∃ s, d = Finsupp.single s 1 := by
  rcases Nat.lt_or_ge d.degree 1 with h0 | h1
  · left
    exact (Finsupp.degree_eq_zero_iff d).mp (by omega)
  · right
    have hdeg : d.degree = 1 := le_antisymm hd h1
    have hmem : d ∈ {d' : τ →₀ ℕ | d'.degree = 1} := hdeg
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩

private theorem eq_of_comm [hτ : Finite τ] {φ ψ : MvPowerSeries τ (WittVector p k)}
    (hφ0 : constantCoeff φ = 0) (hψ0 : constantCoeff ψ = 0)
    (h1 : ∀ s, coeff (Finsupp.single s 1) φ = coeff (Finsupp.single s 1) ψ)
    (hφ : Comm p k φ) (hψ : Comm p k ψ) : φ = ψ := by
  suffices key : ∀ n : ℕ, ∀ d : τ →₀ ℕ, d.degree ≤ n + 1 → coeff d φ = coeff d ψ from
    MvPowerSeries.ext fun d => key d.degree d (Nat.le_succ _)
  intro n
  induction n with
  | zero =>
    intro d hd
    rcases eq_zero_or_single_of_degree_le_one hd with rfl | ⟨s, rfl⟩
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hφ0, hψ0]
    · exact h1 s
  | succ n IH =>
    intro d hd
    have h := coeff_defect_sub (n := n) hφ0 hψ0 (fun e he => IH e (by omega)) hd
    have hφ' : defect p k φ = 0 := sub_eq_zero.mpr hφ
    have hψ' : defect p k ψ = 0 := sub_eq_zero.mpr hψ
    rw [hφ', hψ', sub_self, eq_comm, mul_eq_zero_iff_left
      (mul_ne_zero (WittVector.p_ne_zero p k) (isUnit_one_sub_pow n).ne_zero), sub_eq_zero] at h
    exact h

end Unique

section Exists

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

open scoped Classical in
private def pdiv (x : WittVector p k) : WittVector p k :=
  if h : ∃ y : WittVector p k, x = (p : WittVector p k) * y then h.choose else 0

omit [Fintype k] [CharP k p] in
private theorem pdiv_spec {x : WittVector p k} (h : ∃ y : WittVector p k, x = (p : WittVector p k)
  * y) :
    x = (p : WittVector p k) * pdiv x := by
  rw [pdiv, dite_eq_left h]
  exact h.choose_spec

private def corr (θ : MvPowerSeries τ (WittVector p k)) (n : ℕ) : MvPowerSeries τ (WittVector p k)
  :=
  fun d => if d.degree = n + 2 then
    -(((isUnit_one_sub_pow (p := p) (k := k) n).unit⁻¹ : (WittVector p k)ˣ) : WittVector p k)
      * pdiv (coeff d (defect p k θ)) else 0

omit [Fintype τ] [DecidableEq τ] in
private theorem coeff_corr (θ : MvPowerSeries τ (WittVector p k)) (n : ℕ) (d : τ →₀ ℕ) :
    coeff d (corr θ n) = if d.degree = n + 2 then
      -(((isUnit_one_sub_pow (p := p) (k := k) n).unit⁻¹ : (WittVector p k)ˣ) : WittVector p k)
        * pdiv (coeff d (defect p k θ)) else 0 := rfl

omit [Fintype τ] [DecidableEq τ] in
private theorem coeff_corr_of_ne {θ : MvPowerSeries τ (WittVector p k)} {n : ℕ} {d : τ →₀ ℕ}
    (hd : d.degree ≠ n + 2) : coeff d (corr θ n) = 0 := by
  rw [coeff_corr, ite_eq_right hd]

private def approx (c : τ → WittVector p k) : ℕ → MvPowerSeries τ (WittVector p k)
  | 0 => ∑ s, C (c s) * X s
  | n + 1 => approx c n + corr (approx c n) n

omit [DecidableEq τ] in
private theorem approx_succ (c : τ → WittVector p k) (n : ℕ) :
    approx c (n + 1) = approx c n + corr (approx c n) n := rfl

private theorem coeff_approx_zero (c : τ → WittVector p k) (d : τ →₀ ℕ) :
    coeff d (approx c 0) = ∑ s, if d = Finsupp.single s 1 then c s else 0 := by
  show coeff d (∑ s, C (c s) * X s) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

private theorem coeff_approx_zero_of_degree_ne_one (c : τ → WittVector p k) {d : τ →₀ ℕ}
    (hd : d.degree ≠ 1) : coeff d (approx c 0) = 0 := by
  rw [coeff_approx_zero]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ite_eq_right]
  rintro rfl
  exact hd (Finsupp.degree_single s 1)

private theorem coeff_single_approx_zero (c : τ → WittVector p k) (t : τ) :
    coeff (Finsupp.single t 1) (approx c 0) = c t := by
  rw [coeff_approx_zero, Finset.sum_eq_single t]
  · rw [ite_eq_left rfl]
  · intro s _ hst
    rw [ite_eq_right]
    intro h
    exact hst (Finsupp.single_left_injective one_ne_zero h).symm
  · intro h
    exact absurd (Finset.mem_univ t) h

omit [DecidableEq τ] in
private theorem coeff_approx_of_le (c : τ → WittVector p k) {n m : ℕ} (hnm : n ≤ m) {d : τ →₀ ℕ}
    (hd : d.degree ≤ n + 1) : coeff d (approx c m) = coeff d (approx c n) := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm IH => rw [approx_succ, map_add, coeff_corr_of_ne (by omega), add_zero, IH]

private theorem constantCoeff_approx (c : τ → WittVector p k) (n : ℕ) : constantCoeff (approx c n)
  = 0 := by
  have h0 : ((0 : τ →₀ ℕ)).degree = 0 := (Finsupp.degree_eq_zero_iff (0 : τ →₀ ℕ)).mpr rfl
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_approx_of_le c (Nat.zero_le n) (by omega),
    coeff_approx_zero_of_degree_ne_one c (by omega)]

private theorem coeff_single_approx (c : τ → WittVector p k) (n : ℕ) (t : τ) :
    coeff (Finsupp.single t 1) (approx c n) = c t := by
  rw [coeff_approx_of_le c (Nat.zero_le n) (by rw [Finsupp.degree_single]),
    coeff_single_approx_zero]

private theorem coeff_defect_approx (c : τ → WittVector p k) (n : ℕ) {e : τ →₀ ℕ}
    (he : e.degree ≤ n + 1) : coeff e (defect p k (approx c n)) = 0 := by
  induction n generalizing e with
  | zero =>

    have hlin0 : ∀ e' : τ →₀ ℕ, e'.degree < 1 → coeff e' (approx c 0) = 0 :=
      fun e' he' => coeff_approx_zero_of_degree_ne_one c (by omega)
    rw [defect, map_sub, map_add, coeff_C_mul, coeff_subst_fvec hlin0 he,
      MvFormalGroup.coeff_pow_eq_zero_of_degree_lt (constantCoeff_approx c 0)
        (by have := two_le_card (k := k); omega), add_zero]
    rcases eq_zero_or_single_of_degree_le_one he with rfl | ⟨s, rfl⟩
    · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_approx, mul_zero, mul_zero, sub_self]
    · rw [Finsupp.degree_single, pow_one, sub_self]
  | succ n IH =>
    have h := coeff_defect_sub (n := n) (constantCoeff_approx c (n + 1))
      (constantCoeff_approx c n) (fun _ hd => coeff_approx_of_le c (Nat.le_succ n) (by omega)) he
    rw [sub_eq_iff_eq_add'.mp h, approx_succ, map_add, add_sub_cancel_left, coeff_corr]
    split_ifs with heq
    · set u := (isUnit_one_sub_pow (p := p) (k := k) n).unit
      have hu : (u : WittVector p k) = 1 - (p : WittVector p k) ^ (n + 1) := rfl
      rw [← hu, mul_assoc, neg_mul, mul_neg, Units.mul_inv_cancel_left, mul_neg, add_neg_eq_zero]
      exact pdiv_spec (exists_coeff_defect_eq_mul (approx c n) e)
    · rw [IH (by omega), mul_zero, add_zero]

private def ltSeries (c : τ → WittVector p k) : MvPowerSeries τ (WittVector p k) :=
  fun d => coeff d (approx c d.degree)

omit [DecidableEq τ] in
private theorem coeff_ltSeries (c : τ → WittVector p k) (d : τ →₀ ℕ) :
    coeff d (ltSeries c) = coeff d (approx c d.degree) := rfl

omit [DecidableEq τ] in
private theorem coeff_ltSeries_of_le (c : τ → WittVector p k) {n : ℕ} {d : τ →₀ ℕ} (hd : d.degree
  ≤ n + 1) :
    coeff d (ltSeries c) = coeff d (approx c n) := by
  rw [coeff_ltSeries]
  rcases le_total d.degree n with h | h
  · exact (coeff_approx_of_le c h (Nat.le_succ _)).symm
  · exact coeff_approx_of_le c h hd

private theorem constantCoeff_ltSeries (c : τ → WittVector p k) :
    constantCoeff (ltSeries c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_ltSeries_of_le c (n := 0) (by simp),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_approx]

private theorem coeff_single_ltSeries (c : τ → WittVector p k) (t : τ) :
    coeff (Finsupp.single t 1) (ltSeries c) = c t := by
  rw [coeff_ltSeries_of_le c (n := 0) (by rw [Finsupp.degree_single]), coeff_single_approx]

private theorem comm_ltSeries (c : τ → WittVector p k) : Comm p k (ltSeries c) := by
  unfold Comm
  rw [← sub_eq_zero]
  change defect p k (ltSeries c) = 0
  refine MvPowerSeries.ext fun d => ?_
  have h := coeff_defect_sub (n := d.degree) (constantCoeff_ltSeries c)
    (constantCoeff_approx c d.degree) (fun _ he => coeff_ltSeries_of_le c (by omega))
    (d := d) (by omega)
  rw [map_zero, sub_eq_iff_eq_add'.mp h, coeff_ltSeries, sub_self, mul_zero, add_zero]
  exact coeff_defect_approx c d.degree (Nat.le_succ _)

end Exists


end LubinTate

end LubinTateAux

/-- For a finite field `k` of cardinality `q` and characteristic `p`, and
prescribed linear coefficients `c s ∈ W(k)`, there is a unique multivariate
power series `φ` over the Witt vectors `W(k)` with zero constant term and
linear coefficients `c` satisfying `p • φ + φ ^ q = φ(pX + X ^ q)` in the
sense of substitution. This is the Lubin–Tate type fixed-point equation for
the series. -/
public theorem WittVector.existsUnique_mvPowerSeries_coeff_single_eq_and_C_mul_add_pow_card_eq_subst
    (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Fintype k] [CharP k p]
    (τ : Type v) [Finite τ] (c : τ → WittVector p k) :
    ∃! φ : MvPowerSeries τ (WittVector p k),
      MvPowerSeries.constantCoeff φ = 0 ∧
      (∀ s, MvPowerSeries.coeff (Finsupp.single s 1) φ = c s) ∧
      MvPowerSeries.C (p : WittVector p k) * φ + φ ^ Fintype.card k =
        MvPowerSeries.subst
          (fun s => MvPowerSeries.C (p : WittVector p k) * MvPowerSeries.X s +
            MvPowerSeries.X s ^ Fintype.card k) φ := by
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  refine ⟨LubinTateAux.ltSeries c, ⟨LubinTateAux.constantCoeff_ltSeries c,
    LubinTateAux.coeff_single_ltSeries c, LubinTateAux.comm_ltSeries c⟩, ?_⟩
  rintro ψ ⟨hψ0, hψ1, hψ⟩
  exact LubinTateAux.eq_of_comm hψ0 (LubinTateAux.constantCoeff_ltSeries c)
    (fun s => by rw [hψ1, LubinTateAux.coeff_single_ltSeries]) hψ
    (LubinTateAux.comm_ltSeries c)

