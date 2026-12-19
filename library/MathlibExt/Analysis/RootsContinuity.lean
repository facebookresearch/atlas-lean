/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Continuity of polynomial roots

This module proves `MathlibExt.Analysis.RootsContinuityWanted.exists_pos_delta_roots_disc_card`.
-/

@[expose] public section

namespace MathlibExt.Analysis.RootsContinuityWanted

section Helpers

open Polynomial

private lemma coeff_control {E : Type*} [PseudoMetricSpace E] (f : Polynomial ℂ) (n : ℕ)
    (F : (Fin (n + 1) → ℂ) → E) (hF : ContinuousAt F (fun i => f.coeff i))
    (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ g : Polynomial ℂ,
      (∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < d) →
      dist (F (fun i => g.coeff i)) (F (fun i => f.coeff i)) < r := by
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp hF r hr
  refine ⟨d, hd, fun g hg => h ?_⟩
  exact (dist_pi_lt_iff hd).mpr fun i => by
    simpa only [dist_eq_norm] using hg i (Nat.le_of_lt_succ i.isLt)

private lemma eval_vec (p : Polynomial ℂ) (n : ℕ) (hp : p.natDegree = n) (a : ℂ) :
    (∑ i : Fin (n + 1), p.coeff i * a ^ (i : ℕ)) = p.eval a := by
  rw [p.eval_eq_sum_range, hp]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * a ^ i) (n + 1)

private lemma nearby_root (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n)
    (a : ℂ) (ha : f.IsRoot a) (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ g : Polynomial ℂ, g.Monic → g.natDegree = n →
      (∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < d) →
      ∃ b ∈ g.roots, ‖b - a‖ < r := by
  classical
  let F : (Fin (n + 1) → ℂ) → ℂ := fun v => ∑ i, v i * a ^ (i : ℕ)
  have hF : Continuous F := by
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨d, hd, h⟩ := coeff_control f n F hF.continuousAt (r ^ n) (pow_pos hr n)
  refine ⟨d, hd, fun g hgm hgn hg => ?_⟩
  have hev : ‖g.eval a‖ < r ^ n := by
    have := h g hg
    simpa only [F, eval_vec g n hgn a, eval_vec f n hf a, ha.eq_zero,
      dist_eq_norm, sub_zero] using this
  by_contra! hb
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => r)
    (fun b => ‖a - b‖) (fun _ _ => hr.le)
    (fun b hbr => by simpa only [norm_sub_rev] using hb b hbr)
  have heq : (g.roots.map fun b => ‖a - b‖).prod = ‖g.eval a‖ := by
    rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hgm]
    exact (g.roots.norm_prod_map (fun b => a - b)).symm
  have hcard : g.roots.card = n := (IsAlgClosed.card_roots_eq_natDegree (p := g)).trans hgn
  simp only [Multiset.map_const', Multiset.prod_replicate, hcard, heq] at hprod
  exact not_le_of_gt hev hprod

private lemma quotient_control (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n)
    (a : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ g : Polynomial ℂ, g.natDegree = n →
      (∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < d) →
      ∀ b : ℂ, ‖b - a‖ < d →
      ∀ i ≤ n, ‖(g /ₘ (X - C b)).coeff i - (f /ₘ (X - C a)).coeff i‖ < r := by
  classical
  let F : ((Fin (n + 1) → ℂ) × ℂ) → (Fin (n + 1) → ℂ) := fun v i =>
    ∑ j ∈ Finset.Icc ((i : ℕ) + 1) n, v.2 ^ (j - ((i : ℕ) + 1)) *
      v.1 ⟨j % (n + 1), Nat.mod_lt _ (by omega)⟩
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j hj
    exact (continuous_snd.pow _).mul ((continuous_apply _).comp continuous_fst)
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp hF.continuousAt r hr
  refine ⟨d, hd, fun g hgn hg b hb i hi => ?_⟩
  have hv : dist ((fun j : Fin (n + 1) => g.coeff j), b)
      ((fun j : Fin (n + 1) => f.coeff j), a) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hd).mpr (fun j => by
      simpa only [dist_eq_norm] using hg j (Nat.le_of_lt_succ j.isLt)), by
      simpa only [dist_eq_norm] using hb⟩
  have hout := (dist_pi_lt_iff hr).mp (h hv) ⟨i, by omega⟩
  have heval (p : Polynomial ℂ) (hpn : p.natDegree = n) (c : ℂ) :
      F ((fun j => p.coeff j), c) ⟨i, by omega⟩ = (p /ₘ (X - C c)).coeff i := by
    rw [coeff_divByMonic_X_sub_C, hpn]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    simp only [Nat.mod_eq_of_lt hjn]
  simpa only [heval g hgn b, heval f hf a, dist_eq_norm] using hout

private lemma quotient_monic (f : Polynomial ℂ) (hf : f.Monic)
    (hn : f.natDegree ≠ 0) (a : ℂ) : (f /ₘ (X - C a)).Monic := by
  rw [Monic, leadingCoeff_divByMonic_X_sub_C f, hf.leadingCoeff]
  intro h
  exact hn (natDegree_eq_of_degree_eq_some h)

private lemma roots_cons (f : Polynomial ℂ) (hf : f.Monic) (a : ℂ) (ha : f.IsRoot a) :
    f.roots = a ::ₘ (f /ₘ (X - C a)).roots := by
  calc
    f.roots = ((X - C a) * (f /ₘ (X - C a))).roots := by
      rw [mul_divByMonic_eq_iff_isRoot.mpr ha]
    _ = a ::ₘ (f /ₘ (X - C a)).roots := by
      rw [roots_mul (by rw [mul_divByMonic_eq_iff_isRoot.mpr ha]; exact hf.ne_zero)]
      simp

private lemma monic_matching (n : ℕ) (f : Polynomial ℂ) (hf : f.Monic)
    (hfn : f.natDegree = n) (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ g : Polynomial ℂ, g.Monic → g.natDegree = n →
      (∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < d) →
      Multiset.Rel (fun a b : ℂ => ‖b - a‖ < r) f.roots g.roots := by
  classical
  induction n generalizing f with
  | zero =>
    refine ⟨1, zero_lt_one, fun g hgm hgn _ => ?_⟩
    rw [hf.natDegree_eq_zero.mp hfn, hgm.natDegree_eq_zero.mp hgn]
    simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := Complex.exists_root (by
      rw [degree_eq_natDegree hf.ne_zero, hfn]
      exact_mod_cast Nat.succ_pos n)
    have hpdeg : (f /ₘ (X - C a)).natDegree = n := by
      rw [natDegree_divByMonic f (monic_X_sub_C a), hfn, natDegree_X_sub_C]
      omega
    obtain ⟨d, hd, h⟩ := ih _ (quotient_monic f hf (by omega) a) hpdeg
    obtain ⟨e, he, hq⟩ := quotient_control f (n + 1) hfn a d hd
    obtain ⟨t, ht, hb⟩ := nearby_root f (n + 1) hfn a ha (min r e) (lt_min hr he)
    refine ⟨min e t, lt_min he ht, fun g hgm hgn hg => ?_⟩
    obtain ⟨b, hbr, hba⟩ := hb g hgm hgn (fun i hi => (hg i hi).trans_le (min_le_right _ _))
    have hbg : g.IsRoot b := isRoot_of_mem_roots hbr
    have hgdeg : (g /ₘ (X - C b)).natDegree = n := by
      rw [natDegree_divByMonic g (monic_X_sub_C b), hgn, natDegree_X_sub_C]
      omega
    rw [roots_cons f hf a ha, roots_cons g hgm b hbg]
    refine Multiset.Rel.cons (r := fun a b : ℂ => ‖b - a‖ < r)
      (hba.trans_le (min_le_left _ _)) ?_
    apply h _ (quotient_monic g hgm (by omega) b) hgdeg
    intro i hi
    exact hq g hgn (fun j hj => (hg j hj).trans_le (min_le_left _ _)) b
      (hba.trans_le (min_le_right _ _)) i (by omega)

private lemma matching (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n)
    (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ g : Polynomial ℂ, g.natDegree = n →
      (∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < d) →
      Multiset.Rel (fun a b : ℂ => ‖b - a‖ < r) f.roots g.roots := by
  classical
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf; omega
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  let p := C f.leadingCoeff⁻¹ * f
  have hpm : p.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hpn : p.natDegree = n := (natDegree_C_mul (inv_ne_zero hlc)).trans hf
  obtain ⟨d, hd, hm⟩ := monic_matching n p hpm hpn r hr
  let F : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) := fun v i =>
    (v ⟨n, by omega⟩)⁻¹ * v i
  have hF : ContinuousAt F (fun i => f.coeff i) := by
    apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply _).continuousAt.inv₀ (by
      simpa only [← hf, coeff_natDegree] using hlc)).mul (continuous_apply i).continuousAt
  obtain ⟨e, he, h⟩ := coeff_control f n F hF d hd
  refine ⟨e, he, fun g hgn hg => ?_⟩
  have hg0 : g ≠ 0 := by intro h; simp [h] at hgn; omega
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hnorm := (dist_pi_lt_iff hd).mp (h g hg)
  have hfc : f.coeff n = f.leadingCoeff := by rw [← hf, coeff_natDegree]
  have hgc : g.coeff n = g.leadingCoeff := by rw [← hgn, coeff_natDegree]
  have hrel := hm (C g.leadingCoeff⁻¹ * g)
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hglc))
    ((natDegree_C_mul (inv_ne_zero hglc)).trans hgn) (by
      intro i hi
      have := hnorm ⟨i, by omega⟩
      simpa only [F, dist_eq_norm, hfc, hgc, coeff_C_mul, p] using this)
  simpa only [p, roots_C_mul _ (inv_ne_zero hlc), roots_C_mul _ (inv_ne_zero hglc)] using hrel

private lemma filter_card_of_matching {s t : Multiset ℂ} {r : ℝ}
    (h : Multiset.Rel (fun a b : ℂ => ‖b - a‖ < r) s t) (z : ℂ)
    (hp : ∀ a ∈ s, ∀ b : ℂ, ‖b - a‖ < r → (‖b - z‖ < r ↔ a = z)) :
    (t.filter fun b => ‖b - z‖ < r).card = s.count z := by
  classical
  induction h with
  | zero => simp
  | @cons a b s t hab _ ih =>
    have heq := hp a (Multiset.mem_cons_self _ _) b hab
    have hi := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
    by_cases haz : a = z
    · have hbz := heq.mpr haz
      simp [hbz, haz, hi]
    · have hbz : ¬ ‖b - z‖ < r := fun hb => haz (heq.mp hb)
      simp [hbz, Ne.symm haz, hi]

end Helpers

open Classical in
/-- Roots of a complex polynomial of degree `n ≥ 1` depend continuously on its coefficients:
for every positive radius `ε` at most half the distance between any two distinct roots, there
is a positive coefficient tolerance `δ` such that every degree-`n` polynomial whose coefficients
of indices `0, …, n` differ by less than `δ` has exactly the original root's multiplicity in
each open disc of radius `ε` about a root of the original polynomial.

The roots are quantified directly through `f.roots`, and their multiplicities are given by
`Polynomial.rootMultiplicity`. The pairwise separation condition is vacuous when there is only
one distinct root. Filtering the multiset `g.roots` preserves multiplicities.

Source: M. B. Nathanson and D. A. Ross, *Continuity of the roots of a polynomial*,
Comm. Algebra 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6 as numbered in
arXiv:2206.13013v3, https://doi.org/10.1080/00927872.2023.2301540. -/
public theorem exists_pos_delta_roots_disc_card
    (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → ε ≤ ‖z - w‖ / 2) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : Polynomial ℂ, g.natDegree = n →
        (∀ i : ℕ, i ≤ n → ‖g.coeff i - f.coeff i‖ < δ) →
        ∀ z ∈ f.roots,
          (g.roots.filter fun w => ‖w - z‖ < ε).card = Polynomial.rootMultiplicity z f
    := by
  obtain ⟨δ, hδ, h⟩ := matching f n hf hn ε hε
  refine ⟨δ, hδ, fun g hgn hg z hz => ?_⟩
  rw [← Polynomial.count_roots]
  apply filter_card_of_matching (h g hgn hg) z
  intro a ha b hba
  constructor
  · intro hbz
    by_contra haz
    have hs := hsep a ha z hz haz
    have ht := norm_sub_le_norm_sub_add_norm_sub a b z
    rw [norm_sub_rev a b] at ht
    linarith
  · intro haz
    simpa only [haz] using hba

end MathlibExt.Analysis.RootsContinuityWanted
