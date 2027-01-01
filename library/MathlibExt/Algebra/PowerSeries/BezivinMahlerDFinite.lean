/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Statement author: @toskua -/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Bézivin's rationality theorem for D-finite Mahler power series

The Mahler equation gives a convergent germ at the origin and continues it meromorphically
up to the unit circle. At ordinary boundary points of the differential equation, a uniform
majorant for the translated Taylor coefficients gives a disk crossing the circle. Backward
propagation under the power map removes the finite exceptional set. The local charts glue
on a collar of the closed disk, and descent along powers continues the germ to the plane.
After clearing the finitely many poles, the Mahler coefficient relation forces polynomiality.
-/

namespace MetaMathlibExt
open Finset

-- Compare the affine coefficient indices of all monomials in the Mahler equation.
private abbrev Idx (d : ℕ) := Σ _ : Fin (d + 1), ℕ

private def terms {d : ℕ} (p : Fin (d + 1) → Polynomial ℂ) : Finset (Idx d) :=
  univ.sigma fun i => (p i).support

private abbrev fac {d : ℕ} (p : Fin (d + 1) → Polynomial ℂ) (a : Idx d) :=
  (p a.1).coeff a.2

private def degAt {d : ℕ} (k : ℕ) (a : Idx d) (n : ℕ) := k ^ a.1.val * n + a.2

private noncomputable def extract {d : ℕ} (k : ℕ) (a : Idx d) (f : ℕ → ℂ) (N : ℕ) :=
  if a.2 ≤ N ∧ k ^ a.1.val ∣ N - a.2 then f ((N - a.2) / k ^ a.1.val) else 0

private theorem coeff_relation {k d : ℕ} (hk : 0 < k) (p : Fin (d + 1) → Polynomial ℂ)
    (F : PowerSeries ℂ) (h : ∑ i, (p i).toPowerSeries *
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0) (N : ℕ) :
    ∑ a ∈ terms p, fac p a * extract k a (fun n => PowerSeries.coeff n F) N = 0 := by
  classical
  have hexp (i : Fin (d + 1)) :
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F =
      PowerSeries.expand (k ^ i.val) (pow_ne_zero _ (by omega)) F := by
    exact (PowerSeries.expand_apply _ _ F).symm
  have h' := congrArg (PowerSeries.coeff (R := ℂ) N) h
  simp only [map_sum, map_zero, hexp] at h'
  rw [terms, sum_sigma]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h'
  have hc (q : Polynomial ℂ) : (q : PowerSeries ℂ) =
      ∑ r ∈ q.support, PowerSeries.C (q.coeff r) * PowerSeries.X ^ r := by
    refine (congrArg Polynomial.toPowerSeries q.as_sum_support_C_mul_X_pow).trans ?_
    generalize q.support = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [sum_insert ha, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, ih]
  rw [hc, sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_expand]
  apply sum_congr rfl
  intro r _
  simp only [fac, extract]
  split_ifs <;> simp_all

private theorem extract_self {d k : ℕ} (hk : 0 < k) (a : Idx d) (f : ℕ → ℂ) (n : ℕ) :
    extract k a f (degAt k a n) = f n := by
  have hpos : 0 < k ^ a.1.val := pow_pos (by omega) _
  simp [extract, degAt, Nat.mul_div_cancel_left _ hpos]

private theorem extract_cases {d k : ℕ} (a : Idx d) (f : ℕ → ℂ) (N : ℕ) :
    extract k a f N = 0 ∨ ∃ m, degAt k a m = N ∧ extract k a f N = f m := by
  unfold extract
  split_ifs with h
  · exact Or.inr ⟨_, by dsimp [degAt]; rw [Nat.mul_div_cancel' h.2]; omega, rfl⟩
  · exact Or.inl rfl

private def cutoff {d : ℕ} (s : Finset (Idx d)) := s.sup (fun a => a.2) + 1

private theorem persists {d k : ℕ} (s : Finset (Idx d)) {a b : Idx d}
    (hb : b ∈ s) (h : degAt k a (cutoff s) ≤ degAt k b (cutoff s)) :
    k ^ a.1.val ≤ k ^ b.1.val := by
  have hb' : b.2 < cutoff s := Nat.lt_succ_of_le (le_sup (f := fun i : Idx d => i.2) hb)
  by_contra! hgt
  have hh := Nat.mul_le_mul_right (cutoff s) (Nat.succ_le_of_lt hgt)
  rw [Nat.succ_mul] at hh
  unfold degAt at h
  omega

private theorem strict_persists {d k : ℕ} (hk : 2 ≤ k) (s : Finset (Idx d)) {a b : Idx d}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (h : degAt k a (cutoff s) ≤ degAt k b (cutoff s)) (n : ℕ) (hn : cutoff s ≤ n) :
    degAt k a n < degAt k b n := by
  have hab := persists s hb h
  have hlt : degAt k a (cutoff s) < degAt k b (cutoff s) := by
    refine lt_of_le_of_ne h fun he => hne ?_
    have hpow := le_antisymm hab (persists s ha he.ge)
    have hi : a.1 = b.1 := Fin.ext ((pow_right_injective₀ (by omega : 0 < k) (by omega)) hpow)
    have hval : a.2 = b.2 := by unfold degAt at he; rw [hpow] at he; omega
    exact Sigma.ext hi (by simpa using hval)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := Nat.mul_le_mul_right j hab
  simp only [degAt, Nat.mul_add] at hlt ⊢
  omega

private theorem terms_nonempty {d : ℕ} {p : Fin (d + 1) → Polynomial ℂ}
    (hnz : ∃ i, p i ≠ 0) : (terms p).Nonempty := by
  obtain ⟨i, hi⟩ := hnz
  obtain ⟨r, hr⟩ := (Polynomial.support_nonempty.mpr hi)
  exact ⟨⟨i, r⟩, mem_sigma.mpr ⟨mem_univ _, hr⟩⟩

private theorem isolate {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ι} (ht : t ∈ s)
    (c v : ι → ℂ) (h : ∑ i ∈ s, c i * v i = 0) (L : ℝ)
    (hL : ∀ i ∈ s.erase t, ‖v i‖ ≤ L) :
    ‖c t‖ * ‖v t‖ ≤ (∑ i ∈ s.erase t, ‖c i‖) * L := by
  have he := (s.sum_erase_add (fun i => c i * v i) ht).trans h
  have he' := congrArg norm (eq_neg_of_add_eq_zero_right he)
  simp only [norm_mul, norm_neg] at he'
  rw [he', sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hL i hi) (norm_nonneg _))

private theorem entire_mahler_polynomial {k d : ℕ} (hk : 2 ≤ k)
    (F : PowerSeries ℂ) (p : Fin (d + 1) → Polynomial ℂ) (hnz : ∃ i, p i ≠ 0)
    (h : ∑ i, (p i).toPowerSeries *
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0)
    (hent : ∀ R : ℝ, 1 ≤ R → ∃ C, ∀ n, ‖PowerSeries.coeff n F‖ * R ^ n ≤ C) :
    ∃ P : Polynomial ℂ, F = P.toPowerSeries := by
  classical
  let f := fun n => PowerSeries.coeff n F
  let s := terms p
  let B := cutoff s
  obtain ⟨t, ht, htmax⟩ := exists_max_image s (fun a => degAt k a B) (terms_nonempty hnz)
  let A := ‖fac p t‖
  have hA : 0 < A := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp (mem_sigma.mp ht).2)
  let K := ∑ i ∈ s.erase t, ‖fac p i‖
  have hK : 0 ≤ K := sum_nonneg fun _ _ => norm_nonneg _
  let R := K / A + 2
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hK hA.le]
  have hRA : K < R * A := by dsimp [R]; field_simp; linarith
  let S : Set ℝ := {x | ∃ n, B ≤ n ∧ x = ‖f n‖ * R ^ n}
  have hS : S.Nonempty := ⟨_, B, le_rfl, rfl⟩
  obtain ⟨C, hC⟩ := hent R hR
  have hbd : BddAbove S := ⟨C, by rintro _ ⟨n, _, rfl⟩; exact hC n⟩
  let M := sSup S
  have hM (n : ℕ) (hn : B ≤ n) : ‖f n‖ * R ^ n ≤ M := le_csSup hbd ⟨n, hn, rfl⟩
  have hM0 : 0 ≤ M := (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)).trans (hM B le_rfl)
  have hRp : 0 < R := by linarith
  have himp : M ≤ K * M / (R * A) := by
    refine csSup_le hS ?_
    rintro x ⟨n, hn, rfl⟩
    let N := degAt k t n
    have hv (a : Idx d) (ha : a ∈ s.erase t) : ‖extract k a f N‖ ≤ M / R ^ (n + 1) := by
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      rcases extract_cases a f N with hz | ⟨m, hm, hv⟩
      · rw [hz, norm_zero]; positivity
      rw [hv]
      have hlt := strict_persists hk s ha ht hne (htmax a ha) n hn
      have hnm : n < m := by
        by_contra! hh
        have := Nat.mul_le_mul_left (k ^ a.1.val) hh
        dsimp [N, degAt] at hm hlt
        omega
      apply (le_div_iff₀ (pow_pos hRp _)).mpr
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hnm) (norm_nonneg _)).trans
        (hM m (by omega))
    have bound := isolate ht (fac p) (fun a => extract k a f N)
      (coeff_relation (show 0 < k by omega) p F h N) _ hv
    change A * ‖extract k t f (degAt k t n)‖ ≤ K * (M / R ^ (n + 1)) at bound
    rw [extract_self (show 0 < k by omega), ← mul_div_assoc] at bound
    have hh := (le_div_iff₀ (pow_pos hRp _)).mp bound
    rw [pow_succ] at hh
    apply (le_div_iff₀ (mul_pos hRp hA)).mpr
    linarith only [show ‖f n‖ * R ^ n * (R * A) = (A * ‖f n‖) * (R ^ n * R) by ring, hh]
  have hzero : M = 0 := by
    have hh := (le_div_iff₀ (mul_pos hRp hA)).mp himp
    by_contra hne
    have := mul_lt_mul_of_pos_left hRA (lt_of_le_of_ne hM0 (Ne.symm hne))
    nlinarith only [this, hh]
  refine ⟨PowerSeries.trunc B F, ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · have hh := hM n (by omega)
    rw [hzero] at hh
    exact norm_eq_zero.mp (by nlinarith only [hh, norm_nonneg (f n), pow_pos hRp n,
      mul_pos_iff_of_pos_right (a := ‖f n‖) (pow_pos hRp n)])

private theorem mahler_coeff_geometric {k d : ℕ} (hk : 2 ≤ k)
    (F : PowerSeries ℂ) (p : Fin (d + 1) → Polynomial ℂ) (hnz : ∃ i, p i ≠ 0)
    (h : ∑ i, (p i).toPowerSeries *
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * R ^ n := by
  classical
  let f := fun n => PowerSeries.coeff n F
  let s := terms p
  let B := cutoff s
  obtain ⟨t, ht, htmin⟩ := exists_min_image s (fun a => degAt k a B) (terms_nonempty hnz)
  let A := ‖fac p t‖
  have hA : 0 < A := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp (mem_sigma.mp ht).2)
  let K := ∑ i ∈ s.erase t, ‖fac p i‖
  have hK : 0 ≤ K := sum_nonneg fun _ _ => norm_nonneg _
  let R := K / A + 2
  have hR : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hK hA.le]
  have hRA : K ≤ R * A := by dsimp [R]; field_simp; linarith
  let C := ∑ j ∈ range (B + 1), ‖f j‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, R, hC, hR, ?_⟩
  change ∀ n, ‖f n‖ ≤ C * R ^ n
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ B
    · exact (single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_mul_of_one_le_right hC (one_le_pow₀ hR))
    let N := degAt k t n
    have hpre (a : Idx d) (ha : a ∈ s.erase t) : ‖extract k a f N‖ ≤ C * R ^ (n - 1) := by
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      rcases extract_cases a f N with hz | ⟨m, hm, hv⟩
      · rw [hz, norm_zero]; positivity
      rw [hv]
      have hlt := strict_persists hk s ht ha (Ne.symm hne) (htmin a ha) n (by omega)
      have hmn : m < n := by
        by_contra! hh
        have := Nat.mul_le_mul_left (k ^ a.1.val) hh
        dsimp [N, degAt] at hm hlt
        omega
      exact (ih m hmn).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hC)
    have bound := isolate ht (fac p) (fun a => extract k a f N)
      (coeff_relation (show 0 < k by omega) p F h N) _ hpre
    change A * ‖extract k t f (degAt k t n)‖ ≤ K * (C * R ^ (n - 1)) at bound
    rw [extract_self (show 0 < k by omega)] at bound
    have hpow : R ^ (n - 1) * R = R ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    apply (mul_le_mul_iff_right₀ hA).mp
    calc A * ‖f n‖ ≤ K * (C * R ^ (n - 1)) := bound
      _ ≤ (R * A) * (C * R ^ (n - 1)) := mul_le_mul_of_nonneg_right hRA (by positivity)
      _ = A * (C * R ^ n) := by rw [← hpow]; ring

-- Take the union of the first d inverse images of E. The hypothesis makes it
-- closed under every kth root; choosing one such root would give a bijection
-- on this finite set, leaving no room for the other roots of a nonzero point.
private theorem finite_exceptional_set_empty (k d : ℕ) (hk : 2 ≤ k) (E : Set ℂ)
    (hE : E.Finite) (h0 : 0 ∉ E) (hstep : ∀ z : ℂ, z ^ (k ^ d) ∈ E →
      ∃ i < d, z ^ (k ^ i) ∈ E) : E = ∅ := by
  classical
  let B (n : ℕ) : Set ℂ := {z | ∃ i < n, z ^ (k ^ i) ∈ E}
  have hkpos : 0 < k := by omega
  have hf (n : ℕ) : (B n).Finite := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      have hr := hE.biUnion (t := fun e => (Polynomial.nthRootsFinset (k ^ n) e : Set ℂ))
        (fun e _ => Finset.finite_toSet _)
      apply (ih.union hr).subset
      rintro z ⟨j, hj, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact Or.inl ⟨j, hlt, he⟩
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, he,
          (Polynomial.mem_nthRootsFinset (pow_pos hkpos _) _).mpr rfl⟩)
  have hclosed (z : ℂ) (hz : z ^ k ∈ B d) : z ∈ B d := by
    obtain ⟨i, hi, hzi⟩ := hz
    rw [← pow_mul, ← pow_succ'] at hzi
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
    · exact ⟨_, hi', hzi⟩
    · exact hstep z (by simpa only [show i + 1 = d from hi'] using hzi)
  have hzero : 0 ∉ B d := by
    rintro ⟨i, _, hi⟩
    exact h0 (by simpa [zero_pow (pow_pos hkpos i).ne'] using hi)
  let : Finite ↥(B d) := (hf d).to_subtype
  let u (y : ↥(B d)) : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq (y : ℂ) hkpos)
  have hu (y : ↥(B d)) : (u y) ^ k = y :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (y : ℂ) hkpos)
  let g (y : ↥(B d)) : ↥(B d) := ⟨u y, hclosed _ (by rw [hu]; exact y.property)⟩
  have hg (y : ↥(B d)) : (g y : ℂ) ^ k = y := hu y
  have hginj : Function.Injective g := by
    intro a b he
    exact Subtype.ext ((hg a).symm.trans
      ((congrArg (fun x : ↥(B d) => (x : ℂ) ^ k) he).trans (hg b)))
  have hgsurj := Finite.surjective_of_injective hginj
  have hunique {y : ↥(B d)} {z : ℂ} (hz : z ^ k = y) : z = u y := by
    have hzB : z ∈ B d := hclosed z (hz ▸ y.property)
    obtain ⟨b, hb⟩ := hgsurj ⟨z, hzB⟩
    have hval : u b = z := congrArg Subtype.val hb
    have hby : b = y := Subtype.ext ((hu b).symm.trans ((congrArg (· ^ k) hval).trans hz))
    simpa [hby] using hval.symm
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hzd : z ∈ B d := by
    by_cases hd : d = 0
    · subst d; exact hstep z (by simpa using hz)
    · exact ⟨0, Nat.pos_of_ne_zero hd, by simpa using hz⟩
  let y : ↥(B d) := ⟨z, hzd⟩
  have huz : u y ≠ 0 := by
    intro he
    exact hzero (he ▸ (g y).property)
  let t := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have ht : IsPrimitiveRoot t k := Complex.isPrimitiveRoot_exp _ hkpos.ne'
  have hh : t * u y = u y := hunique (y := y) (by rw [mul_pow, ht.pow_eq_one, one_mul, hu])
  exact ht.ne_one (by omega) (mul_right_cancel₀ huz (hh.trans (one_mul _).symm))

private theorem mahler_multiple {k d : ℕ} (hk : 0 < k)
    (F : PowerSeries ℂ) (p : Fin (d + 1) → Polynomial ℂ) (hnz : ∃ i, p i ≠ 0)
    (h : ∑ i, (p i).toPowerSeries *
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0)
    (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    : ∃ r : Fin (d + 1) → Polynomial ℂ, (∃ i, r i ≠ 0) ∧
      ∑ i, (r i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val)
        (Q.toPowerSeries * F) = 0 := by
  classical
  let b (i : Fin (d + 1)) := Polynomial.expand ℂ (k ^ i.val) Q
  let r (i : Fin (d + 1)) := p i * ∏ j ∈ univ.erase i, b j
  have hp (i : Fin (d + 1)) : 0 < k ^ i.val := pow_pos (by omega) _
  have hb (i : Fin (d + 1)) : b i ≠ 0 := by
    simpa only [b, map_zero] using (Polynomial.expand_injective (R := ℂ) (hp i)).ne hQ
  have hr : ∃ i, r i ≠ 0 := by
    obtain ⟨i, hi⟩ := hnz
    exact ⟨i, mul_ne_zero hi (Finset.prod_ne_zero_iff.mpr fun j _ => hb j)⟩
  have hcoef (i : Fin (d + 1)) : r i * b i = (∏ j, b j) * p i := by
    dsimp only [r]
    rw [mul_assoc, prod_erase_mul _ _ (mem_univ _), mul_comm]
  have hex (i : Fin (d + 1)) : PowerSeries.expand (k ^ i.val) (hp i).ne' Q.toPowerSeries =
      (b i).toPowerSeries := by
    ext n
    simp only [b, PowerSeries.coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_expand (hp i)]
  refine ⟨r, hr, ?_⟩
  calc _ = ∑ i, (∏ j, b j).toPowerSeries * ((p i).toPowerSeries *
        PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F) := by
          apply sum_congr rfl
          intro i _
          rw [← PowerSeries.expand_apply _ (hp i).ne', map_mul, hex,
            ← mul_assoc, ← Polynomial.coe_mul, hcoef, Polynomial.coe_mul, mul_assoc,
            PowerSeries.expand_apply]
    _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]

private theorem rational_of_entire_multiple {k d : ℕ} (hk : 2 ≤ k)
    (F : PowerSeries ℂ) (p : Fin (d + 1) → Polynomial ℂ) (hnz : ∃ i, p i ≠ 0)
    (h : ∑ i, (p i).toPowerSeries *
      PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0)
    (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hent : ∀ R : ℝ, 1 ≤ R → ∃ C, ∀ n, ‖PowerSeries.coeff n (Q.toPowerSeries * F)‖ * R ^ n ≤ C) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ F * Q.toPowerSeries = P.toPowerSeries := by
  obtain ⟨r, hr, he⟩ := mahler_multiple (show 0 < k by omega) F p hnz h Q hQ
  obtain ⟨P, hP⟩ := entire_mahler_polynomial hk _ r hr he hent
  exact ⟨P, Q, hQ, (mul_comm ..).trans hP⟩

open Filter Topology in
private theorem leading_coeff_vanishes_at_pole (x : ℂ) (f : ℂ → ℂ) (v : ℤ) (hv : v < 0)
    (hord : meromorphicOrderAt f x = (v : WithTop ℤ)) (d : ℕ) (q : ℕ → ℂ → ℂ)
    (hq : ∀ j, AnalyticAt ℂ (q j) x)
    (heq : (∑ j ∈ range (d + 1), q j * (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] f) =ᶠ[𝓝[≠] x] 0) :
    q d x = 0 := by
  classical
  let D (j : ℕ) := (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] f
  have hD (j : ℕ) : meromorphicOrderAt (D j) x = ((v - j : ℤ) : WithTop ℤ) := by
    induction j with
    | zero => simpa [D] using hord
    | succ j ih =>
      have hj : v - (j : ℤ) ≠ 0 := by omega
      have HD : D (j + 1) = deriv (D j) := Function.iterate_succ_apply' _ _ _
      rw [HD, meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hj : ((v - j : ℤ) : ℂ) ≠ 0) ih]
      congr 1
      omega
  have hm (j : ℕ) : MeromorphicAt (D j) x := by
    apply meromorphicAt_of_meromorphicOrderAt_ne_zero
    rw [hD]
    exact_mod_cast (show v - (j : ℤ) ≠ 0 by omega)
  let g (j : ℕ) := q j * D j
  have hgm (j : ℕ) : MeromorphicAt (g j) x := (hq j).meromorphicAt.mul (hm j)
  let w : WithTop ℤ := ((v - d : ℤ) : WithTop ℤ)
  have hlow {j : ℕ} (hj : j < d) : w < meromorphicOrderAt (g j) x := by
    rw [show g j = q j * D j from rfl, meromorphicOrderAt_mul (hq j).meromorphicAt (hm j), hD]
    have hlt : w < ((v - j : ℤ) : WithTop ℤ) := by
      exact WithTop.coe_lt_coe.mpr (show v - (d : ℤ) < v - (j : ℤ) by omega)
    exact hlt.trans_le (le_add_of_nonneg_left (hq j).meromorphicOrderAt_nonneg)
  have hsum (s : Finset ℕ) (hs : ∀ j ∈ s, j < d) :
      MeromorphicAt (∑ j ∈ s, g j) x ∧ w < meromorphicOrderAt (∑ j ∈ s, g j) x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      constructor
      · exact (show AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) x from analyticAt_const).meromorphicAt
      · have hz : meromorphicOrderAt (0 : ℂ → ℂ) x = ⊤ :=
          meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
        rw [hz]
        exact WithTop.coe_lt_top _
    | insert a s ha ih =>
      obtain ⟨hm', hh⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      rw [sum_insert ha]
      refine ⟨(hgm a).add hm', (lt_min (hlow (hs a (mem_insert_self ..))) hh).trans_le ?_⟩
      exact meromorphicOrderAt_add (hgm a) hm'
  by_contra hnz
  have htop : meromorphicOrderAt (g d) x = w :=
    (meromorphicOrderAt_mul_of_ne_zero (hq d) hnz).trans (hD d)
  obtain ⟨hmer, hlt⟩ := hsum (range d) (fun _ h => mem_range.mp h)
  have hres : meromorphicOrderAt (∑ j ∈ range (d + 1), g j) x = w := by
    rw [sum_range_succ, meromorphicOrderAt_add_eq_right_of_lt hmer (htop ▸ hlt), htop]
  have htop' : meromorphicOrderAt (∑ j ∈ range (d + 1), g j) x = ⊤ := by
    exact meromorphicOrderAt_eq_top_iff.mpr heq
  rw [htop'] at hres
  exact WithTop.coe_ne_top hres.symm

open Filter Topology in
private theorem finite_ode_poles (S : Set ℂ) (f : ℂ → ℂ) (d : ℕ) (q : ℕ → Polynomial ℂ)
    (hq : q d ≠ 0) (heq : ∀ x ∈ S, (∑ j ∈ range (d + 1), (q j).eval *
      (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] f) =ᶠ[𝓝[≠] x] 0) :
    {x ∈ S | meromorphicOrderAt f x < 0}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot hq).subset
  rintro x ⟨hx, hp⟩
  generalize ho : meromorphicOrderAt f x = w at hp
  cases w using WithTop.recTopCoe with
  | top => exact False.elim (not_lt_of_ge le_top hp)
  | coe v =>
    exact leading_coeff_vanishes_at_pole x f v (by exact_mod_cast hp) ho d
      (fun j => (q j).eval) (fun j => AnalyticOnNhd.eval_polynomial (q j) x (Set.mem_univ x))
      (heq x hx)

open Filter Set Topology Metric

-- Meromorphic normal forms agree pointwise whenever their punctured germs agree.
private theorem germ_identity {S : Set ℂ} {f g : ℂ → ℂ} {x : ℂ} (hS : IsPreconnected S)
    (hf : MeromorphicOn f S) (hg : MeromorphicOn g S) (hx : x ∈ S)
    (h : f =ᶠ[𝓝[≠] x] g) {z : ℂ} (hz : z ∈ S) : f =ᶠ[𝓝[≠] z] g := by
  have htop : meromorphicOrderAt (f - g) x = ⊤ := meromorphicOrderAt_eq_top_iff.mpr (by
    filter_upwards [h] with u hu; exact sub_eq_zero.mpr hu)
  have hh : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hS hz hx hn htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hh] with u hu
  exact sub_eq_zero.mp hu

private theorem nf_identity {S : Set ℂ} {f g : ℂ → ℂ} {x : ℂ} (hS : IsPreconnected S)
    (hf : MeromorphicNFOn f S) (hg : MeromorphicNFOn g S) (hx : x ∈ S)
    (h : f =ᶠ[𝓝 x] g) : EqOn f g S := by
  intro z hz
  exact ((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz) |>.mp
    (germ_identity hS hf.meromorphicOn hg.meromorphicOn hx
      (h.filter_mono nhdsWithin_le_nhds) hz)).eq_of_nhds

private def Continues (f : ℂ → ℂ) (R : ℝ) :=
  ∃ g : ℂ → ℂ, MeromorphicNFOn g (ball 0 R) ∧ g =ᶠ[𝓝 0] f

private noncomputable def selectRoot {n : ℕ} (hn : 0 < n) (w : ℂ) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq w hn)

private theorem selectRoot_pow {n : ℕ} (hn : 0 < n) (w : ℂ) : selectRoot hn w ^ n = w :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hn)

private theorem root_tendsto {n : ℕ} (hn : 0 < n) : Tendsto (selectRoot hn) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (pow_pos hε n)] with w hw
  rw [mem_ball, dist_zero_right] at hw
  rw [dist_zero_right, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hn.ne', ← norm_pow,
    selectRoot_pow]
  exact hw

-- Normalize on the source disk before proving invariance under roots of unity.
private theorem power_descent {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) {H f : ℂ → ℂ}
    (hH : MeromorphicOn H (ball 0 T)) (hf : MeromorphicNFAt f 0)
    (he : H =ᶠ[𝓝[≠] 0] fun z => f (z ^ n)) : Continues f (T ^ n) := by
  let U := ball (0 : ℂ) T
  let A := toMeromorphicNFOn H U
  have hA : MeromorphicNFOn A U := meromorphicNFOn_toMeromorphicNFOn H U
  have h0 : (0 : ℂ) ∈ U := mem_ball_self hT
  have hpow (z : ℂ) : AnalyticAt ℂ (fun u : ℂ => u ^ n) z := analyticAt_id.pow n
  have hcomp0 : MeromorphicNFAt (fun z : ℂ => f (z ^ n)) 0 := by
    apply MeromorphicNFAt.comp_analyticAt (g := fun z : ℂ => z ^ n) _ (hpow 0)
    simpa [zero_pow hn.ne'] using hf
  have hnear : A =ᶠ[𝓝 0] fun z => f (z ^ n) :=
    ((hA h0).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hcomp0).mp
      ((hH.toMeromorphicNFOn_eq_self_on_nhdsNE h0).trans he)
  have hrot {t : ℂ} (ht : t ^ n = 1) : EqOn (fun z => A (t * z)) A U := by
    have htN : ‖t‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
      simp [← norm_pow, ht]
    have hNF : MeromorphicNFOn (fun z => A (t * z)) U := by
      intro z hz
      refine MeromorphicNFAt.comp_analyticAt (g := fun u : ℂ => t * u) (hA ?_) ?_
      · simpa [U, mem_ball, dist_zero_right, norm_mul, htN] using hz
      · exact analyticAt_const.mul analyticAt_id
    apply nf_identity (convex_ball (0 : ℂ) T).isPreconnected hNF hA h0
    have htend : Tendsto (fun z : ℂ => t * z) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => t * z) := by fun_prop
      simpa only [mul_zero] using hc.tendsto 0
    filter_upwards [htend.eventually hnear, hnear] with z hz hz'
    change A (t * z) = f ((t * z) ^ n) at hz
    simp [hz, hz', mul_pow, ht]
  let g (w : ℂ) := A (selectRoot hn w)
  have hfac : EqOn (fun z => g (z ^ n)) A U := by
    intro z hz
    by_cases h : z = 0
    · subst z
      have he0 : selectRoot hn (0 : ℂ) = 0 := by simpa [hn.ne'] using selectRoot_pow hn (0 : ℂ)
      simp [g, zero_pow hn.ne', he0]
    · let t := selectRoot hn (z ^ n) / z
      have ht : t ^ n = 1 := by simp [t, div_pow, selectRoot_pow, h]
      simpa [g, t, h] using hrot ht hz
  have hgerm : g =ᶠ[𝓝 0] f := by
    filter_upwards [(root_tendsto hn).eventually hnear] with w hw
    simpa [g, selectRoot_pow] using hw
  refine ⟨g, ?_, hgerm⟩
  intro w hw
  by_cases h : w = 0
  · exact h ▸ (meromorphicNFAt_congr hgerm).mpr hf
  let a := selectRoot hn w
  have ha : a ^ n = w := selectRoot_pow hn w
  have ha0 : a ≠ 0 := fun h' => h (by rw [← ha, h', zero_pow hn.ne'])
  have haU : a ∈ U := by
    rw [mem_ball, dist_zero_right] at hw ⊢
    rwa [← pow_lt_pow_iff_left₀ (norm_nonneg _) hT.le hn.ne', ← norm_pow, ha]
  have hloc : (g ∘ fun z => z ^ n) =ᶠ[𝓝 a] A :=
    (isOpen_ball.eventually_mem haU).mono fun _ hz => hfac hz
  have hd : deriv (fun z : ℂ => z ^ n) a ≠ 0 := by
    rw [(hasDerivAt_pow n a).deriv]
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ ha0)
  rw [← ha]
  exact (meromorphicNFAt_comp_iff_of_deriv_ne_zero (hpow a) hd).mp
    ((meromorphicNFAt_congr hloc).mpr (hA haU))

private noncomputable def solveTerm {ι : Type*} [Fintype ι] (p : ι → Polynomial ℂ)
    (e : ι → ℕ) (q : Polynomial ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(∑ i, (p i).eval z * f (z ^ e i)) / q.eval z

private theorem continues_power_step {ι : Type*} [Fintype ι] {p : ι → Polynomial ℂ}
    {e : ι → ℕ} (he : ∀ i, 0 < e i) {q : Polynomial ℂ} {f : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (hf : MeromorphicNFAt f 0) (hrel : solveTerm p e q f =ᶠ[𝓝[≠] 0] fun z => f (z ^ n))
    {R S : ℝ} (hmap : ∀ z : ℂ, ‖z ^ n‖ < S → ∀ i, ‖z ^ e i‖ < R)
    (hR : Continues f R) : Continues f S := by
  classical
  by_cases hS : 0 < S
  swap
  · exact ⟨f, fun z hz => by rw [ball_eq_empty.mpr (not_lt.mp hS)] at hz; exact hz.elim,
      EventuallyEq.rfl⟩
  obtain ⟨g, hg, heq⟩ := hR
  let T := ‖selectRoot hn (S : ℂ)‖
  have hTS : T ^ n = S := by
    simp [T, ← norm_pow, selectRoot_pow, Real.norm_eq_abs, abs_of_pos hS]
  have hT : 0 < T := lt_of_le_of_ne (norm_nonneg _) (fun h => by
    rw [← h, zero_pow hn.ne'] at hTS; linarith)
  rw [← hTS]
  apply power_descent hn hT (H := solveTerm p e q g) (f := f) _ hf
  · have hcomp (i : ι) : ∀ᶠ z : ℂ in 𝓝 0, g (z ^ e i) = f (z ^ e i) := by
      have ht := (continuous_id.pow (e i) : Continuous (fun z : ℂ => z ^ e i)).tendsto 0
      change Tendsto (fun z : ℂ => z ^ e i) (𝓝 0) (𝓝 ((0 : ℂ) ^ e i)) at ht
      rw [zero_pow (he i).ne'] at ht
      exact ht.eventually heq
    refine EventuallyEq.trans (g := solveTerm p e q f) ?_ hrel
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Filter.eventually_all.mpr hcomp] with z hz
    simp [solveTerm, hz]
  · intro z hz
    have hzS : ‖z ^ n‖ < S := by
      rw [norm_pow, ← hTS]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hT.le hn.ne').mpr (by simpa using hz)
    have hsum : MeromorphicAt (fun w => ∑ i, (p i).eval w * g (w ^ e i)) z := by
      apply MeromorphicAt.fun_sum
      intro i _
      exact ((AnalyticOnNhd.eval_polynomial (p i) z trivial).meromorphicAt).mul
        ((hg (by simpa using hmap z hzS i)).meromorphicAt.comp_analyticAt (analyticAt_id.pow (e i)))
    exact hsum.neg.div (AnalyticOnNhd.eval_polynomial q z trivial).meromorphicAt

private theorem glue_disks {ι : Type*} {f : ℂ → ℂ} {r : ι → ℝ}
    (h : ∀ i, Continues f (r i)) : ∃ g : ℂ → ℂ,
    MeromorphicNFOn g (⋃ i, ball 0 (r i)) ∧ g =ᶠ[𝓝 0] f := by
  classical
  choose g hg he using h
  let U (i : ι) := ball (0 : ℂ) (r i)
  have hpos {i : ι} {z : ℂ} (hi : z ∈ U i) : 0 < r i :=
    (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hi)
  have hagree {i j : ι} {z : ℂ} (hi : z ∈ U i) (hj : z ∈ U j) : g i z = g j z := by
    let S := ball (0 : ℂ) (min (r i) (r j))
    have hSi : S ⊆ U i := ball_subset_ball (min_le_left ..)
    have hSj : S ⊆ U j := ball_subset_ball (min_le_right ..)
    apply nf_identity (convex_ball (0 : ℂ) (min (r i) (r j))).isPreconnected
      (fun _ hx => hg i (hSi hx)) (fun _ hx => hg j (hSj hx))
      (mem_ball_self (lt_min (hpos hi) (hpos hj))) ((he i).trans (he j).symm)
    exact lt_min (mem_ball.mp hi) (mem_ball.mp hj)
  let G (z : ℂ) := if hz : ∃ i, z ∈ U i then g hz.choose z else 0
  have hloc {i : ι} {z : ℂ} (hz : z ∈ U i) : G =ᶠ[𝓝 z] g i := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    have hwi : ∃ j, w ∈ U j := ⟨i, hw⟩
    simpa only [G, dite_eq_left hwi] using hagree hwi.choose_spec hw
  by_cases hne : ∃ j, 0 < r j
  · obtain ⟨j, hj⟩ := hne
    refine ⟨G, ?_, (hloc (i := j) (mem_ball_self hj)).trans (he j)⟩
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (meromorphicNFAt_congr (hloc hi)).mpr (hg i hi)
  · refine ⟨f, fun z hz => ?_, EventuallyEq.rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (hne ⟨i, hpos hi⟩).elim

private theorem extend_inward {ι : Type*} [Fintype ι] {p : ι → Polynomial ℂ}
    {e : ι → ℕ} {q : Polynomial ℂ} {f : ℂ → ℂ} {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (he : ∀ i, n * k ≤ e i) (hf : AnalyticAt ℂ f 0)
    (hrel : solveTerm p e q f =ᶠ[𝓝[≠] 0] fun z => f (z ^ n)) : Continues f 1 := by
  classical
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hbase : Continues f r := ⟨f, fun _ hz => (hfr hz).meromorphicNFAt, EventuallyEq.rfl⟩
  have hind {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (h : Continues f (s ^ k)) : Continues f s := by
    have hek (i : ι) : 0 < e i := (Nat.mul_pos hn (by omega : 0 < k)).trans_le (he i)
    apply continues_power_step hek hn hf.meromorphicNFAt hrel _ h
    intro z hz i
    rw [norm_pow] at hz ⊢
    have hz1 : ‖z‖ ≤ 1 := by
      by_contra! hh
      exact (not_lt_of_ge (one_le_pow₀ hh.le)) (hz.trans hs1)
    exact (pow_le_pow_of_le_one (norm_nonneg _) hz1 (he i)).trans_lt (by
      rw [pow_mul]
      exact (pow_lt_pow_iff_left₀ (by positivity) hs.le (by omega : k ≠ 0)).mpr hz)
  have hsmall (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : Continues f s := by
    obtain ⟨j, hj⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs1).eventually_lt_const hr).exists
    have hlarge : s ^ (k ^ j) < r := (pow_le_pow_of_le_one hs.le hs1.le
      (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < k)))).trans_lt hj
    obtain ⟨g, hg, hg0⟩ := hbase
    have hx : Continues f (s ^ (k ^ j)) := ⟨g, fun _ hz => hg (ball_subset_ball hlarge.le hz), hg0⟩
    have hdown (b : ℕ) : Continues f (s ^ (k ^ b)) → Continues f s := by
      induction b with
      | zero => simp
      | succ b ih =>
        rw [pow_succ k, pow_mul]
        exact fun hb => ih (hind (pow_pos hs _) (pow_lt_one₀ hs.le hs1 (by positivity)) hb)
    exact hdown j hx
  let I := {s : ℝ // 0 < s ∧ s < 1}
  obtain ⟨g, hg, heq⟩ := glue_disks (r := fun s : I => s.val)
    (fun s => hsmall _ s.property.1 s.property.2)
  refine ⟨g, fun z hz => hg ?_, heq⟩
  rw [mem_ball, dist_zero_right] at hz
  obtain ⟨s, hs, hs'⟩ := exists_between hz
  exact mem_iUnion.mpr ⟨⟨s, (norm_nonneg _).trans_lt hs, hs'⟩, by simpa using hs⟩

private theorem clear_poles {f : ℂ → ℂ} {S : Set ℂ} (hf : MeromorphicNFOn f S)
    (hfin : {x ∈ S | meromorphicOrderAt f x < 0}.Finite) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ AnalyticOnNhd ℂ (fun z => Q.eval z * f z) S := by
  classical
  let P := hfin.toFinset
  let m (x : ℂ) := if hx : x ∈ S then (hf hx).meromorphicAt.choose else 0
  let B (x : ℂ) := (Polynomial.X - Polynomial.C x) ^ m x
  have hB (x : ℂ) : B x ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)
  refine ⟨∏ x ∈ P, B x, Finset.prod_ne_zero_iff.mpr (fun x _ => hB x), ?_⟩
  intro x hx
  by_cases h : x ∈ P
  · let A := ∏ y ∈ P.erase x, B y
    have he : A * B x = ∏ y ∈ P, B y := Finset.prod_erase_mul _ _ h
    rw [← he]
    have hm := (hf hx).meromorphicAt.choose_spec
    have hm' : AnalyticAt ℂ (fun z => (B x).eval z * f z) x := by
      simpa [B, m, hx, smul_eq_mul] using hm
    simp only [Polynomial.eval_mul, mul_assoc]
    exact (AnalyticOnNhd.eval_polynomial A x trivial).fun_mul hm'
  · have hnonneg : 0 ≤ meromorphicOrderAt f x :=
        not_lt.mp (fun hn => h (hfin.mem_toFinset.mpr ⟨hx, hn⟩))
    exact (AnalyticOnNhd.eval_polynomial _ x trivial).mul
      (((hf hx).meromorphicOrderAt_nonneg_iff_analyticAt).mp hnonneg)

-- Relate the algebra of formal power series to convergent analytic germs.
private noncomputable def scalarSeries (F : PowerSeries ℂ) :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => PowerSeries.coeff n F)

private def Represents (F : PowerSeries ℂ) (f : ℂ → ℂ) :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => PowerSeries.coeff n F * z ^ n) (f z)

private theorem represents_iff (F : PowerSeries ℂ) (f : ℂ → ℂ) :
    Represents F f ↔ HasFPowerSeriesAt f (scalarSeries F) 0 := by
  simp only [Represents, hasFPowerSeriesAt_iff, scalarSeries,
    FormalMultilinearSeries.coeff_ofScalars,
    zero_add, smul_eq_mul, mul_comm]

private theorem realize {F : PowerSeries ℂ} {C R : ℝ} (hR : 0 < R)
    (hb : ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * R ^ n) : Represents F (scalarSeries F).sum := by
  let r : NNReal := ⟨R⁻¹, by positivity⟩
  have hpos : 0 < (r : ENNReal) := by exact_mod_cast (show 0 < r from inv_pos.mpr (by linarith))
  apply (represents_iff ..).mpr
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt
  apply FormalMultilinearSeries.hasFPowerSeriesOnBall
  apply hpos.trans_le ((scalarSeries F).le_radius_of_bound C ?_)
  intro n
  rw [scalarSeries, FormalMultilinearSeries.ofScalars_norm]
  change ‖PowerSeries.coeff n F‖ * R⁻¹ ^ n ≤ C
  rw [inv_pow, ← div_eq_mul_inv]
  exact (div_le_iff₀ (pow_pos (by linarith) _)).mpr (hb n)

private theorem represents_add {F G : PowerSeries ℂ} {f g : ℂ → ℂ}
    (hF : Represents F f) (hG : Represents G g) : Represents (F + G) (f + g) := by
  filter_upwards [hF, hG] with z hz hz'
  simpa only [map_add, add_mul, Pi.add_apply] using hz.add hz'

private theorem represents_sum {ι : Type*} {F : ι → PowerSeries ℂ} {f : ι → ℂ → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, Represents (F i) (f i)) :
    Represents (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Represents]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact represents_add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem represents_monomial_mul {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    (c : ℂ) (r : ℕ) : Represents ((PowerSeries.C c * PowerSeries.X ^ r) * F)
    (fun z => (c * z ^ r) * f z) := by
  filter_upwards [h] with z hz
  let t (n : ℕ) := PowerSeries.coeff n ((PowerSeries.C c * PowerSeries.X ^ r) * F) * z ^ n
  have ht (n : ℕ) : t n = c * (if r ≤ n then PowerSeries.coeff (n - r) F else 0) * z ^ n := by
    simp only [t, mul_assoc (PowerSeries.C c), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
  have hinj : Function.Injective (fun j : ℕ => j + r) := fun _ _ e => Nat.add_right_cancel e
  apply (hinj.hasSum_iff (f := t) ?_).mp
  · convert (hz.mul_left (c * z ^ r)) using 1
    funext j
    simp [ht, pow_add, mul_comm, mul_left_comm, mul_assoc]
  · intro n hnot
    have hlt : ¬ r ≤ n := fun hr => hnot ⟨n - r, Nat.sub_add_cancel hr⟩
    simp [ht, hlt]

private theorem represents_poly_mul {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    (Q : Polynomial ℂ) : Represents (Q.toPowerSeries * F) (fun z => Q.eval z * f z) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.coe_add, add_mul, Polynomial.eval_add, Pi.add_def]
      using represents_add hp hq
  | monomial n c =>
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using represents_monomial_mul h c n

private theorem represents_expand {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    {r : ℕ} (hr : 0 < r) : Represents (PowerSeries.expand r hr.ne' F) (fun z => f (z ^ r)) := by
  have ht : Tendsto (fun z : ℂ => z ^ r) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z ^ r) := by fun_prop
    simpa only [zero_pow hr.ne'] using hc.tendsto 0
  filter_upwards [ht.eventually h] with z hz
  let t (n : ℕ) := PowerSeries.coeff n (PowerSeries.expand r hr.ne' F) * z ^ n
  have hinj : Function.Injective (fun j : ℕ => r * j) := fun a b he =>
    Nat.eq_of_mul_eq_mul_left hr he
  apply (hinj.hasSum_iff (f := t) ?_).mp
  · simpa [Function.comp_def, t, PowerSeries.coeff_expand, Nat.mul_div_cancel_left _ hr, pow_mul]
      using hz
  · intro n hn
    have hnd : ¬r ∣ n := fun ⟨a, ha⟩ => hn ⟨a, ha.symm⟩
    simp [t, PowerSeries.coeff_expand, hnd]

private theorem represents_deriv {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f) :
    Represents (PowerSeries.derivative F) (deriv f) := by
  obtain ⟨r, hr⟩ := (represents_iff ..).mp h
  have hd := hasFPowerSeriesAt_iff.mp hr.fderiv.hasFPowerSeriesAt
  filter_upwards [hd] with z hz
  let L : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)
  have hh := hz.map L.toLinearMap.toAddMonoidHom L.continuous
  change HasSum (fun n => (z ^ n • (scalarSeries F).derivSeries.coeff n) 1)
    (fderiv ℂ f (0 + z) 1) at hh
  change HasSum (fun n => PowerSeries.coeff n (PowerSeries.derivative F) * z ^ n)
    (fderiv ℂ f z 1)
  simpa only [smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
    scalarSeries, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, PowerSeries.coeff_derivative, zero_add, mul_assoc,
    mul_left_comm, mul_comm] using hh

private theorem represents_iter_deriv {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    (j : ℕ) : Represents ((⇑(PowerSeries.derivative))^[j] F) ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih => simpa only [Function.iterate_succ_apply'] using represents_deriv ih

private theorem represented_zero {f : ℂ → ℂ} (hf : Represents 0 f) : f =ᶠ[𝓝 0] 0 := by
  filter_upwards [hf] with z hz
  simpa using hz.tsum_eq.symm

private theorem entire_coeff_bounds {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    (hf : Differentiable ℂ f) (R : ℝ) :
    ∃ C, ∀ n, ‖PowerSeries.coeff n F‖ * R ^ n ≤ C := by
  obtain ⟨r, hr⟩ := (represents_iff ..).mp h
  have htop : HasFPowerSeriesOnBall f (scalarSeries F) 0 ⊤ := hr.r_eq_top_of_exists
    fun _t ht => ⟨_, hf.differentiableOn.hasFPowerSeriesOnBall ht⟩
  let s : NNReal := ⟨|R|, abs_nonneg R⟩
  have hs : (s : ENNReal) < (scalarSeries F).radius := ENNReal.coe_lt_top.trans_le htop.r_le
  have hsum := (scalarSeries F).summable_norm_mul_pow hs
  have hbd := hsum.tendsto_atTop_zero.bddAbove_range
  obtain ⟨C, hC⟩ := hbd
  refine ⟨C, fun n => ?_⟩
  have hh := hC (Set.mem_range_self n)
  change ‖scalarSeries F n‖ * |R| ^ n ≤ C at hh
  rw [scalarSeries, FormalMultilinearSeries.ofScalars_norm] at hh
  exact (mul_le_mul_of_nonneg_left ((le_abs_self (R ^ n)).trans_eq (abs_pow R n))
    (norm_nonneg _)).trans hh

private noncomputable def activeCoeffs {d : ℕ} (p : Fin (d + 1) → Polynomial ℂ)
    : Finset (Fin (d + 1)) := by
  classical exact univ.filter (fun i => p i ≠ 0)

private theorem active_nonempty {d : ℕ} {p : Fin (d + 1) → Polynomial ℂ} (h : ∃ i, p i ≠ 0) :
    (activeCoeffs p).Nonempty := by simpa [activeCoeffs, Finset.Nonempty] using h

private theorem isolate_germ {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Polynomial ℂ}
    {e : ι → ℕ} {f : ℂ → ℂ} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ p i ≠ 0) {t : ι} (ht : t ∈ s)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ i, (p i).eval z * f (z ^ e i)) = 0) :
    solveTerm (fun i : ↥(s.erase t) => p i.val) (fun i => e i.val) (p t) f =ᶠ[𝓝[≠] 0]
      fun z => f (z ^ e t) := by
  classical
  have hfinite := Polynomial.finite_setOfPred_isRoot ((hs t).mp ht)
  have hopen : ({z : ℂ | (p t).IsRoot z} \ {0}).Finite := hfinite.sdiff
  have hn := hopen.isClosed.compl_mem_nhds (x := (0 : ℂ)) (by simp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hn] with z hz hz0 hnz
  have hcoef : (p t).eval z ≠ 0 := fun h0 => hnz ⟨h0, hz0⟩
  let b (i : ι) := (p i).eval z * f (z ^ e i)
  have hsum : ∑ i ∈ s, b i = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans hz
    intro i _ hi
    simp [b, not_ne_iff.mp (mt (hs i).mpr hi)]
  have hh := (s.sum_erase_add b ht).trans hsum
  change -(∑ i : ↥(s.erase t), b i.val) / (p t).eval z = f (z ^ e t)
  rw [Finset.sum_coe_sort, div_eq_iff hcoef, mul_comm]
  exact neg_eq_of_add_eq_zero_left ((add_comm ..).trans hh)

private theorem mahler_germ {k d : ℕ} (hk : 0 < k) (p : Fin (d + 1) → Polynomial ℂ)
    {F : PowerSeries ℂ} {f : ℂ → ℂ} (hf : Represents F f)
    (h : ∑ i, (p i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val) F = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (∑ i, (p i).eval z * f (z ^ k ^ i.val)) = 0 := by
  have hi (i : Fin (d + 1)) := represents_poly_mul
    (represents_expand hf (r := k ^ i.val) (pow_pos (by omega) _)) (p i)
  simp only [PowerSeries.expand_apply] at hi
  have hh := represents_sum univ (fun i _ => hi i)
  rw [h] at hh
  filter_upwards [represented_zero hh] with z hz
  simpa only [Finset.sum_apply, Pi.zero_apply] using hz

private theorem global_of_top {ι : Type*} [Fintype ι] {p : ι → Polynomial ℂ} {e : ι → ℕ}
    {q : Polynomial ℂ} {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (he : ∀ i, 0 < e i)
    (hem : ∀ i, e i * k ≤ n) {f : ℂ → ℂ} (hf : MeromorphicNFAt f 0)
    (hrel : solveTerm p e q f =ᶠ[𝓝[≠] 0] fun z => f (z ^ n))
    {R : ℝ} (hR : 1 < R) (h : Continues f R) :
    ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ g =ᶠ[𝓝 0] f := by
  have hkpos : 0 < k := by omega
  have hstep (i : ℕ) : Continues f (R ^ (k ^ i)) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [pow_succ k, pow_mul]
      have hS : 1 < R ^ (k ^ i) := one_lt_pow₀ hR (pow_pos hkpos i).ne'
      apply continues_power_step he hn hf hrel _ ih
      intro z hz j
      rw [norm_pow] at hz ⊢
      by_cases hz1 : 1 ≤ ‖z‖
      · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hkpos.ne').mp
        rw [← pow_mul]
        exact (pow_le_pow_right₀ hz1 (hem j)).trans_lt hz
      · exact (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hz1)).trans_lt hS
  obtain ⟨g, hg, heq⟩ := glue_disks hstep
  refine ⟨g, fun z _ => hg ?_, heq⟩
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt ‖z‖ hR
  refine mem_iUnion.mpr ⟨b, ?_⟩
  rw [mem_ball, dist_zero_right]
  exact hb.trans_le (pow_le_pow_right₀ hR.le (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < k))))

set_option maxHeartbeats 1800000 in
-- Elaborating both finite-support selections and the power maps is expensive.
private theorem continuation_ends {d k : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1) → Polynomial ℂ)
    (hnz : ∃ i, p i ≠ 0) {F : PowerSeries ℂ} {f : ℂ → ℂ} (hf : Represents F f)
    (h : ∑ i, (p i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val) F = 0) :
    Continues f 1 ∧ (∀ R : ℝ, 1 < R → Continues f R →
      ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ g =ᶠ[𝓝 0] f) := by
  classical
  let s := activeCoeffs p
  have hs (i) : i ∈ s ↔ p i ≠ 0 := by simp [s, activeCoeffs]
  have hg := mahler_germ (show 0 < k by omega) p hf h
  have ha := ((represents_iff ..).mp hf).analyticAt
  have hkpos : 0 < k := by omega
  constructor
  · obtain ⟨t, ht, hm⟩ := exists_min_image s Fin.val (active_nonempty hnz)
    apply extend_inward (k := k) (pow_pos hkpos _) hk _ ha (isolate_germ hs ht hg)
    intro i
    obtain ⟨hne, hi⟩ := mem_erase.mp i.property
    have hlt : t.val < i.val.val := lt_of_le_of_ne (hm _ hi) (fun he => hne (Fin.ext he.symm))
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hkpos hlt
  · obtain ⟨t, ht, hm⟩ := exists_max_image s Fin.val (active_nonempty hnz)
    intro R hR hcon
    apply global_of_top (n := k ^ t.val) (k := k) (e := fun i : ↥(s.erase t) => k ^ i.val.val)
      (p := fun i => p i.val) (q := p t) (pow_pos hkpos _) hk (fun _ => pow_pos hkpos _) _
      ha.meromorphicNFAt (isolate_germ hs ht hg) hR hcon
    intro i
    obtain ⟨hne, hi⟩ := mem_erase.mp i.property
    have hlt : i.val.val < t.val := lt_of_le_of_ne (hm _ hi) (fun he => hne (Fin.ext he))
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hkpos hlt

set_option maxHeartbeats 1800000 in
-- The two changes of index and the germ identity involve nested finite sums.
private theorem ode_on_of_represents {m : ℕ} {F : PowerSeries ℂ} {g : ℂ → ℂ}
    {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) (hg : Represents F g)
    (hmer : MeromorphicNFOn g S) (q : Fin (m + 1) → Polynomial ℂ) (hq : ∃ i, q i ≠ 0)
    (hODE : ∑ i, (q i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0) :
    ∃ t : ℕ, ∃ a : ℕ → Polynomial ℂ, a t ≠ 0 ∧ ∀ x ∈ S,
      (∑ j ∈ range (t + 1), (a j).eval * (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] g) =ᶠ[𝓝[≠] x] 0 := by
  classical
  let s := activeCoeffs q
  obtain ⟨t, ht, htmax⟩ := exists_max_image s Fin.val (active_nonempty hq)
  let a (j : ℕ) := if hj : j < m + 1 then q ⟨j, hj⟩ else 0
  have htop : a t.val ≠ 0 := by
    simp only [a, dite_eq_left t.isLt]
    simpa [s, activeCoeffs] using ht
  let D (i : ℕ) := (deriv : (ℂ → ℂ) → ℂ → ℂ)^[i] g
  have hdmer (i : ℕ) : MeromorphicOn (D i) S := by
    induction i with
    | zero => exact hmer.meromorphicOn
    | succ i ih => simpa only [D, Function.iterate_succ_apply'] using ih.deriv
  let b (i : ℕ) := (a i).eval * D i
  have hbmer (i : ℕ) : MeromorphicOn (b i) S :=
    fun z hz => (AnalyticOnNhd.eval_polynomial (a i) z trivial).meromorphicAt.mul (hdmer i z hz)
  have hi (i : Fin (m + 1)) := represents_poly_mul (represents_iter_deriv hg i.val) (q i)
  have hsum := represents_sum univ (fun i _ => hi i)
  rw [hODE] at hsum
  have hloc := represented_zero hsum
  have he1 : (∑ i : Fin (m + 1), fun z => (q i).eval z * D i.val z) = ∑ j ∈ range (m + 1), b j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [a, b, dite_eq_left i.isLt, Pi.mul_def]
  change (∑ i : Fin (m + 1), fun z => (q i).eval z * D i.val z) =ᶠ[𝓝 0] 0 at hloc
  rw [he1] at hloc
  have he2 : (∑ j ∈ range (t.val + 1), b j) = ∑ j ∈ range (m + 1), b j := by
    apply sum_subset (range_mono (by omega : t.val + 1 ≤ m + 1))
    intro j hj hj'
    have hjm := mem_range.mp hj
    have htj : t.val < j := by have hlt : ¬ j < t.val + 1 := mt Finset.mem_range.mpr hj'; omega
    have hzero : q ⟨j, hjm⟩ = 0 := by
      by_contra hn
      exact htj.not_ge (htmax ⟨j, hjm⟩ (by simpa [s, activeCoeffs] using hn))
    ext z
    simp only [b, a, dite_eq_left hjm, hzero, Pi.mul_apply,
      Polynomial.eval_zero, zero_mul, Pi.zero_apply]
  rw [← he2] at hloc
  have hall (x : ℂ) (hx : x ∈ S) : (∑ j ∈ range (t.val + 1), b j) =ᶠ[𝓝[≠] x] 0 :=
    germ_identity hS (MeromorphicOn.sum (fun j _ => hbmer j))
      (fun z _ => MeromorphicAt.const 0 z) h0 (hloc.filter_mono nhdsWithin_le_nhds) hx
  exact ⟨t.val, a, htop, hall⟩

private theorem ode_poles_on_of_represents {m : ℕ} {F : PowerSeries ℂ} {g : ℂ → ℂ}
    {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) (hg : Represents F g)
    (hmer : MeromorphicNFOn g S) (q : Fin (m + 1) → Polynomial ℂ) (hq : ∃ i, q i ≠ 0)
    (hODE : ∑ i, (q i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0) :
    {x ∈ S | meromorphicOrderAt g x < 0}.Finite := by
  obtain ⟨t, a, ht, hall⟩ := ode_on_of_represents hS h0 hg hmer q hq hODE
  exact finite_ode_poles S g t a ht hall

private theorem rational_after_global {k d m : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1) → Polynomial ℂ)
    (hnz : ∃ i, p i ≠ 0) {F : PowerSeries ℂ} {g : ℂ → ℂ} (hg : Represents F g)
    (hmer : MeromorphicNFOn g Set.univ)
    (h : ∑ i, (p i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val) F = 0)
    (q : Fin (m + 1) → Polynomial ℂ) (hq : ∃ i, q i ≠ 0)
    (hODE : ∑ i, (q i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ F * Q.toPowerSeries = P.toPowerSeries := by
  obtain ⟨Q, hQ, hQan⟩ := clear_poles hmer
    (ode_poles_on_of_represents isPreconnected_univ (Set.mem_univ 0) hg hmer q hq hODE)
  exact rational_of_entire_multiple hk F p hnz h Q hQ
    (fun R _ => entire_coeff_bounds (represents_poly_mul hg Q)
      (fun x => (hQan x trivial).differentiableAt) R)

private theorem rational_after_circle {k d m : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1) → Polynomial ℂ)
    (hnz : ∃ i, p i ≠ 0) {F : PowerSeries ℂ}
    (h : ∑ i, (p i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val) F = 0)
    (q : Fin (m + 1) → Polynomial ℂ) (hq : ∃ i, q i ≠ 0)
    (hODE : ∑ i, (q i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0)
    (hc : ∃ R : ℝ, 1 < R ∧ Continues (scalarSeries F).sum R) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ F * Q.toPowerSeries = P.toPowerSeries := by
  obtain ⟨C, B, _, hB, hb⟩ := mahler_coeff_geometric hk F p hnz h
  have hf := realize (by linarith) hb
  obtain ⟨R, hR, hc⟩ := hc
  obtain ⟨g, hmer, hgf⟩ := (continuation_ends hk p hnz hf h).2 R hR hc
  apply rational_after_global hk p hnz (g := g) _ hmer h q hq hODE
  filter_upwards [hf, hgf] with z hz hz'
  simpa only [hz'] using hz

-- A boundary chart agrees with the disk function; only its germ at the center matters.
private def BoundaryExtension (f : ℂ → ℂ) (a : ℂ) :=
  ∃ g : ℂ → ℂ, MeromorphicAt g a ∧ EqOn g f (ball 0 1)

private theorem local_power_branch {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B (a ^ n) ∧ B (a ^ n) = a ∧ ∀ u ≠ 0, B u ^ n = u := by
  let w := a ^ n
  have hw : w ≠ 0 := pow_ne_zero _ ha
  let B (u : ℂ) := a * Complex.exp (Complex.log (u / w) / (n : ℂ))
  have hd : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz =>
    (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
  have hs : w / w ∈ Complex.slitPlane := by simp [hw]
  let L (u : ℂ) := u / w
  let M (u : ℂ) := Complex.log (L u) / (n : ℂ)
  have hlinear : AnalyticAt ℂ L w := by
    change AnalyticAt ℂ (fun u : ℂ => u / w) w
    exact analyticAt_id.div_const
  have hlog : AnalyticAt ℂ Complex.log (L w) := hd.analyticAt (Complex.isOpen_slitPlane.mem_nhds hs)
  have hm : AnalyticAt ℂ M w := (hlog.comp hlinear).div_const
  have hex : DifferentiableOn ℂ Complex.exp Set.univ := Complex.differentiable_exp.differentiableOn
  have hexp : AnalyticAt ℂ Complex.exp (M w) := hex.analyticAt Filter.univ_mem
  have hB : AnalyticAt ℂ B w := analyticAt_const.mul (hexp.comp hm)
  refine ⟨B, hB, ?_, ?_⟩
  · change B w = a; simp [B, hw]
  intro u hu
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℂ) * (Complex.log (u / w) / n) = Complex.log (u / w) := by
    rw [mul_comm, div_mul_cancel₀ _ hn']
  dsimp only [B]
  rw [mul_pow, ← Complex.exp_nat_mul, he, Complex.exp_log (div_ne_zero hu hw)]
  change w * (u / w) = u
  rw [mul_comm, div_mul_cancel₀ _ hw]

private theorem boundary_solves_top {ι : Type*} [Fintype ι] {a : ℂ} (ha : a ≠ 0)
    {n : ℕ} (hn : 0 < n) {e : ι → ℕ} (he : ∀ i, 0 < e i) (p : ι → Polynomial ℂ)
    {q : Polynomial ℂ} (hq : q ≠ 0) {f : ℂ → ℂ}
    (hrel : ∀ z ∈ ball (0 : ℂ) 1, (∑ i, (p i).eval z * f (z ^ e i)) + q.eval z * f (z ^ n) = 0)
    (hgood : ∀ i, BoundaryExtension f (a ^ e i)) : BoundaryExtension f (a ^ n) := by
  classical
  choose g hg heq using hgood
  let H (z : ℂ) := -(∑ i, (p i).eval z * g i (z ^ e i)) / q.eval z
  have hsum : MeromorphicAt (fun z => ∑ i, (p i).eval z * g i (z ^ e i)) a :=
    MeromorphicAt.fun_sum (fun i _ =>
      ((AnalyticOnNhd.eval_polynomial (p i) a trivial).meromorphicAt).mul
      ((hg i).comp_analyticAt (g := fun u : ℂ => u ^ e i) (analyticAt_id.pow (e i))))
  have hH : MeromorphicAt H a :=
    hsum.neg.div (AnalyticOnNhd.eval_polynomial q a trivial).meromorphicAt
  obtain ⟨B, hB, hBa, hBP⟩ := local_power_branch hn ha
  have hHB : MeromorphicAt H (B (a ^ n)) := hBa.symm ▸ hH
  have hcomp : MeromorphicAt (H ∘ B) (a ^ n) := hHB.comp_analyticAt (g := B) hB
  let bad := (fun z : ℂ => z ^ n) '' {z | q.IsRoot z}
  have hbad : bad.Finite := (Polynomial.finite_setOfPred_isRoot hq).image _
  have hcut : (bad \ {a ^ n})ᶜ ∈ 𝓝 (a ^ n) := hbad.sdiff.isClosed.compl_mem_nhds (by simp)
  have hne : ∀ᶠ u in 𝓝 (a ^ n), u ≠ 0 :=
    isOpen_compl_singleton.mem_nhds (show a ^ n ∈ ({0} : Set ℂ)ᶜ from pow_ne_zero _ ha)
  let G (w : ℂ) := if w ∈ ball (0 : ℂ) 1 then f w else H (B w)
  refine ⟨G, hcomp.congr ?_, fun w hw => by simp only [G, ite_eq_left hw]⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hcut, mem_nhdsWithin_of_mem_nhds hne,
    self_mem_nhdsWithin]
    with w hw hw0 hwa
  by_cases hin : w ∈ ball (0 : ℂ) 1
  · change H (B w) = G w
    simp only [G, ite_eq_left hin, H]
    have hz : ‖B w‖ < 1 := by
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one hn.ne').mp
      simpa [← norm_pow, hBP w hw0] using (show ‖w‖ < 1 by simpa using hin)
    have hq' : q.eval (B w) ≠ 0 := fun h0 => hw ⟨⟨B w, h0, hBP w hw0⟩, hwa⟩
    have hvalues (i : ι) : g i (B w ^ e i) = f (B w ^ e i) := heq i (by
      rw [mem_ball, dist_zero_right, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (he i).ne')
    simp_rw [hvalues]
    apply (div_eq_iff hq').mpr
    have h := hrel (B w) (by simpa using hz)
    rw [hBP w hw0] at h
    linear_combination -h
  · simp only [Function.comp_apply, G, ite_eq_right hin]

private theorem boundary_of_finite {k d : ℕ} (hk : 2 ≤ k) (p : Fin d → Polynomial ℂ)
    {q : Polynomial ℂ} (hq : q ≠ 0) {f : ℂ → ℂ}
    (hrel : ∀ z ∈ ball (0 : ℂ) 1, (∑ i, (p i).eval z * f (z ^ k ^ i.val)) +
      q.eval z * f (z ^ k ^ d) = 0)
    (hfin : {a : ℂ | ‖a‖ = 1 ∧ ¬BoundaryExtension f a}.Finite) :
    ∀ a : ℂ, ‖a‖ = 1 → BoundaryExtension f a := by
  let E := {a : ℂ | ‖a‖ = 1 ∧ ¬BoundaryExtension f a}
  have hk' : 0 < k := by omega
  have hE := finite_exceptional_set_empty k d hk E hfin (by simp [E]) (by
    intro a he
    have hnorm := he.1
    rw [norm_pow] at hnorm
    have ha : ‖a‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_pos hk' d).ne').mp
      (by simpa using hnorm)
    by_contra! h
    apply he.2
    refine boundary_solves_top (norm_ne_zero_iff.mp (by simp [ha])) (pow_pos hk' _)
      (fun _ => pow_pos hk' _) p hq hrel ?_
    intro i
    by_contra hh
    exact h i.val i.isLt ⟨by simp [norm_pow, ha], hh⟩)
  intro a ha
  by_contra hh
  have hx : a ∈ E := ⟨ha, hh⟩
  simp [hE] at hx

-- Use half-radius balls to glue the charts. If two meet, the center of the smaller
-- lies in both original balls, so their overlap meets the open unit disk.
private theorem circle_glue {f : ℂ → ℂ} (hf : MeromorphicNFOn f (ball 0 1))
    (he : ∀ a : ℂ, ‖a‖ = 1 → BoundaryExtension f a) : ∃ R : ℝ, 1 < R ∧ Continues f R := by
  classical
  let D := ball (0 : ℂ) 1
  let K := closedBall (0 : ℂ) 1
  have hcl : closure D = K := closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)
  have hchart (a : K) : ∃ r : ℝ, 0 < r ∧ ∃ g : ℂ → ℂ, MeromorphicNFOn g (ball a.val r) ∧
      EqOn g f (ball a.val r ∩ D) := by
    have ha : ‖a.val‖ ≤ 1 := by simpa only [K, mem_closedBall, dist_zero_right] using a.property
    rcases lt_or_eq_of_le ha with h | h
    · have hd : a.val ∈ D := by simpa [D] using h
      obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hd)
      exact ⟨r, hr, f, fun _ hz => hf (hs hz), fun _ _ => rfl⟩
    obtain ⟨v, hv, hvf⟩ := he _ h
    have hvnear : ∀ᶠ y in 𝓝 a.val, MeromorphicAt v y := by
      filter_upwards [eventually_nhdsWithin_iff.mp hv.eventually_analyticAt] with y hy
      by_cases hya : y = a.val
      · exact hya ▸ hv
      · exact (hy hya).meromorphicAt
    obtain ⟨r, hr, hm⟩ := Metric.eventually_nhds_iff.mp hvnear
    let U := ball a.val r
    have hmu : MeromorphicOn v U := fun z hz => hm hz
    let g := toMeromorphicNFOn v U
    have hg : MeromorphicNFOn g U := meromorphicNFOn_toMeromorphicNFOn v U
    refine ⟨r, hr, g, hg, ?_⟩
    intro z hz
    have hvf' : v =ᶠ[𝓝 z] f := (isOpen_ball.eventually_mem hz.2).mono fun _ hx => hvf hx
    exact (((hg hz.1).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf hz.2)).mp
      ((hmu.toMeromorphicNFOn_eq_self_on_nhdsNE hz.1).trans
        (hvf'.filter_mono nhdsWithin_le_nhds))).eq_of_nhds
  choose r hr g hg hgf using hchart
  let V (a : K) := ball a.val (r a / 2)
  let U := ⋃ a : K, V a
  have hU : IsOpen U := isOpen_iUnion (fun _ => isOpen_ball)
  have hK : K ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr _))⟩
  have hsub (a : K) : V a ⊆ ball a.val (r a) := ball_subset_ball (by linarith [hr a])
  have hmatch (a b : K) {z : ℂ} (haz : z ∈ V a) (hbz : z ∈ V b) : g a z = g b z := by
    let W := ball a.val (r a) ∩ ball b.val (r b)
    have hopen : IsOpen W := isOpen_ball.inter isOpen_ball
    have hdist := dist_triangle a.val z b.val
    rw [dist_comm a.val z] at hdist
    have hab : dist a.val b.val < r a / 2 + r b / 2 :=
      lt_of_le_of_lt hdist (add_lt_add (mem_ball.mp haz) (mem_ball.mp hbz))
    have hmeet : ∃ x ∈ K, x ∈ W := by
      by_cases h : r a ≤ r b
      · exact ⟨a.val, a.property, mem_ball_self (hr _), mem_ball.mpr (by linarith)⟩
      · exact ⟨b.val, b.property, mem_ball.mpr (by rw [dist_comm]; linarith), mem_ball_self (hr _)⟩
    obtain ⟨x, hx, hxW⟩ := hmeet
    rw [← hcl, _root_.mem_closure_iff] at hx
    obtain ⟨t, htW, htD⟩ := hx W hopen hxW
    have heq : g a =ᶠ[𝓝 t] g b := by
      filter_upwards [hopen.eventually_mem htW, isOpen_ball.eventually_mem htD] with w hw hd
      exact (hgf a ⟨hw.1, hd⟩).trans (hgf b ⟨hw.2, hd⟩).symm
    exact nf_identity ((convex_ball a.val (r a)).inter (convex_ball b.val (r b))).isPreconnected
      (fun _ hw => hg a hw.1) (fun _ hw => hg b hw.2) htW heq ⟨hsub a haz, hsub b hbz⟩
  let G (z : ℂ) := if hz : ∃ a, z ∈ V a then g hz.choose z else 0
  have hloc {a : K} {z : ℂ} (hz : z ∈ V a) : G =ᶠ[𝓝 z] g a := by
    filter_upwards [isOpen_ball.eventually_mem hz] with w hw
    have hwi : ∃ b, w ∈ V b := ⟨a, hw⟩
    simpa only [G, dite_eq_left hwi] using hmatch hwi.choose a hwi.choose_spec hw
  have hGU : MeromorphicNFOn G U := by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    exact (meromorphicNFAt_congr (hloc ha)).mpr (hg a (hsub a ha))
  have hGf : G =ᶠ[𝓝 0] f := by
    have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
    filter_upwards [isOpen_ball.eventually_mem h0] with z hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hK (ball_subset_closedBall hz))
    exact (hloc ha).eq_of_nhds.trans (hgf a ⟨hsub a ha, hz⟩)
  let S := closedBall (0 : ℂ) 2 \ U
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ :=
      ((isCompact_closedBall (0 : ℂ) 2).diff hU).exists_isMinOn hs continuous_norm.continuousOn
    have hR : 1 < ‖z‖ := lt_of_not_ge (fun hn => hz.2 (hK (by simpa [K] using hn)))
    refine ⟨‖z‖, hR, G, ?_, hGf⟩
    intro w hw
    apply hGU
    by_contra hn
    have hw' : ‖w‖ < ‖z‖ := by simpa using hw
    have hz' : ‖z‖ ≤ 2 := by simpa using hz.1
    exact hw'.not_ge (hmin (show w ∈ S from ⟨by simpa using hw'.le.trans hz', hn⟩))
  · refine ⟨2, by norm_num, G, ?_, hGf⟩
    intro w hw
    exact hGU (by by_contra hn; exact hs ⟨w, ball_subset_closedBall hw, hn⟩)

private def grid (m L : ℕ) := (univ : Finset (Fin (m + 1))) ×ˢ range (L + 1)

private noncomputable def odeWeight {m : ℕ} (p : Fin (m + 1) → Polynomial ℂ) (L : ℕ) : ℝ :=
  ∑ a ∈ grid m L, ‖(p a.1).coeff a.2‖

private theorem poly_grid {L : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ L) : p.toPowerSeries =
    ∑ r ∈ range (L + 1), PowerSeries.C (p.coeff r) * PowerSeries.X ^ r := by
  classical
  have hd : p.support ⊆ range (L + 1) := by
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp _ hr).trans hp))
  have he := p.as_sum_support_C_mul_X_pow
  calc p.toPowerSeries = (∑ r ∈ p.support, Polynomial.C (p.coeff r) *
      Polynomial.X ^ r : Polynomial ℂ).toPowerSeries :=
        congrArg Polynomial.toPowerSeries he
    _ = ∑ r ∈ p.support, PowerSeries.C (p.coeff r) * PowerSeries.X ^ r := by
      generalize p.support = S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp only [sum_insert ha, Polynomial.coe_add, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, ih]
    _ = _ := sum_subset hd (fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi])

private theorem asc_bound {j m r n : ℕ} (hj : j ≤ m) :
    (n - r + 1).ascFactorial j ≤ (n + 1).ascFactorial m := by
  apply (Nat.ascFactorial_le j (show n - r + 1 ≤ n + 1 by omega)).trans
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j + (d + 1) = (j + d).succ by omega, Nat.ascFactorial_succ]
    exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))

-- The top derivative at order n carries the factor (n + 1)⋯(n + m). Every other
-- term has a factorial factor no larger than this one and involves a strictly earlier coefficient.
private theorem ode_geometric {m L : ℕ} (p : Fin (m + 1) → Polynomial ℂ)
    (hp : ∀ i, (p i).natDegree ≤ L) (F : PowerSeries ℂ)
    (h : ∑ i, (p i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0)
    {B : ℝ} (ht : 0 < ‖(p (Fin.last m)).coeff 0‖)
    (hW : odeWeight p L ≤ B * ‖(p (Fin.last m)).coeff 0‖) :
    ∃ C : ℝ, ∀ j, ‖PowerSeries.coeff j F‖ ≤ C * B ^ j := by
  classical
  have hB : 1 ≤ B := by
    have h1 : ‖(p (Fin.last m)).coeff 0‖ ≤ odeWeight p L := by
      unfold odeWeight
      exact single_le_sum (f := fun a : Fin (m + 1) × ℕ => ‖(p a.1).coeff a.2‖)
        (fun _ _ => norm_nonneg _) (a := ((Fin.last m, 0) : Fin (m + 1) × ℕ)) (by simp [grid])
    exact le_of_mul_le_mul_right (by linarith : 1 * ‖(p (Fin.last m)).coeff 0‖ ≤ B * _) ht
  let c := fun j => PowerSeries.coeff j F
  let s := grid m L
  let top : Fin (m + 1) × ℕ := (Fin.last m, 0)
  let q (a : Fin (m + 1) × ℕ) := (p a.1).coeff a.2
  have htop : top ∈ s := by simp [s, grid, top]
  let C := ∑ i ∈ range (m + 1), ‖c i‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, ?_⟩
  intro j
  change ‖c j‖ ≤ C * B ^ j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hsmall : j ≤ m
    · exact (single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hsmall))).trans
          (le_mul_of_one_le_right hC (one_le_pow₀ hB))
    let n := j - m
    have hj : n + m = j := Nat.sub_add_cancel (by omega)
    let A : ℝ := (n + 1).ascFactorial m
    have hA : 0 < A := by dsimp only [A]; exact_mod_cast Nat.ascFactorial_pos n m
    let v (a : Fin (m + 1) × ℕ) : ℂ := if a.2 ≤ n then
      ((n - a.2 + 1).ascFactorial a.1.val : ℕ) * c (n - a.2 + a.1.val) else 0
    have he : ∑ a ∈ s, q a * v a = 0 := by
      have hh := congrArg (PowerSeries.coeff (R := ℂ) n) h
      simp only [map_sum, map_zero] at hh
      simp only [s, grid, Finset.sum_product]
      apply Eq.trans _ hh
      apply sum_congr rfl
      intro i _
      rw [poly_grid (p i) (hp i), sum_mul, map_sum]
      apply sum_congr rfl
      intro r _
      simp only [q, v, mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_iterate_derivative, c]
    have hlow (a : Fin (m + 1) × ℕ) (ha : a ∈ s.erase top) : ‖v a‖ ≤ A * (C * B ^ (j - 1)) := by
      dsimp only [v]
      split_ifs with hr
      · have hne := (mem_erase.mp ha).1
        have hlt : n - a.2 + a.1.val < j := by
          have hm := a.1.isLt
          by_contra! hge
          apply hne
          exact Prod.ext (Fin.ext (by change a.1.val = m; omega)) (by change a.2 = 0; omega)
        rw [norm_mul, Complex.norm_natCast]
        apply mul_le_mul
          (by
            dsimp only [A]
            exact_mod_cast asc_bound (n := n) (r := a.2) (Nat.le_of_lt_succ a.1.isLt))
          ((ih _ hlt).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hC))
          (norm_nonneg _) hA.le
      · rw [norm_zero]; positivity
    have hi := isolate htop q v he _ hlow
    have hs : (∑ a ∈ s.erase top, ‖q a‖) ≤ odeWeight p L := sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) (fun i _ _ => norm_nonneg _)
    have htval : ‖v top‖ = A * ‖c j‖ := by simp [v, top, hj, A]
    rw [htval] at hi
    have hBp : 0 ≤ C * B ^ (j - 1) := by positivity
    have hh := hi.trans (mul_le_mul_of_nonneg_right (hs.trans hW) (mul_nonneg hA.le hBp))
    have hp' : B ^ (j - 1) * B = B ^ j := by rw [← pow_succ, show j - 1 + 1 = j by omega]
    change ‖(p (Fin.last m)).coeff 0‖ * (A * ‖c j‖) ≤
      (B * ‖(p (Fin.last m)).coeff 0‖) * (A * (C * B ^ (j - 1))) at hh
    apply (mul_le_mul_iff_right₀ (mul_pos ht hA)).mp
    calc (‖(p (Fin.last m)).coeff 0‖ * A) * ‖c j‖ ≤
        (B * ‖(p (Fin.last m)).coeff 0‖) * (A * (C * B ^ (j - 1))) := by
          linarith only [hh, mul_assoc ‖(p (Fin.last m)).coeff 0‖ A ‖c j‖]
      _ = _ := by rw [← hp']; ring

private theorem represents_inj {F : PowerSeries ℂ} {f : ℂ → ℂ} (h : Represents F f)
    (he : f =ᶠ[𝓝 0] 0) : F = 0 := by
  have hz : Represents (0 : PowerSeries ℂ) 0 := by simp [Represents]
  have hh := ((represents_iff ..).mp h).eq_formalMultilinearSeries_of_eventually
    ((represents_iff ..).mp hz) he
  ext n
  simpa only [scalarSeries, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hh

private theorem shift_derivs (f : ℂ → ℂ) (t : ℂ) (n : ℕ) :
    (deriv : (ℂ → ℂ) → ℂ → ℂ)^[n] (fun z => f (t + z)) = fun z =>
      (deriv : (ℂ → ℂ) → ℂ → ℂ)^[n] f (t + z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    ext z
    exact deriv_comp_const_add _ _ _

private theorem center_ode {t : ℂ} {g : ℂ → ℂ} (ht : AnalyticAt ℂ g t) (m : ℕ)
    (q : ℕ → Polynomial ℂ)
    (he : (∑ j ∈ range (m + 1), (q j).eval * (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] g) =ᶠ[𝓝[≠] t] 0) :
    ∃ F : PowerSeries ℂ, Represents F (fun z => g (t + z)) ∧ ∑ i : Fin (m + 1),
      (Polynomial.taylor t (q i.val)).toPowerSeries *
        (⇑(PowerSeries.derivative))^[i.val] F = 0 := by
  classical
  obtain ⟨p, hp⟩ := ht
  let F := PowerSeries.mk (fun n => p.coeff n)
  have hF : Represents F (fun z => g (t + z)) := by
    simpa only [Represents, F, PowerSeries.coeff_mk, smul_eq_mul, mul_comm]
      using hasFPowerSeriesAt_iff.mp hp
  refine ⟨F, hF, ?_⟩
  let D := fun j => (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] g
  have han (j : ℕ) : AnalyticAt ℂ (D j) t := by
    induction j with
    | zero => exact hp.analyticAt
    | succ j ih => simpa only [D, Function.iterate_succ_apply'] using ih.deriv
  have hsum : AnalyticAt ℂ (∑ j ∈ range (m + 1), (q j).eval * D j) t :=
    Finset.analyticAt_sum _ (fun j _ => (AnalyticOnNhd.eval_polynomial (q j) t trivial).mul (han j))
  have he' := (hsum.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (show AnalyticAt ℂ (0 : ℂ → ℂ) t from analyticAt_const).meromorphicNFAt).mp he
  have hi (i : Fin (m + 1)) :=
    represents_poly_mul (represents_iter_deriv hF i.val) (Polynomial.taylor t (q i.val))
  apply represents_inj (represents_sum univ (fun i _ => hi i))
  have htend : Tendsto (fun z : ℂ => t + z) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun z : ℂ => t + z) := by fun_prop
    simpa only [add_zero] using hc.tendsto 0
  filter_upwards [htend.eventually he'] with z hz
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, D] at hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  simpa only [Finset.sum_apply, Pi.zero_apply, shift_derivs, Polynomial.taylor_eval,
    add_comm z t] using hz

private theorem extends_of_coeff_bound {g : ℂ → ℂ} (hg : MeromorphicNFOn g (ball 0 1))
    {a t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) {B C : ℝ} (hB : 0 < B)
    (ha : dist a t < B⁻¹) {F : PowerSeries ℂ} (hF : Represents F (fun z => g (t + z)))
    (hb : ∀ n, ‖PowerSeries.coeff n F‖ ≤ C * B ^ n) : BoundaryExtension g a := by
  classical
  let p := scalarSeries F
  let r : NNReal := ⟨B⁻¹, by positivity⟩
  have hr : 0 < (r : ENNReal) := by exact_mod_cast (show 0 < r from inv_pos.mpr (by linarith))
  have hrad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    simp only [p, scalarSeries, FormalMultilinearSeries.ofScalars_norm]
    change ‖PowerSeries.coeff n F‖ * B⁻¹ ^ n ≤ C
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos (by linarith) _)).mpr (hb n)
  let shift (z : ℂ) := z - t
  let G (z : ℂ) := p.sum (shift z)
  let U := ball t B⁻¹
  have hU (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ G z := by
    have hh : z - t ∈ Metric.eball (0 : ℂ) (r : ENNReal) := by
      rw [Metric.eball_coe, mem_ball, dist_zero_right]
      change ‖z - t‖ < B⁻¹
      simpa only [dist_eq_norm] using (mem_ball.mp hz)
    have hval : AnalyticAt ℂ p.sum (shift z) :=
      (p.hasFPowerSeriesOnBall (hr.trans_le hrad)).analyticAt_of_mem
        (Metric.eball_subset_eball hrad hh)
    have hshift : AnalyticAt ℂ shift z := analyticAt_id.sub analyticAt_const
    exact hval.comp hshift
  have htU : t ∈ U := mem_ball_self (inv_pos.mpr (by linarith))
  have hloc : G =ᶠ[𝓝 t] g := by
    have hs := realize hB hb
    have hsub : Tendsto (fun z : ℂ => z - t) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ => z - t) := by fun_prop
      simpa only [sub_self] using hc.tendsto t
    filter_upwards [hsub.eventually hs, hsub.eventually hF] with z h1 h2
    simpa [G, p] using h1.unique h2
  have hag : EqOn G g (U ∩ ball 0 1) := nf_identity
    ((convex_ball t B⁻¹).inter (convex_ball (0 : ℂ) 1)).isPreconnected
    (fun z hz => (hU z hz.1).meromorphicNFAt) (fun _ hz => hg hz.2) ⟨htU, ht⟩ hloc
  let H (z : ℂ) := if z ∈ ball (0 : ℂ) 1 then g z else G z
  refine ⟨H, (hU a ha).meromorphicAt.congr ?_, fun z hz => by simp only [H, ite_eq_left hz]⟩
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [isOpen_ball.eventually_mem (show a ∈ U from ha)] with z hz
  by_cases h : z ∈ ball (0 : ℂ) 1
  · simpa only [H, ite_eq_left h] using hag ⟨hz, h⟩
  · simp only [H, ite_eq_right h]

-- The majorant base is uniform near the ordinary point, although its multiplicative
-- constant depends on the center. Choose an interior center closer than the uniform radius.
private theorem ordinary_point (g : ℂ → ℂ) (m : ℕ) (q : ℕ → Polynomial ℂ)
    (hg : MeromorphicNFOn g (ball 0 1))
    (he : ∀ x ∈ ball (0 : ℂ) 1, (∑ j ∈ range (m + 1), (q j).eval *
      (deriv : (ℂ → ℂ) → ℂ → ℂ)^[j] g) =ᶠ[𝓝[≠] x] 0) (a : ℂ) (ha : ‖a‖ = 1)
    (hnz : (q m).eval a ≠ 0) : BoundaryExtension g a := by
  classical
  let P (t : ℂ) (i : Fin (m + 1)) := Polynomial.taylor t (q i.val)
  let L := univ.sup (fun i : Fin (m + 1) => (q i.val).natDegree)
  have hL (t : ℂ) (i : Fin (m + 1)) : (P t i).natDegree ≤ L := by
    simpa [P, Polynomial.natDegree_taylor] using
      (le_sup (f := fun i : Fin (m + 1) => (q i.val).natDegree) (mem_univ i))
  let W (t : ℂ) := odeWeight (P t) L
  let A (t : ℂ) := ‖(q m).eval t‖
  have htop (t : ℂ) : ‖(P t (Fin.last m)).coeff 0‖ = A t := by simp [P, A]
  have hA : Continuous A := (q m).continuous.norm
  have hW : Continuous W := by
    unfold W odeWeight
    apply continuous_finsetSum
    intro i _
    simp only [P, Polynomial.taylor_coeff]
    exact (Polynomial.continuous _).norm
  have hpos : 0 < A a := norm_pos_iff.mpr hnz
  have hnW : 0 ≤ W a := sum_nonneg fun _ _ => norm_nonneg _
  let B := W a / A a + 2
  have hB : 1 ≤ B := by dsimp [B]; linarith [div_nonneg hnW hpos.le]
  have hlt : W a < B * A a := by dsimp [B]; field_simp; linarith
  have hnear := (isOpen_lt hW (continuous_const.mul hA)).mem_nhds hlt
  have hpos' := (isOpen_lt continuous_const hA).mem_nhds hpos
  have hp : {x ∈ ball (0 : ℂ) 1 | meromorphicOrderAt g x < 0}.Finite :=
    finite_ode_poles _ g m q (fun h0 => hnz (by rw [h0, Polynomial.eval_zero])) he
  have havo := hp.isClosed.compl_mem_nhds (x := a) (by simp [ha])
  have hcl : a ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    simpa using ha.le
  have hchoose : ∀ᶠ t in 𝓝 a, (W t < B * A t ∧ 0 < A t) ∧
      t ∉ {x ∈ ball (0 : ℂ) 1 | meromorphicOrderAt g x < 0} ∧ dist a t < B⁻¹ := by
    filter_upwards [hnear, hpos', havo, ball_mem_nhds a (inv_pos.mpr (by linarith : 0 < B))]
      with t hw hp' hf ht
    exact ⟨⟨hw, hp'⟩, hf, by simpa only [mem_ball, dist_comm] using ht⟩
  obtain ⟨t, hW', ht⟩ := (mem_closure_iff_nhds.mp hcl) _ hchoose
  have han := ((hg ht).meromorphicOrderAt_nonneg_iff_analyticAt).mp
    (not_lt.mp (fun hn => hW'.2.1 ⟨ht, hn⟩))
  obtain ⟨F, hF, hODE⟩ := center_ode han m q (he t ht)
  obtain ⟨C, hb⟩ := ode_geometric (P t) (hL t) F hODE ((htop t).symm ▸ hW'.1.2)
    (by rw [htop]; exact hW'.1.1.le)
  exact extends_of_coeff_bound hg ht (by linarith) hW'.2.2 hF hb

private theorem boundary_mul {g : ℂ → ℂ} {a : ℂ} (h : BoundaryExtension g a) (Q : Polynomial ℂ) :
    BoundaryExtension (fun z => Q.eval z * g z) a := by
  obtain ⟨v, hv, he⟩ := h
  exact ⟨fun z => Q.eval z * v z, (AnalyticOnNhd.eval_polynomial Q a trivial).meromorphicAt.mul hv,
    fun z hz => congrArg (Q.eval z * ·) (he hz)⟩

private theorem boundary_all_of_mahler {k d : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1) → Polynomial ℂ)
    (hnz : ∃ i, p i ≠ 0) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hrel : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ i, (p i).eval z * f (z ^ k ^ i.val)) = 0)
    (hfin : {a : ℂ | ‖a‖ = 1 ∧ ¬BoundaryExtension f a}.Finite) :
    ∀ a : ℂ, ‖a‖ = 1 → BoundaryExtension f a := by
  classical
  let D := ball (0 : ℂ) 1
  let s := activeCoeffs p
  obtain ⟨t, ht, hmax⟩ := exists_max_image s Fin.val (active_nonempty hnz)
  let b (j : ℕ) := if hj : j < d + 1 then p ⟨j, hj⟩ else 0
  have ht' : b t.val ≠ 0 := by
    simp only [b, dite_eq_left t.isLt]
    simpa [s, activeCoeffs] using ht
  have han (i : Fin (d + 1)) : AnalyticOnNhd ℂ
      (fun z : ℂ => (p i).eval z * f (z ^ k ^ i.val)) D := by
    intro z hz
    apply (AnalyticOnNhd.eval_polynomial (p i) z trivial).mul
    have hmem : z ^ k ^ i.val ∈ D := by
      rw [mem_ball, dist_zero_right, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa [D] using hz) (pow_ne_zero _ (by omega))
    let power (u : ℂ) := u ^ k ^ i.val
    have houter : AnalyticAt ℂ f (power z) := hf _ hmem
    have hinner : AnalyticAt ℂ power z := analyticAt_id.pow _
    exact houter.comp hinner
  have hall : EqOn (∑ i, fun z : ℂ => (p i).eval z * f (z ^ k ^ i.val)) 0 D := by
    have hzero : MeromorphicNFOn (0 : ℂ → ℂ) D := fun z _ =>
      (show AnalyticAt ℂ (0 : ℂ → ℂ) z from analyticAt_const).meromorphicNFAt
    apply nf_identity (convex_ball (0 : ℂ) 1).isPreconnected _ hzero (mem_ball_self one_pos)
    · filter_upwards [hrel] with z hz
      simpa only [Finset.sum_apply, Pi.zero_apply] using hz
    · intro z hz
      exact (Finset.analyticAt_sum _ (fun i _ => han i z hz)).meromorphicNFAt
  apply boundary_of_finite hk (fun i : Fin t.val => b i.val) ht' _ hfin
  intro z hz
  let B (j : ℕ) := (b j).eval z * f (z ^ k ^ j)
  change (∑ i : Fin t.val, B i.val) + B t.val = 0
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_succ]
  have he : (∑ j ∈ range (t.val + 1), B j) = ∑ j ∈ range (d + 1), B j := by
    apply sum_subset (range_mono (by omega : t.val + 1 ≤ d + 1))
    intro j hj hj'
    have hjd := mem_range.mp hj
    have htj : t.val < j := by have := mt Finset.mem_range.mpr hj'; omega
    have hp : p ⟨j, hjd⟩ = 0 := by
      by_contra hn
      exact htj.not_ge (hmax ⟨j, hjd⟩ (by simpa [s, activeCoeffs] using hn))
    simp only [B, b, dite_eq_left hjd, hp, Polynomial.eval_zero, zero_mul]
  rw [he, ← Fin.sum_univ_eq_sum_range]
  simpa only [B, b, dite_eq_left (Fin.isLt _), Finset.sum_apply, Pi.zero_apply] using hall hz

-- Clear poles on the unit disk before propagating the pointwise Mahler relation,
-- then divide by the clearing polynomial and normalize at the origin.
private theorem finish_circle {k d m : ℕ} (hk : 2 ≤ k) (p : Fin (d + 1) → Polynomial ℂ)
    (hnz : ∃ i, p i ≠ 0) {F : PowerSeries ℂ}
    (h : ∑ i, (p i).toPowerSeries * PowerSeries.subst (PowerSeries.X ^ k ^ i.val) F = 0)
    (q : Fin (m + 1) → Polynomial ℂ) (hq : ∃ i, q i ≠ 0)
    (hODE : ∑ i, (q i).toPowerSeries * (⇑(PowerSeries.derivative))^[i.val] F = 0) :
    ∃ R : ℝ, 1 < R ∧ Continues (scalarSeries F).sum R := by
  classical
  obtain ⟨C, B, _, hB, hb⟩ := mahler_coeff_geometric hk F p hnz h
  have hf := realize (by linarith) hb
  obtain ⟨g, hg, hgf⟩ := (continuation_ends hk p hnz hf h).1
  have hRep : Represents F g := by
    filter_upwards [hgf, hf] with z he hz
    simpa only [he] using hz
  obtain ⟨t, b, ht, hb_eq⟩ := ode_on_of_represents (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self one_pos) hRep hg q hq hODE
  have hfin := finite_ode_poles _ _ _ _ ht hb_eq
  obtain ⟨Q, hQ, hH⟩ := clear_poles hg hfin
  obtain ⟨r, hr, he⟩ := mahler_multiple (show 0 < k by omega) F p hnz h Q hQ
  let H (z : ℂ) := Q.eval z * g z
  have ha := boundary_all_of_mahler hk r hr hH
    (mahler_germ (show 0 < k by omega) r (represents_poly_mul hRep Q) he)
    (show {a : ℂ | ‖a‖ = 1 ∧ ¬BoundaryExtension H a}.Finite by
      apply (Polynomial.finite_setOfPred_isRoot ht).subset
      rintro a ⟨hu, hn⟩
      by_contra hnot
      exact hn (boundary_mul (ordinary_point g t b hg hb_eq a hu hnot) Q))
  obtain ⟨R, hR, G, hG, hGH⟩ := circle_glue (fun z hz => (hH z hz).meromorphicNFAt) ha
  let U := ball (0 : ℂ) R
  let v (z : ℂ) := G z / Q.eval z
  have hv : MeromorphicOn v U := fun z hz => (hG hz).meromorphicAt.div
    (AnalyticOnNhd.eval_polynomial Q z trivial).meromorphicAt
  let A := toMeromorphicNFOn v U
  have hA : MeromorphicNFOn A U := meromorphicNFOn_toMeromorphicNFOn v U
  have h0 : (0 : ℂ) ∈ U := mem_ball_self (by linarith)
  refine ⟨R, hR, A, hA, ?_⟩
  apply EventuallyEq.trans _ hgf
  apply ((hA h0).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (mem_ball_self one_pos))).mp
  apply (hv.toMeromorphicNFOn_eq_self_on_nhdsNE h0).trans
  have hone :=
    ((Polynomial.finite_setOfPred_isRoot hQ).sdiff (t := {(0 : ℂ)})).isClosed.compl_mem_nhds
    (x := (0 : ℂ)) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hone, self_mem_nhdsWithin,
    hGH.filter_mono nhdsWithin_le_nhds] with z hz hz0 heq
  have hqz : Q.eval z ≠ 0 := fun hzero => hz ⟨hzero, hz0⟩
  change G z / Q.eval z = g z
  rw [div_eq_iff hqz, heq, mul_comm]

/--
A `k`-Mahler power series over `ℂ` that is D-finite is a rational function.

Source: Jason P. Bell, Michael Coons, and Eric Rowland,
"The Rational-Transcendental Dichotomy of Mahler Functions,"
Journal of Integer Sequences 16 (2013), Article 13.2.10,
Theorem [Bézivin] (label Df), lines 163–164,
https://cs.uwaterloo.ca/journals/JIS/VOL16/Bell/bell2.tex

The `k`-Mahler functional equation is the source's equation (label F),
line 155; D-finiteness (homogeneous linear differential equation with
polynomial coefficients) is recalled on line 161. The Mahler side sums
`(p i) * F(X ^ k ^ i)` via power-series substitution; the D-finite side
sums `(q j) * F^{(j)}` via iterated derivatives; rationality is
`F * Q = P` for polynomials with `Q ≠ 0`.
-/
public theorem bezivin_mahler_dfinite_rational
    (k : ℕ) (hk : 2 ≤ k) (F : PowerSeries ℂ) :
    (∃ d : ℕ, ∃ p : Fin (d + 1) → Polynomial ℂ, (∃ i, p i ≠ 0) ∧
      ∑ i, (p i).toPowerSeries *
        PowerSeries.subst ((PowerSeries.X : PowerSeries ℂ) ^ k ^ i.val) F = 0) →
    (∃ d : ℕ, ∃ q : Fin (d + 1) → Polynomial ℂ, (∃ j, q j ≠ 0) ∧
      ∑ j, (q j).toPowerSeries * (⇑(PowerSeries.derivative))^[j.val] F = 0) →
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ F * Q.toPowerSeries = P.toPowerSeries := by
  rintro ⟨d,p,hp,hM⟩ ⟨m,q,hq,hD⟩
  exact rational_after_circle hk p hp hM q hq hD (finish_circle hk p hp hM q hq hD)


end MetaMathlibExt
