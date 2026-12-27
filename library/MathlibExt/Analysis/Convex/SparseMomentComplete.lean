/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import MathlibExt.Analysis.Convex.SparseMomentSDP
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Compactness.Compact
import MathlibExt.Analysis.Convex.SparseMomentAtoms

/-!
# Sharp breakpoint budgets and the geometry of sparse moments

Proves all five theorems from Z. Rosen, G. Scholten and C. Vinzant, *Sparse moments of univariate
step functions and allele frequency spectra*, arXiv:2012.14467v1, §§1, 2, 4:

* `stepMoments_eq_momentCone_iff` (Theorem 1.5 and Corollary 1.12)
* `properFace_isSimplicial` (Corollary 1.9)
* `monotoneStepMoments_eq_monotoneMoments_iff` (Propositions 2.4–2.5)
* `consecutiveMomentCone_eq_psd` (Theorem 4.1 / Schmüdgen Theorems 10.1–10.2)
* `image_consecutiveMomentCone` (Corollary 4.2)
-/

namespace SparseMoment

open MeasureTheory Set Filter Matrix Polynomial
open scoped Topology Pointwise

/-! ### Section 1: Descartes' rule of signs (with multiplicity) and Vandermonde independence -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff ℝ j) f s

/-- A real polynomial with support of size `n` has sum of root multiplicities on `(0, ∞)`
at most `n - 1`. For the zero polynomial every multiplicity is `0`, so the bound is trivial. -/
private theorem sum_rootMultiplicity_pos_le (p : Polynomial ℝ) :
    ∀ S : Finset ℝ, (∀ r ∈ S, 0 < r) →
      ∑ r ∈ S, p.rootMultiplicity r ≤ p.support.card - 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · intro S _; simp
  have hmain : ∀ n : ℕ, ∀ p : Polynomial ℝ, p ≠ 0 → p.support.card ≤ n →
      ∀ S : Finset ℝ, (∀ r ∈ S, 0 < r) →
        ∑ r ∈ S, p.rootMultiplicity r ≤ n - 1 := by
    intro n
    induction n with
    | zero =>
      intro p hp hcard
      have : p.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      exact absurd (Polynomial.support_eq_empty.mp this) hp
    | succ n ih =>
      intro p hp hcard S hSpos
      have hsupp_ne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
      let m := p.support.min' hsupp_ne
      let q : Polynomial ℝ := ∑ k ∈ p.support, Polynomial.monomial (k - m) (p.coeff k)
      have hq_mul : p = Polynomial.X ^ m * q := by
        ext j
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hj : m ≤ j
        · rw [ite_eq_left hj, coeff_finset_sum]
          by_cases hmem : j ∈ p.support
          · rw [Finset.sum_eq_single j]
            · simp [Polynomial.coeff_monomial]
            · intro k hk hkj
              have hkm : m ≤ k := Finset.min'_le _ _ hk
              rw [Polynomial.coeff_monomial]
              exact Finsupp.single_eq_of_ne (by omega)
            · intro h; exact absurd hmem h
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.notMem_support_iff.mp hmem
            · intro k hk
              have hkm : m ≤ k := Finset.min'_le _ _ hk
              rw [Polynomial.coeff_monomial]
              refine Finsupp.single_eq_of_ne fun heq => ?_
              have hkj : k = j := by omega
              exact hmem (hkj ▸ hk)
        · rw [ite_eq_right hj]
          by_contra hne
          have hmem : j ∈ p.support := Polynomial.mem_support_iff.mpr hne
          exact hj (Finset.min'_le _ _ hmem)
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq_mul; exact hp hq_mul
      have hmult_eq : ∀ r ∈ S, p.rootMultiplicity r = q.rootMultiplicity r := by
        intro r hr
        rw [hq_mul, Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero)
          hq_ne)]
        have hr0 : r ≠ 0 := (hSpos r hr).ne'
        have hX0 : (Polynomial.X ^ m : Polynomial ℝ).rootMultiplicity r = 0 := by
          simp [Polynomial.rootMultiplicity_eq_zero_iff, hr0]
        rw [hX0, zero_add]
      rw [Finset.sum_congr rfl hmult_eq]
      let R := S.filter (fun r => q.IsRoot r)
      have hsum_R : ∑ r ∈ S, q.rootMultiplicity r = ∑ r ∈ R, q.rootMultiplicity r := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h
        · rfl
        · exact Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr => absurd hr h
      rw [hsum_R]
      by_cases hR0 : R.card = 0
      · rw [Finset.card_eq_zero.mp hR0, Finset.sum_empty]; omega
      have hq_deriv_ne : q.derivative ≠ 0 := by
        intro h0
        have hqC : q = Polynomial.C (q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp h0)
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR0)
        have hrt : q.eval r = 0 := (Finset.mem_filter.mp hr).2
        rw [hqC, Polynomial.eval_C] at hrt
        rw [hrt, map_zero] at hqC
        exact hq_ne hqC
      have hq_supp_le : q.derivative.support.card ≤ n := by
        have hsub : q.derivative.support ⊆
            (p.support.erase m).image (fun k => k - m - 1) := by
          intro j hj
          have hcoeff : q.derivative.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
          rw [Polynomial.coeff_derivative] at hcoeff
          have hqcoeff : q.coeff (j + 1) ≠ 0 := fun h => hcoeff (by simp [h])
          have hpcoeff : p.coeff ((j + 1) + m) ≠ 0 := by
            rw [hq_mul, Polynomial.coeff_X_pow_mul]; exact hqcoeff
          have hmem : (j + 1) + m ∈ p.support := Polynomial.mem_support_iff.mpr hpcoeff
          refine Finset.mem_image.mpr ⟨(j + 1) + m, Finset.mem_erase.mpr ⟨by omega, hmem⟩, ?_⟩
          omega
        have hcard_erase : (p.support.erase m).card ≤ n := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ hsupp_ne)]
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_erase)
      let L := R.sort (· ≤ ·)
      have hL_len : L.length = R.card := Finset.length_sort _
      have hL_lt : ∀ i j : Fin L.length, i < j → L[i] < L[j] := by
        intro i j hij
        have hle : L[i] ≤ L[j] :=
          List.pairwise_iff_getElem.mp (R.pairwise_sort (· ≤ ·)) i.val j.val i.isLt j.isLt hij
        have hne : L[i] ≠ L[j] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff (R.sort_nodup (· ≤ ·))).mp heq
          exact hij.ne (Fin.ext this)
        exact lt_of_le_of_ne hle hne
      have hrolle : ∀ i : Fin (L.length - 1),
          ∃ c : ℝ, L[i.val]'(by have := i.isLt; omega) < c ∧
            c < L[i.val + 1]'(by have := i.isLt; omega) ∧ q.derivative.IsRoot c := by
        intro i
        have hi := i.isLt
        have ha_mem : L[i.val]'(by omega) ∈ R := (Finset.mem_sort _).mp (List.getElem_mem _)
        have hb_mem : L[i.val + 1]'(by omega) ∈ R := (Finset.mem_sort _).mp (List.getElem_mem _)
        have hlt : L[i.val]'(by omega) < L[i.val + 1]'(by omega) :=
          hL_lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp)
        have hfa : q.eval (L[i.val]'(by omega)) = 0 := (Finset.mem_filter.mp ha_mem).2
        have hfb : q.eval (L[i.val + 1]'(by omega)) = 0 := (Finset.mem_filter.mp hb_mem).2
        obtain ⟨c, ⟨hca, hcb⟩, hderiv⟩ := exists_deriv_eq_zero hlt
          q.continuous.continuousOn (hfa.trans hfb.symm)
        refine ⟨c, hca, hcb, ?_⟩
        rw [Polynomial.IsRoot.def, ← Polynomial.deriv]
        exact hderiv
      choose c hc_gt hc_lt hc_root using hrolle
      let B : Finset ℝ := Finset.univ.image c
      have hc_inj : Function.Injective c := by
        intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : i.val < j.val := hlt
          have h1 : L[i.val + 1]'(by omega) ≤ L[j.val]'(by omega) := by
            by_cases heq : i.val + 1 = j.val
            · simp [heq]
            · exact (hL_lt ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by simp; omega)).le
          linarith [hc_lt i, hc_gt j]
        · have hgt' : j.val < i.val := hgt
          have h1 : L[j.val + 1]'(by omega) ≤ L[i.val]'(by omega) := by
            by_cases heq : j.val + 1 = i.val
            · simp [heq]
            · exact (hL_lt ⟨j.val + 1, by omega⟩ ⟨i.val, by omega⟩ (by simp; omega)).le
          linarith [hc_lt j, hc_gt i]
      have hB_card : B.card = R.card - 1 := by
        rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin, hL_len]
      have hdisj : Disjoint R B := by
        rw [Finset.disjoint_left]
        intro r hr hB
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
        have hi := i.isLt
        have hrL : c i ∈ L := (Finset.mem_sort _).mpr hr
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hrL
        by_cases hji : j ≤ i.val
        · have : L[j]'hj ≤ L[i.val]'(by omega) := by
            rcases eq_or_lt_of_le hji with rfl | hlt
            · exact le_rfl
            · exact (hL_lt ⟨j, hj⟩ ⟨i.val, by omega⟩ hlt).le
          linarith [hc_gt i]
        · have : L[i.val + 1]'(by omega) ≤ L[j]'hj := by
            by_cases heq : i.val + 1 = j
            · simp [heq]
            · exact (hL_lt ⟨i.val + 1, by omega⟩ ⟨j, hj⟩ (by simp; omega)).le
          linarith [hc_lt i]
      have hRB_pos : ∀ r ∈ R ∪ B, 0 < r := by
        intro r hr
        rcases Finset.mem_union.mp hr with hR | hB
        · exact hSpos r (Finset.mem_filter.mp hR).1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
          have hi := i.isLt
          have ha_mem : L[i.val]'(by omega) ∈ R := (Finset.mem_sort _).mp (List.getElem_mem _)
          exact (hSpos _ (Finset.mem_filter.mp ha_mem).1).trans (hc_gt i)
      have hih := ih q.derivative hq_deriv_ne hq_supp_le (R ∪ B) hRB_pos
      rw [Finset.sum_union hdisj] at hih
      have hR_le : ∑ r ∈ R, (q.rootMultiplicity r - 1) ≤
          ∑ r ∈ R, q.derivative.rootMultiplicity r :=
        Finset.sum_le_sum fun r _ =>
          Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero q r
            hq_deriv_ne
      have hB_le : B.card ≤ ∑ r ∈ B, q.derivative.rootMultiplicity r := by
        calc B.card = ∑ _r ∈ B, 1 := by simp
          _ ≤ ∑ r ∈ B, q.derivative.rootMultiplicity r := by
            refine Finset.sum_le_sum fun r hr => ?_
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
            exact (Polynomial.rootMultiplicity_pos hq_deriv_ne).mpr (hc_root i)
      have hR_ge1 : ∀ r ∈ R, 1 ≤ q.rootMultiplicity r := fun r hr =>
        (Polynomial.rootMultiplicity_pos hq_ne).mpr (Finset.mem_filter.mp hr).2
      have hsum_sub : ∑ r ∈ R, q.rootMultiplicity r =
          (∑ r ∈ R, (q.rootMultiplicity r - 1)) + R.card := by
        have h1 : ∀ r ∈ R, q.rootMultiplicity r = (q.rootMultiplicity r - 1) + 1 :=
          fun r hr => (Nat.sub_add_cancel (hR_ge1 r hr)).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hR_pos : 1 ≤ R.card := Nat.pos_of_ne_zero hR0
      have hn1 : 1 ≤ n := by
        have h1 : 1 ≤ q.derivative.support.card :=
          Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hq_deriv_ne)
        omega
      omega
  exact hmain p.support.card p hp le_rfl

/-- Sparse polynomial associated to a functional `c : A → ℝ`, shifted by `min' A`. -/
private noncomputable def shiftedPoly (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) :
    Polynomial ℝ :=
  ∑ a : A, Polynomial.monomial (a.val - A.min' hA) (c a)

/-- The shifted monomial vector `w_A(t) = (t^{a - min' A})_{a ∈ A}`. -/
private noncomputable def shiftedCurve (A : Finset ℕ) (hA : A.Nonempty) (t : ℝ) : A → ℝ :=
  fun a => t ^ (a.val - A.min' hA)

private lemma eval_shiftedPoly (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) (t : ℝ) :
    (shiftedPoly A hA c).eval t = ∑ a : A, c a * t ^ (a.val - A.min' hA) := by
  change (Polynomial.evalRingHom t) (∑ a : A, Polynomial.monomial (a.val - A.min' hA) (c a)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (Polynomial.monomial (a.val - A.min' hA) (c a)).eval t = _
  rw [Polynomial.eval_monomial]

private lemma coeff_shiftedPoly (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) (a : A) :
    (shiftedPoly A hA c).coeff (a.val - A.min' hA) = c a := by
  rw [shiftedPoly, coeff_finset_sum]
  rw [Finset.sum_eq_single a]
  · simp [Polynomial.coeff_monomial]
  · intro b _ hba
    have ha := A.min'_le a.val a.property
    have hb := A.min'_le b.val b.property
    rw [Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne fun heq => hba (Subtype.ext (by omega))
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma shiftedPoly_eval_eq_sum (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) (t : ℝ) :
    (shiftedPoly A hA c).eval t = ∑ a : A, c a * shiftedCurve A hA t a := by
  dsimp only [shiftedPoly, shiftedCurve]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

private lemma shiftedPoly_ne_zero (A : Finset ℕ) (hA : A.Nonempty) {c : A → ℝ} (hc : c ≠ 0) :
    shiftedPoly A hA c ≠ 0 := by
  intro h0
  apply hc
  funext a
  rw [← coeff_shiftedPoly A hA c a, h0, Polynomial.coeff_zero]
  rfl

private lemma shiftedPoly_support_subset (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) :
    (shiftedPoly A hA c).support ⊆ A.image (fun n => n - A.min' hA) := by
  intro k hk
  have hne : (shiftedPoly A hA c).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  rw [shiftedPoly, coeff_finset_sum] at hne
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Polynomial.coeff_monomial] at ha
  have hka : a.val - A.min' hA = k := by
    by_contra h; exact ha (Finsupp.single_eq_of_ne (Ne.symm h))
  exact Finset.mem_image.mpr ⟨a.val, a.property, hka⟩

private lemma shiftedPoly_support_card_le (A : Finset ℕ) (hA : A.Nonempty) (c : A → ℝ) :
    (shiftedPoly A hA c).support.card ≤ A.card :=
  (Finset.card_le_card (shiftedPoly_support_subset A hA c)).trans Finset.card_image_le

/-- Index bound for a nonzero shifted sparse polynomial on `[0, ∞)`: counting `0` as `1` if it is
a root plus all positive roots with multiplicity gives at most `A.card - 1`. -/
private theorem shiftedPoly_root_index_le (A : Finset ℕ) (hA : A.Nonempty) {c : A → ℝ}
    (hc : c ≠ 0) (S : Finset ℝ) :
    (∑ r ∈ S.filter (fun r => 0 < r), (shiftedPoly A hA c).rootMultiplicity r) +
      (if (0 : ℝ) ∈ S ∧ (shiftedPoly A hA c).IsRoot 0 then 1 else 0) ≤ A.card - 1 := by
  have hp : shiftedPoly A hA c ≠ 0 := shiftedPoly_ne_zero A hA hc
  have hcard : (shiftedPoly A hA c).support.card ≤ A.card := shiftedPoly_support_card_le A hA c
  by_cases h0 : (0 : ℝ) ∈ S ∧ (shiftedPoly A hA c).IsRoot 0
  · rw [ite_eq_left h0]
    have hc0 : (shiftedPoly A hA c).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0.2
    have h0_not_mem : 0 ∉ (shiftedPoly A hA c).support := Polynomial.notMem_support_iff.mpr hc0
    have h0_in_img : 0 ∈ A.image (fun n => n - A.min' hA) :=
      Finset.mem_image.mpr ⟨A.min' hA, A.min'_mem hA, Nat.sub_self _⟩
    have hsub : (shiftedPoly A hA c).support ⊆ (A.image (fun n => n - A.min' hA)).erase 0 :=
      fun k hk => Finset.mem_erase.mpr ⟨fun h => h0_not_mem (h ▸ hk),
        shiftedPoly_support_subset A hA c hk⟩
    have hsupp_le : (shiftedPoly A hA c).support.card ≤ A.card - 1 := by
      calc (shiftedPoly A hA c).support.card
          ≤ ((A.image (fun n => n - A.min' hA)).erase 0).card := Finset.card_le_card hsub
        _ = (A.image (fun n => n - A.min' hA)).card - 1 := Finset.card_erase_of_mem h0_in_img
        _ ≤ A.card - 1 := Nat.sub_le_sub_right Finset.card_image_le 1
    have hpos := sum_rootMultiplicity_pos_le (shiftedPoly A hA c)
      (S.filter (fun r => 0 < r)) (fun r hr => (Finset.mem_filter.mp hr).2)
    have hsupp_pos : 1 ≤ (shiftedPoly A hA c).support.card :=
      Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)
    omega
  · rw [ite_eq_right h0, add_zero]
    have hpos := sum_rootMultiplicity_pos_le (shiftedPoly A hA c)
      (S.filter (fun r => 0 < r)) (fun r hr => (Finset.mem_filter.mp hr).2)
    omega

/-- Any `≤ A.card` distinct points in `[0, ∞)` have linearly independent shifted monomial
vectors. -/
private theorem linearIndependent_shiftedCurve (A : Finset ℕ) (hA : A.Nonempty)
    (S : Finset ℝ) (hS : ∀ r ∈ S, 0 ≤ r) (hScard : S.card ≤ A.card) :
    LinearIndependent ℝ (fun r : S => shiftedCurve A hA r.val) := by
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hScard
  by_cases hS0 : S.card = 0
  · have : IsEmpty S := by rw [Finset.card_eq_zero.mp hS0]; infer_instance
    exact linearIndependent_empty_type
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hB' : ∃ B' : Finset ℕ, B' ⊆ A ∧ B'.card = S.card ∧ A.min' hA ∈ B' := by
    by_cases hm : A.min' hA ∈ B
    · exact ⟨B, hBA, hBcard, hm⟩
    · obtain ⟨x, hx⟩ := hBne
      refine ⟨insert (A.min' hA) (B.erase x), ?_, ?_, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset (A.min'_mem hA) ((Finset.erase_subset x B).trans hBA)
      · rw [Finset.card_insert_of_notMem (fun h => hm (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hx]
        omega
  obtain ⟨B', hB'A, hB'card, hmB'⟩ := hB'
  have hB'ne : B'.Nonempty := ⟨A.min' hA, hmB'⟩
  have hmin_eq : B'.min' hB'ne = A.min' hA :=
    le_antisymm (Finset.min'_le _ _ hmB') (A.min'_le _ (hB'A (Finset.min'_mem _ _)))
  let M : Matrix B' S ℝ := fun b r => r.val ^ (b.val - A.min' hA)
  have hker : ∀ c : B' → ℝ, (∀ r : S, ∑ b : B', c b * M b r = 0) → c = 0 := by
    intro c hc
    by_contra hc0
    have hidx := shiftedPoly_root_index_le B' hB'ne hc0 S
    have hroots : ∀ r ∈ S, (shiftedPoly B' hB'ne c).IsRoot r := by
      intro r hr
      rw [Polynomial.IsRoot.def, eval_shiftedPoly, hmin_eq]
      exact hc ⟨r, hr⟩
    have hcard_split : S.card = (S.filter (fun r => 0 < r)).card +
        (S.filter (fun r => ¬ (0 < r))).card :=
      (Finset.card_filter_add_card_filter_not (fun r : ℝ => 0 < r)).symm
    have hpos_ge : (S.filter (fun r => 0 < r)).card ≤
        ∑ r ∈ S.filter (fun r => 0 < r), (shiftedPoly B' hB'ne c).rootMultiplicity r := by
      calc (S.filter (fun r => 0 < r)).card = ∑ _r ∈ S.filter (fun r => 0 < r), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun r hr =>
          (Polynomial.rootMultiplicity_pos (shiftedPoly_ne_zero B' hB'ne hc0)).mpr
            (hroots r (Finset.mem_filter.mp hr).1)
    have hzero_le : (S.filter (fun r => ¬ (0 < r))).card ≤
        if (0 : ℝ) ∈ S ∧ (shiftedPoly B' hB'ne c).IsRoot 0 then 1 else 0 := by
      by_cases h0S : (0 : ℝ) ∈ S
      · rw [ite_eq_left ⟨h0S, hroots 0 h0S⟩]
        have hsub : S.filter (fun r => ¬ (0 < r)) ⊆ {0} := fun r hr =>
          Finset.mem_singleton.mpr (by
            have h1 := hS r (Finset.mem_filter.mp hr).1
            have h2 := (Finset.mem_filter.mp hr).2
            linarith)
        exact (Finset.card_le_card hsub).trans (by simp)
      · rw [ite_eq_right (fun h => h0S h.1)]
        have hemp : S.filter (fun r => ¬ (0 < r)) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
          intro hr
          exact lt_of_le_of_ne (hS r hr) (fun h => h0S (h ▸ hr))
        rw [hemp]; simp
    omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hMg : ∀ b : B', ∑ r : S, M b r * g r = 0 := by
    intro b
    have := congrFun hg ⟨b.val, hB'A b.property⟩
    simpa [M, shiftedCurve, mul_comm] using this
  let e : B' ≃ S := Fintype.equivOfCardEq (by simp [hB'card])
  let M' : Matrix S S ℝ := fun i j => M (e.symm i) j
  have hker' : ∀ c : S → ℝ, M'ᵀ.mulVec c = 0 → c = 0 := by
    intro c hc
    have h0 := hker (c ∘ e) fun r => by
      have hcr : ∑ i : S, M' i r * c i = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hc r
      have hsum : ∑ b : B', c (e b) * M b r = ∑ i : S, M' i r * c i :=
        Fintype.sum_equiv e _ _ fun b => by simp [M', mul_comm]
      exact hsum.trans hcr
    funext i
    have := congrFun h0 (e.symm i)
    simpa using this
  have hdet : M'ᵀ.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc0 (hker' c hc)
  rw [Matrix.det_transpose] at hdet
  have hg0 : M'.mulVec g = 0 := by
    ext i
    simpa [M', Matrix.mulVec, dotProduct] using hMg (e.symm i)
  have hmul : g = 0 := by
    by_contra hgne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, hgne, hg0⟩)
  exact fun i => congrFun hmul i

/-! ### Section 2: Compact shifted curve and closed conic hull description of `momentCone A` -/

/-- The convex hull of a compact set in a finite-dimensional real topological vector space is
compact (via Carathéodory's theorem). -/
private lemma isCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  by_cases hKne : K.Nonempty
  · let n := Module.finrank ℝ E + 1
    let Δ : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin n, w i = 1}
    have hΔ_comp : IsCompact Δ := by
      have hΔ_eq : Δ = (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} := by
        ext w; simp [Δ]
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
      · rw [hΔ_eq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (by fun_prop : Continuous fun w : Fin n → ℝ => ∑ i : Fin n, w i)
            continuous_const)
      · intro w ⟨hw0, hw1⟩ i _
        refine ⟨hw0 i, ?_⟩
        calc w i ≤ ∑ j : Fin n, w j := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
          _ = 1 := hw1
    let S : Set ((Fin n → ℝ) × (Fin n → E)) := Δ ×ˢ (Set.pi Set.univ fun _ => K)
    have hS_comp : IsCompact S := hΔ_comp.prod (isCompact_univ_pi fun _ => hK)
    let f : (Fin n → ℝ) × (Fin n → E) → E := fun p => ∑ i : Fin n, p.1 i • p.2 i
    have hf_cont : Continuous f := by fun_prop
    have himg : f '' S = convexHull ℝ K := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ =>
          subset_convexHull ℝ K (hz i (Set.mem_univ i))
      · intro x hx
        rw [convexHull_eq_union] at hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨t, htK, haff, hxt⟩ := hx
        have htcard : t.card ≤ n := by
          by_cases ht0 : t.Nonempty
          · obtain ⟨p₀, hp₀⟩ := ht0
            have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : t → E)
              ⟨p₀, hp₀⟩).mp haff
            have hle := hli.fintype_card_le_finrank
            have hcard_eq : Fintype.card {y : t // y ≠ ⟨p₀, hp₀⟩} + 1 = t.card := by
              have h1 : Fintype.card {x : t // x = ⟨p₀, hp₀⟩} = 1 := Fintype.card_unique
              rw [Fintype.card_subtype_compl, h1, Fintype.card_coe]
              have : 1 ≤ t.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
              omega
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp ht0]; simp [n]
        rw [Finset.convexHull_eq] at hxt
        obtain ⟨w, hw0, hw1, rfl⟩ := hxt
        obtain ⟨x₀, hx₀⟩ := hKne
        let e : t ↪ Fin n := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).toEmbedding.trans
          (Fin.castLEOrderEmb htcard).toEmbedding
        let w' : Fin n → ℝ := fun i =>
          if h : ∃ y : t, e y = i then w (Classical.choose h).val else 0
        let z' : Fin n → E := fun i =>
          if h : ∃ y : t, e y = i then (Classical.choose h).val else x₀
        have hw'_mem : w' ∈ Δ := by
          refine ⟨fun i => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with h
            · exact hw0 _ (Classical.choose h).property
            · exact le_rfl
          · have hsum : ∑ i : Fin n, w' i = ∑ y : t, w y.val := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
              · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
                refine Finset.sum_congr rfl fun y _ => ?_
                have hex : ∃ z : t, e z = e y := ⟨y, rfl⟩
                simp only [w', dite_eq_left hex]
                have := e.injective (Classical.choose_spec hex)
                rw [this]
              · intro i _ hni
                have hno : ¬ ∃ y : t, e y = i := fun ⟨y, hy⟩ =>
                  hni (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩)
                dsimp only [w']; rw [dite_eq_right hno]
            rw [hsum, Finset.sum_coe_sort t w, hw1]
        have hz'_mem : z' ∈ Set.pi Set.univ fun _ : Fin n => K := by
          intro i _
          dsimp only [z']
          split_ifs with h
          · exact htK (Classical.choose h).property
          · exact hx₀
        refine ⟨(w', z'), ⟨hw'_mem, hz'_mem⟩, ?_⟩
        dsimp only [f]
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
        · rw [Finset.sum_image (fun a _ b _ h => e.injective h), ← Finset.sum_coe_sort t]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hex : ∃ z : t, e z = e y := ⟨y, rfl⟩
          simp only [w', z', dite_eq_left hex]
          have := e.injective (Classical.choose_spec hex)
          rw [this]; rfl
        · intro i _ hni
          have hno : ¬ ∃ y : t, e y = i := fun ⟨y, hy⟩ =>
            hni (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩)
          dsimp only [w']; rw [dite_eq_right hno, zero_smul]
    rw [← himg]
    exact hS_comp.image hf_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, convexHull_empty]
    exact isCompact_empty

/-- The shifted moment curve `K_A = shiftedCurve A hA '' Icc 0 1` is compact. -/
private lemma isCompact_shiftedCurve (A : Finset ℕ) (hA : A.Nonempty) :
    IsCompact (shiftedCurve A hA '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image (continuous_pi fun a : A => continuous_id.pow (a.val - A.min' hA))

/-- Every point on the shifted moment curve lies in `momentCone A`. -/
private lemma shiftedCurve_mem_momentCone (A : Finset ℕ) (hA : A.Nonempty) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : shiftedCurve A hA t ∈ momentCone A := by
  by_cases ht0 : t = 0
  · subst ht0
    have hlim : Tendsto (shiftedCurve A hA) (𝓝[>] 0) (𝓝 (shiftedCurve A hA 0)) :=
      (continuous_pi fun a : A =>
        continuous_id.pow (a.val - A.min' hA)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), shiftedCurve A hA s ∈ momentCone A := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s (hs0 : 0 < s) (hs1 : s < 1)
      have hscale : shiftedCurve A hA s = (s ^ A.min' hA)⁻¹ • (fun a : A => s ^ a.val) := by
        funext a
        simp only [shiftedCurve, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm, ← pow_sub₀ s hs0.ne' (A.min'_le _ a.property)]
      rw [hscale]
      exact (momentPointedCone A).smul_mem (inv_nonneg.mpr (pow_nonneg hs0.le _))
        (monomial_mem_momentCone A ⟨hs0.le, hs1.le⟩)
    exact isClosed_closure.mem_of_tendsto hlim hmem
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hscale : shiftedCurve A hA t = (t ^ A.min' hA)⁻¹ • (fun a : A => t ^ a.val) := by
      funext a
      simp only [shiftedCurve, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm, ← pow_sub₀ t htpos.ne' (A.min'_le _ a.property)]
    rw [hscale]
    exact (momentPointedCone A).smul_mem (inv_nonneg.mpr (pow_nonneg htpos.le _))
      (monomial_mem_momentCone A ht)

/-- For any compact `K ⊆ E` with a continuous linear functional `φ` strictly positive on `K`,
the conic hull `PointedCone.hull ℝ K` is closed and equals `{c • u | c ≥ 0, u ∈ convexHull ℝ K}`. -/
private lemma isClosed_pointedCone_hull_of_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (φ : E →L[ℝ] ℝ) (hφ : ∀ x ∈ K, 0 < φ x) :
    IsClosed (PointedCone.hull ℝ K : Set E) ∧
      (PointedCone.hull ℝ K : Set E) =
        {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ u ∈ convexHull ℝ K, v = c • u} := by
  have hC : IsCompact (convexHull ℝ K) := isCompact_convexHull_of_isCompact hK
  have hφC : ∀ u ∈ convexHull ℝ K, 0 < φ u := by
    have hsub : convexHull ℝ K ⊆ {x | 0 < φ x} :=
      convexHull_min (fun x hx => hφ x hx) ((convex_Ioi (0 : ℝ)).linear_preimage φ.toLinearMap)
    exact fun u hu => hsub hu
  let S : Set E := {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ u ∈ convexHull ℝ K, v = c • u}
  have hS_eq : (PointedCone.hull ℝ K : Set E) = S := by
    apply Set.Subset.antisymm
    · let P : PointedCone ℝ E := {
        carrier := S
        zero_mem' := by
          obtain ⟨x, hx⟩ := hKne
          exact ⟨0, le_rfl, x, subset_convexHull ℝ K hx, (zero_smul ℝ x).symm⟩
        add_mem' := by
          rintro _ _ ⟨c₁, hc₁, u₁, hu₁, rfl⟩ ⟨c₂, hc₂, u₂, hu₂, rfl⟩
          by_cases h0 : c₁ + c₂ = 0
          · have h1 : c₁ = 0 := by linarith
            have h2 : c₂ = 0 := by linarith
            exact ⟨0, le_rfl, u₁, hu₁, by simp [h1, h2]⟩
          · have hpos : 0 < c₁ + c₂ := lt_of_le_of_ne (add_nonneg hc₁ hc₂) (Ne.symm h0)
            refine ⟨c₁ + c₂, hpos.le,
              (c₁ / (c₁ + c₂)) • u₁ + (c₂ / (c₁ + c₂)) • u₂, ?_, ?_⟩
            · exact (convex_convexHull ℝ K) hu₁ hu₂ (div_nonneg hc₁ hpos.le)
                (div_nonneg hc₂ hpos.le) (by field_simp)
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
                mul_div_cancel₀ _ hpos.ne']
        smul_mem' := by
          rintro a _ ⟨c, hc, u, hu, rfl⟩
          exact ⟨a.val * c, mul_nonneg a.property hc, u, hu, (mul_smul _ _ _).symm⟩ }
      have hKP : K ⊆ (P : Set E) := fun x hx =>
        ⟨1, zero_le_one, x, subset_convexHull ℝ K hx, (one_smul ℝ x).symm⟩
      exact Submodule.span_le.mpr hKP
    · rintro _ ⟨c, hc, u, hu, rfl⟩
      have hu' : u ∈ (PointedCone.hull ℝ K : Set E) :=
        convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ K).convex hu
      exact (PointedCone.hull ℝ K).smul_mem hc hu'
  refine ⟨?_, hS_eq⟩
  rw [hS_eq]
  apply IsSeqClosed.isClosed
  intro seq v hseq hlim
  choose c hc u hu heq using hseq
  obtain ⟨u_lim, hu_lim, ns, hns, hulim⟩ := hC.isSeqCompact hu
  have hφ_lim : Tendsto (fun k => φ (seq (ns k))) atTop (𝓝 (φ v)) :=
    (φ.continuous.tendsto v).comp (hlim.comp hns.tendsto_atTop)
  have hφu_lim : Tendsto (fun k => φ (u (ns k))) atTop (𝓝 (φ u_lim)) :=
    (φ.continuous.tendsto u_lim).comp hulim
  have hφu_pos : 0 < φ u_lim := hφC u_lim hu_lim
  have hc_lim : Tendsto (fun k => c (ns k)) atTop (𝓝 (φ v / φ u_lim)) := by
    have hdiv := hφ_lim.div hφu_lim hφu_pos.ne'
    refine hdiv.congr fun k => ?_
    simp only [Pi.div_apply]
    rw [heq (ns k), map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (hφC _ (hu _)).ne']
  have hcv : 0 ≤ φ v / φ u_lim := ge_of_tendsto' hc_lim fun k => hc (ns k)
  have hv_eq : v = (φ v / φ u_lim) • u_lim := by
    have h1 := hlim.comp hns.tendsto_atTop
    have h2 : Tendsto (fun k => seq (ns k)) atTop (𝓝 ((φ v / φ u_lim) • u_lim)) :=
      (hc_lim.smul hulim).congr fun k => (heq (ns k)).symm
    exact tendsto_nhds_unique h1 h2
  exact ⟨φ v / φ u_lim, hcv, u_lim, hu_lim, hv_eq⟩

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {S : Set ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {S : Set ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    ∫ x in S, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in S, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `momentPointedCone A` equals the pointed conic hull of the compact shifted curve `K_A`. -/
private theorem momentPointedCone_eq_hull (A : Finset ℕ) (hA : A.Nonempty) :
    momentPointedCone A = PointedCone.hull ℝ (shiftedCurve A hA '' Icc (0 : ℝ) 1) := by
  let K : Set (A → ℝ) := shiftedCurve A hA '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_shiftedCurve A hA
  have hKne : K.Nonempty := ⟨shiftedCurve A hA 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  let a₀ : A := ⟨A.min' hA, A.min'_mem hA⟩
  let φ : (A → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a₀
  have hφ : ∀ x ∈ K, 0 < φ x := by
    rintro _ ⟨t, _, rfl⟩
    simp [φ, shiftedCurve, a₀]
  have ⟨hclosed, _⟩ := isClosed_pointedCone_hull_of_compact hK hKne φ hφ
  apply le_antisymm
  · intro v hv
    have hsub_cl : (momentPointedCone A : Set (A → ℝ)) ⊆ (PointedCone.hull ℝ K : Set (A → ℝ)) := by
      apply closure_minimal _ hclosed
      rintro w ⟨μ, hμ⟩
      by_contra hw
      obtain ⟨L, u, hLu, hLw⟩ :=
        geometric_hahn_banach_closed_point (PointedCone.hull ℝ K).convex hclosed hw
      have hL0 : 0 < u := by simpa using hLu 0 (PointedCone.hull ℝ K).zero_mem
      have hL_nonpos : ∀ x ∈ (PointedCone.hull ℝ K : Set (A → ℝ)), L x ≤ 0 := by
        intro x hx
        by_contra hpos
        push Not at hpos
        have hbig : L ((u / L x + 1) • x) < u :=
          hLu _ ((PointedCone.hull ℝ K).smul_mem (by positivity) hx)
        rw [map_smul, smul_eq_mul] at hbig
        have : (u / L x + 1) * L x = u + L x := by field_simp [hpos.ne']
        linarith
      have hL_pos : 0 < L w := by linarith
      let c : A → ℝ := fun a => L (Pi.single a 1)
      have hL_coord : ∀ x : A → ℝ, L x = ∑ a : A, c a * x a := by
        intro x
        conv_lhs => rw [show x = ∑ a : A, x a • Pi.single a (1 : ℝ) by
          ext b; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hLw_le : L w ≤ 0 := by
        rw [hL_coord]
        have hsum_eq : ∑ a : A, c a * w a =
            ∫ x in Icc (0 : ℝ) 1, (∑ a : A, c a * x ^ a.val) ∂μ := by
          rw [setIntegral_finset_sum' _ _ fun a _ => (hμ a).1.const_mul (c a)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_const_mul, (hμ a).2]
        rw [hsum_eq]
        refine setIntegral_nonpos measurableSet_Icc fun x hx => ?_
        have hfac : ∑ a : A, c a * x ^ a.val =
            x ^ A.min' hA * L (shiftedCurve A hA x) := by
          rw [hL_coord, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [shiftedCurve]
          have hle := A.min'_le a.val a.property
          rw [← mul_assoc, mul_comm (x ^ A.min' hA) (c a), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hle]
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1 _)
          (hL_nonpos _ (PointedCone.subset_hull ⟨x, hx, rfl⟩))
      linarith
    exact hsub_cl hv
  · exact Submodule.span_le.mpr fun x hx => by
      obtain ⟨t, ht, rfl⟩ := hx
      exact shiftedCurve_mem_momentCone A hA ht

/-! ### Section 3: Theorem 2 — Every proper face is simplicial -/

/-- Every proper face of the sparse moment cone is simplicial (Corollary 1.9). The face
lattice includes the zero face and the whole cone, not the empty set; `F ≠ ⊤` excludes
only the whole cone. No supporting functional or exposedness is assumed. -/
public theorem properFace_isSimplicial (A : Finset ℕ) (F : (momentPointedCone A).Face)
    (hF : F ≠ ⊤) : F.toPointedCone.IsSimplicial := by
  classical
  by_cases hAne : A.Nonempty
  · let K : Set (A → ℝ) := shiftedCurve A hAne '' Icc (0 : ℝ) 1
    have hcone : momentPointedCone A = PointedCone.hull ℝ K := momentPointedCone_eq_hull A hAne
    let pts : Fin A.card → ℝ := fun i => ((i.val : ℝ) + 1) / ((A.card : ℝ) + 1)
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      dsimp only [pts] at hij
      have hpos : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
      have := (div_left_inj₀ hpos.ne').mp hij
      exact Fin.ext (by exact_mod_cast (add_right_cancel this))
    let Spts : Finset ℝ := Finset.univ.image pts
    have hSpts_card : Spts.card = A.card := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    have hSpts_mem : ∀ r ∈ Spts, r ∈ Icc (0 : ℝ) 1 := by
      intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      have hi : (i.val : ℝ) + 1 ≤ (A.card : ℝ) + 1 := by
        have := i.isLt; exact_mod_cast (by omega : i.val + 1 ≤ A.card + 1)
      exact ⟨by positivity, (div_le_one (by positivity)).mpr hi⟩
    have hli_pts : LinearIndependent ℝ (fun r : Spts => shiftedCurve A hAne r.val) :=
      linearIndependent_shiftedCurve A hAne Spts (fun r hr => (hSpts_mem r hr).1) hSpts_card.le
    have : Nonempty Spts :=
      ⟨⟨pts ⟨0, hAne.card_pos⟩, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩⟩
    let b : Module.Basis Spts ℝ (A → ℝ) := basisOfLinearIndependentOfCardEqFinrank hli_pts (by
      simp [hSpts_card])
    have hb_eq : ∀ s : Spts, b s = shiftedCurve A hAne s.val := fun s =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli_pts _) s
    have hint_ne : (interior (momentCone A)).Nonempty := by
      let U : Set (A → ℝ) := {v | ∀ r : Spts, 0 < b.repr v r}
      have hU_eq : U = ⋂ r : Spts, {v : A → ℝ | 0 < b.repr v r} := by
        ext v; simp [U]
      have hU_open : IsOpen U := by
        rw [hU_eq]
        exact isOpen_iInter_of_finite fun r =>
          isOpen_lt continuous_const ((ContinuousLinearMap.proj r).comp
            (b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap)).continuous
      have hU_sub : U ⊆ momentCone A := by
        intro v hv
        rw [← b.sum_repr v]
        exact (momentPointedCone A).sum_mem fun r _ => by
          rw [hb_eq r]
          exact (momentPointedCone A).smul_mem (hv r).le
            (shiftedCurve_mem_momentCone A hAne (hSpts_mem r.val r.property))
      refine ⟨∑ r : Spts, b r, interior_maximal hU_sub hU_open ?_⟩
      intro r
      have hrepr : b.repr (∑ s : Spts, b s) r = 1 := by
        rw [map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      rw [hrepr]
      exact zero_lt_one
    have hdisj : Disjoint (interior (momentCone A)) (F.toPointedCone : Set (A → ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx_int hx_F
      apply hF
      ext y
      constructor
      · intro hy; exact F.isFaceOf.le hy
      · intro hy
        have hlim : Tendsto (fun t : ℝ => x - t • y) (𝓝 (0 : ℝ)) (𝓝 x) := by
          have h := (tendsto_const_nhds (x := x)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const y)
          simpa using h
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • y ∈ momentCone A :=
          hlim.eventually (mem_interior_iff_mem_nhds.mp hx_int)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        have ht_pos : 0 < δ / 2 := half_pos hδ
        have hsub_mem : x - (δ / 2) • y ∈ momentPointedCone A :=
          hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
        have hcomb : (δ / 2) • y + (x - (δ / 2) • y) ∈ F.toPointedCone := by
          simpa [add_sub_cancel] using hx_F
        exact F.isFaceOf.mem_of_smul_add_mem hy hsub_mem ht_pos hcomb
    obtain ⟨L, u, hLu_int, hLu_F⟩ :=
      geometric_hahn_banach_open (momentPointedCone A).convex.interior isOpen_interior
        F.toPointedCone.convex hdisj
    have hu_le : u ≤ 0 := by simpa using hLu_F 0 F.toPointedCone.zero_mem
    have hL_int_neg : ∀ x ∈ interior (momentCone A), L x < 0 := fun x hx =>
      (hLu_int x hx).trans_le hu_le
    have hL_nonpos : ∀ x ∈ momentCone A, L x ≤ 0 := by
      have hcl : momentCone A ⊆ closure (interior (momentCone A)) := by
        rw [← coe_momentPointedCone,
          (momentPointedCone A).convex.closure_interior_eq_closure_of_nonempty_interior hint_ne]
        exact subset_closure
      intro x hx
      exact (isClosed_le L.continuous continuous_const).closure_subset_iff.mpr
        (fun y hy => (hL_int_neg y hy).le) (hcl hx)
    obtain ⟨x₀, hx₀⟩ := hint_ne
    have hL_ne : L ≠ 0 := fun h => by
      have := hL_int_neg x₀ hx₀; simp [h] at this
    let c : A → ℝ := fun a => -L (Pi.single a 1)
    have hL_coord : ∀ v : A → ℝ, -L v = ∑ a : A, c a * v a := by
      intro v
      conv_lhs => rw [show v = ∑ a : A, v a • Pi.single a (1 : ℝ) by
        ext b; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; ring
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hL_ne
      ext v
      have := hL_coord v
      simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_eq_zero] at this
      exact this
    have hp_ne : shiftedPoly A hAne c ≠ 0 := shiftedPoly_ne_zero A hAne hc_ne
    let Z : Finset ℝ := (shiftedPoly A hAne c).roots.toFinset.filter (fun t =>
      t ∈ Icc (0 : ℝ) 1 ∧ shiftedCurve A hAne t ∈ F.toPointedCone)
    have hZ_sub : ∀ t ∈ Icc (0 : ℝ) 1, shiftedCurve A hAne t ∈ F.toPointedCone → t ∈ Z := by
      intro t ht hmem
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr ?_),
        ht, hmem⟩
      rw [Polynomial.IsRoot.def, eval_shiftedPoly]
      change ∑ a : A, c a * shiftedCurve A hAne t a = 0
      rw [← hL_coord]
      have h0 : L (shiftedCurve A hAne t) = 0 := by
        have hle := hL_nonpos _ (F.isFaceOf.le hmem)
        have hge : 0 ≤ L (shiftedCurve A hAne t) := by
          by_contra hneg; push Not at hneg
          let s : ℝ := (-u) / (-L (shiftedCurve A hAne t)) + 1
          have hs : 0 ≤ s := by
            have h1 : 0 ≤ -u := neg_nonneg.mpr hu_le
            have h2 : 0 < -L (shiftedCurve A hAne t) := neg_pos.mpr hneg
            positivity
          have hbig := hLu_F (s • shiftedCurve A hAne t) (F.toPointedCone.smul_mem hs hmem)
          rw [map_smul, smul_eq_mul] at hbig
          have hval : s * L (shiftedCurve A hAne t) = u + L (shiftedCurve A hAne t) := by
            dsimp only [s]; field_simp [hneg.ne]
          linarith
        linarith
      rw [h0, neg_zero]
    have hZ_card : Z.card ≤ A.card := by
      have hZ_nonneg : ∀ r ∈ Z, 0 ≤ r := fun r hr => (Finset.mem_filter.mp hr).2.1.1
      have hidx := shiftedPoly_root_index_le A hAne hc_ne Z
      have hroots : ∀ r ∈ Z, (shiftedPoly A hAne c).IsRoot r := fun r hr =>
        (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
      have hcard_split : Z.card = (Z.filter (fun r => 0 < r)).card +
          (Z.filter (fun r => ¬ (0 < r))).card :=
        (Finset.card_filter_add_card_filter_not (fun r : ℝ => 0 < r)).symm
      have hpos_ge : (Z.filter (fun r => 0 < r)).card ≤
          ∑ r ∈ Z.filter (fun r => 0 < r), (shiftedPoly A hAne c).rootMultiplicity r := by
        calc (Z.filter (fun r => 0 < r)).card = ∑ _r ∈ Z.filter (fun r => 0 < r), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun r hr =>
            (Polynomial.rootMultiplicity_pos hp_ne).mpr (hroots r (Finset.mem_filter.mp hr).1)
      have hzero_le : (Z.filter (fun r => ¬ (0 < r))).card ≤
          if (0 : ℝ) ∈ Z ∧ (shiftedPoly A hAne c).IsRoot 0 then 1 else 0 := by
        by_cases h0Z : (0 : ℝ) ∈ Z
        · rw [ite_eq_left ⟨h0Z, hroots 0 h0Z⟩]
          have hsub : Z.filter (fun r => ¬ (0 < r)) ⊆ {0} := fun r hr =>
            Finset.mem_singleton.mpr (by
              have h1 := hZ_nonneg r (Finset.mem_filter.mp hr).1
              have h2 := (Finset.mem_filter.mp hr).2
              linarith)
          exact (Finset.card_le_card hsub).trans (by simp)
        · rw [ite_eq_right (fun h => h0Z h.1)]
          have hemp : Z.filter (fun r => ¬ (0 < r)) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
            intro hr; exact lt_of_le_of_ne (hZ_nonneg r hr) (fun h => h0Z (h ▸ hr))
          rw [hemp]; simp
      omega
    have hli_Z : LinearIndependent ℝ (fun r : Z => shiftedCurve A hAne r.val) :=
      linearIndependent_shiftedCurve A hAne Z (fun r hr => (Finset.mem_filter.mp hr).2.1.1) hZ_card
    have hF_eq : PointedCone.hull ℝ (shiftedCurve A hAne '' (Z : Set ℝ)) = F.toPointedCone := by
      apply le_antisymm
      · exact Submodule.span_le.mpr fun v hv => by
          obtain ⟨t, ht, rfl⟩ := hv
          exact (Finset.mem_filter.mp ht).2.2
      · intro v hv
        have hvC : v ∈ (PointedCone.hull ℝ K : Set (A → ℝ)) := hcone ▸ F.isFaceOf.le hv
        have hK : IsCompact K := isCompact_shiftedCurve A hAne
        have hKne : K.Nonempty := ⟨shiftedCurve A hAne 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        let a₀ : A := ⟨A.min' hAne, A.min'_mem hAne⟩
        have hS := (isClosed_pointedCone_hull_of_compact hK hKne
          (ContinuousLinearMap.proj a₀) (fun x hx => by
            obtain ⟨t, _, rfl⟩ := hx; simp [shiftedCurve, a₀])).2
        rw [hS] at hvC
        obtain ⟨α, hα, u, hu, rfl⟩ := hvC
        by_cases hα0 : α = 0
        · rw [hα0, zero_smul]; exact (PointedCone.hull ℝ _).zero_mem
        have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        rw [convexHull_eq] at hu
        obtain ⟨ι, s, w, z, hw, hw1, hz, rfl⟩ := hu
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hv ⊢
        rw [Finset.smul_sum]
        refine (PointedCone.hull ℝ _).sum_mem fun i hi => ?_
        by_cases hwi : w i = 0
        · rw [hwi, zero_smul, smul_zero]; exact (PointedCone.hull ℝ _).zero_mem
        have hwpos : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hwi)
        have hzi_F : z i ∈ F.toPointedCone := by
          have hrest : ∑ j ∈ s.erase i, (α * w j) • z j ∈ momentPointedCone A :=
            (momentPointedCone A).sum_mem fun j hj =>
              (momentPointedCone A).smul_mem (mul_nonneg hα (hw j (Finset.mem_of_mem_erase hj)))
                (hcone ▸ PointedCone.subset_hull (hz j (Finset.mem_of_mem_erase hj)))
          have hsum_split : (α * w i) • z i + ∑ j ∈ s.erase i, (α * w j) • z j ∈
              F.toPointedCone := by
            have heq : (α * w i) • z i + ∑ j ∈ s.erase i, (α * w j) • z j =
                α • ∑ j ∈ s, w j • z j := by
              rw [Finset.smul_sum, ← Finset.add_sum_erase s (fun j => α • (w j • z j)) hi]
              simp only [smul_smul]
            rw [heq]; exact hv
          exact F.isFaceOf.mem_of_smul_add_mem
            (hcone ▸ PointedCone.subset_hull (hz i hi)) hrest (mul_pos hαpos hwpos) hsum_split
        obtain ⟨t, ht, htz⟩ := hz i hi
        rw [← htz] at hzi_F ⊢
        rw [smul_smul]
        exact (PointedCone.hull ℝ _).smul_mem (mul_nonneg hα (hw i hi))
          (PointedCone.subset_hull ⟨t, hZ_sub t ht hzi_F, rfl⟩)
    refine ⟨shiftedCurve A hAne '' (Z : Set ℝ), Z.finite_toSet.image _, ?_, hF_eq⟩
    rw [linearIndepOn_iff']
    intro s g hsupp hsum x hx
    let gZ : Z → ℝ :=
      fun r => if shiftedCurve A hAne r.val ∈ s then g (shiftedCurve A hAne r.val) else 0
    have hsumZ : ∑ r : Z, gZ r • shiftedCurve A hAne r.val = 0 := by
      have hinj : ∀ r₁ r₂ : Z, shiftedCurve A hAne r₁.val = shiftedCurve A hAne r₂.val → r₁ = r₂ :=
        fun r₁ r₂ h => hli_Z.injective h
      have hsub_img : s ⊆ Finset.univ.image (fun r : Z => shiftedCurve A hAne r.val) := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := hsupp hv
        exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
      have h1 : ∑ r : Z, gZ r • shiftedCurve A hAne r.val =
          ∑ v ∈ Finset.univ.image (fun r : Z => shiftedCurve A hAne r.val),
            if v ∈ s then g v • v else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj a b h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [gZ]; split_ifs <;> simp
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsub_img]
      simpa using hsum
    have hzero := (Fintype.linearIndependent_iff.mp hli_Z) gZ hsumZ
    obtain ⟨t, ht, rfl⟩ := hsupp hx
    have := hzero ⟨t, ht⟩
    simpa [gZ, hx] using this
  · exfalso
    apply hF
    ext v
    have : IsEmpty A := ⟨fun a => hAne ⟨a.val, a.property⟩⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    exact ⟨fun _ => (⊤ : (momentPointedCone A).Face).toPointedCone.zero_mem,
      fun _ => F.toPointedCone.zero_mem⟩

/-! ### Section 4: Lukács' theorem and Theorem 4 (`consecutiveMomentCone_eq_psd`) -/

/-- The Lukács cone of nonnegative polynomials on `[0, 1]` of degree at most `d`. -/
private inductive LukacsCone : ℕ → Polynomial ℝ → Prop
  | zero (d : ℕ) : LukacsCone d 0
  | add {d : ℕ} {p q : Polynomial ℝ} : LukacsCone d p → LukacsCone d q → LukacsCone d (p + q)
  | even_sq {e : ℕ} {A : Polynomial ℝ} (hA : A.natDegree ≤ e) : LukacsCone (2 * e) (A ^ 2)
  | even_mid {e : ℕ} {B : Polynomial ℝ} (hB : B.natDegree + 1 ≤ e) :
      LukacsCone (2 * e) (Polynomial.X * (1 - Polynomial.X) * B ^ 2)
  | odd_left {e : ℕ} {A : Polynomial ℝ} (hA : A.natDegree ≤ e) :
      LukacsCone (2 * e + 1) (Polynomial.X * A ^ 2)
  | odd_right {e : ℕ} {B : Polynomial ℝ} (hB : B.natDegree ≤ e) :
      LukacsCone (2 * e + 1) ((1 - Polynomial.X) * B ^ 2)

private lemma natDegree_one_sub_X : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
  rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
    Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

private lemma lukacs_mul {d₁ d₂ : ℕ} {p q : Polynomial ℝ}
    (hp : LukacsCone d₁ p) (hq : LukacsCone d₂ q) : LukacsCone (d₁ + d₂) (p * q) := by
  induction hp with
  | zero d₁ => rw [zero_mul]; exact LukacsCone.zero _
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact LukacsCone.add ih₁ ih₂
  | @even_sq e₁ A₁ hA₁ =>
    induction hq with
    | zero d₂ => rw [mul_zero]; exact LukacsCone.zero _
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact LukacsCone.add ih₁ ih₂
    | @even_sq e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 2 * e₂ = 2 * (e₁ + e₂) := by omega
      rw [h, ← mul_pow]
      exact LukacsCone.even_sq (Polynomial.natDegree_mul_le.trans (by omega))
    | @even_mid e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 2 * e₂ = 2 * (e₁ + e₂) := by omega
      rw [h, show A₁ ^ 2 * (Polynomial.X * (1 - Polynomial.X) * B₂ ^ 2) =
        Polynomial.X * (1 - Polynomial.X) * (A₁ * B₂) ^ 2 by ring]
      exact LukacsCone.even_mid (by
        have := Polynomial.natDegree_mul_le (p := A₁) (q := B₂); omega)
    | @odd_left e₂ A₂ hA₂ =>
      have h : 2 * e₁ + (2 * e₂ + 1) = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show A₁ ^ 2 * (Polynomial.X * A₂ ^ 2) = Polynomial.X * (A₁ * A₂) ^ 2 by ring]
      exact LukacsCone.odd_left (Polynomial.natDegree_mul_le.trans (by omega))
    | @odd_right e₂ B₂ hB₂ =>
      have h : 2 * e₁ + (2 * e₂ + 1) = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show A₁ ^ 2 * ((1 - Polynomial.X) * B₂ ^ 2) =
        (1 - Polynomial.X) * (A₁ * B₂) ^ 2 by ring]
      exact LukacsCone.odd_right (Polynomial.natDegree_mul_le.trans (by omega))
  | @even_mid e₁ B₁ hB₁ =>
    induction hq with
    | zero d₂ => rw [mul_zero]; exact LukacsCone.zero _
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact LukacsCone.add ih₁ ih₂
    | @even_sq e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 2 * e₂ = 2 * (e₁ + e₂) := by omega
      rw [h, show Polynomial.X * (1 - Polynomial.X) * B₁ ^ 2 * A₂ ^ 2 =
        Polynomial.X * (1 - Polynomial.X) * (B₁ * A₂) ^ 2 by ring]
      exact LukacsCone.even_mid (by
        have := Polynomial.natDegree_mul_le (p := B₁) (q := A₂); omega)
    | @even_mid e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 2 * e₂ = 2 * (e₁ + e₂) := by omega
      rw [h, show Polynomial.X * (1 - Polynomial.X) * B₁ ^ 2 *
        (Polynomial.X * (1 - Polynomial.X) * B₂ ^ 2) =
        (Polynomial.X * (1 - Polynomial.X) * B₁ * B₂) ^ 2 by ring]
      refine LukacsCone.even_sq ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X * (1 - Polynomial.X) * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X * (1 - Polynomial.X)) (q := B₁)
      have h3 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℝ))
        (q := (1 - Polynomial.X : Polynomial ℝ))
      rw [Polynomial.natDegree_X, natDegree_one_sub_X] at h3
      omega
    | @odd_left e₂ A₂ hA₂ =>
      have h : 2 * e₁ + (2 * e₂ + 1) = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show Polynomial.X * (1 - Polynomial.X) * B₁ ^ 2 * (Polynomial.X * A₂ ^ 2) =
        (1 - Polynomial.X) * (Polynomial.X * B₁ * A₂) ^ 2 by ring]
      refine LukacsCone.odd_right ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X * B₁) (q := A₂)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := B₁)
      rw [Polynomial.natDegree_X] at h2
      omega
    | @odd_right e₂ B₂ hB₂ =>
      have h : 2 * e₁ + (2 * e₂ + 1) = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show Polynomial.X * (1 - Polynomial.X) * B₁ ^ 2 * ((1 - Polynomial.X) * B₂ ^ 2) =
        Polynomial.X * ((1 - Polynomial.X) * B₁ * B₂) ^ 2 by ring]
      refine LukacsCone.odd_left ?_
      have h1 := Polynomial.natDegree_mul_le (p := (1 - Polynomial.X) * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := 1 - Polynomial.X) (q := B₁)
      rw [natDegree_one_sub_X] at h2
      omega
  | @odd_left e₁ A₁ hA₁ =>
    induction hq with
    | zero d₂ => rw [mul_zero]; exact LukacsCone.zero _
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact LukacsCone.add ih₁ ih₂
    | @even_sq e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 1 + 2 * e₂ = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show Polynomial.X * A₁ ^ 2 * A₂ ^ 2 = Polynomial.X * (A₁ * A₂) ^ 2 by ring]
      exact LukacsCone.odd_left (Polynomial.natDegree_mul_le.trans (by omega))
    | @even_mid e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 1 + 2 * e₂ = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show Polynomial.X * A₁ ^ 2 * (Polynomial.X * (1 - Polynomial.X) * B₂ ^ 2) =
        (1 - Polynomial.X) * (Polynomial.X * A₁ * B₂) ^ 2 by ring]
      refine LukacsCone.odd_right ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X * A₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := A₁)
      rw [Polynomial.natDegree_X] at h2
      omega
    | @odd_left e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 1 + (2 * e₂ + 1) = 2 * (e₁ + e₂ + 1) := by omega
      rw [h, show Polynomial.X * A₁ ^ 2 * (Polynomial.X * A₂ ^ 2) =
        (Polynomial.X * A₁ * A₂) ^ 2 by ring]
      refine LukacsCone.even_sq ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X * A₁) (q := A₂)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := A₁)
      rw [Polynomial.natDegree_X] at h2
      omega
    | @odd_right e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 1 + (2 * e₂ + 1) = 2 * (e₁ + e₂ + 1) := by omega
      rw [h, show Polynomial.X * A₁ ^ 2 * ((1 - Polynomial.X) * B₂ ^ 2) =
        Polynomial.X * (1 - Polynomial.X) * (A₁ * B₂) ^ 2 by ring]
      exact LukacsCone.even_mid (by
        have := Polynomial.natDegree_mul_le (p := A₁) (q := B₂); omega)
  | @odd_right e₁ B₁ hB₁ =>
    induction hq with
    | zero d₂ => rw [mul_zero]; exact LukacsCone.zero _
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact LukacsCone.add ih₁ ih₂
    | @even_sq e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 1 + 2 * e₂ = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show (1 - Polynomial.X) * B₁ ^ 2 * A₂ ^ 2 =
        (1 - Polynomial.X) * (B₁ * A₂) ^ 2 by ring]
      exact LukacsCone.odd_right (Polynomial.natDegree_mul_le.trans (by omega))
    | @even_mid e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 1 + 2 * e₂ = 2 * (e₁ + e₂) + 1 := by omega
      rw [h, show (1 - Polynomial.X) * B₁ ^ 2 * (Polynomial.X * (1 - Polynomial.X) * B₂ ^ 2) =
        Polynomial.X * ((1 - Polynomial.X) * B₁ * B₂) ^ 2 by ring]
      refine LukacsCone.odd_left ?_
      have h1 := Polynomial.natDegree_mul_le (p := (1 - Polynomial.X) * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := 1 - Polynomial.X) (q := B₁)
      rw [natDegree_one_sub_X] at h2
      omega
    | @odd_left e₂ A₂ hA₂ =>
      have h : 2 * e₁ + 1 + (2 * e₂ + 1) = 2 * (e₁ + e₂ + 1) := by omega
      rw [h, show (1 - Polynomial.X) * B₁ ^ 2 * (Polynomial.X * A₂ ^ 2) =
        Polynomial.X * (1 - Polynomial.X) * (B₁ * A₂) ^ 2 by ring]
      exact LukacsCone.even_mid (by
        have := Polynomial.natDegree_mul_le (p := B₁) (q := A₂); omega)
    | @odd_right e₂ B₂ hB₂ =>
      have h : 2 * e₁ + 1 + (2 * e₂ + 1) = 2 * (e₁ + e₂ + 1) := by omega
      rw [h, show (1 - Polynomial.X) * B₁ ^ 2 * ((1 - Polynomial.X) * B₂ ^ 2) =
        ((1 - Polynomial.X) * B₁ * B₂) ^ 2 by ring]
      refine LukacsCone.even_sq ?_
      have h1 := Polynomial.natDegree_mul_le (p := (1 - Polynomial.X) * B₁) (q := B₂)
      have h2 := Polynomial.natDegree_mul_le (p := 1 - Polynomial.X) (q := B₁)
      rw [natDegree_one_sub_X] at h2
      omega

private lemma lukacs_one : LukacsCone 1 (1 : Polynomial ℝ) := by
  have h : (1 : Polynomial ℝ) = Polynomial.X * 1 ^ 2 + (1 - Polynomial.X) * 1 ^ 2 := by ring
  rw [h]
  exact LukacsCone.add (LukacsCone.odd_left (e := 0) (by simp))
    (LukacsCone.odd_right (e := 0) (by simp))

private lemma lukacs_mono {d₁ d₂ : ℕ} {p : Polynomial ℝ} (h : d₁ ≤ d₂) (hp : LukacsCone d₁ p) :
    LukacsCone d₂ p := by
  induction d₂, h using Nat.le_induction with
  | base => exact hp
  | succ k _ ih => simpa using lukacs_mul ih lukacs_one

private lemma lukacs_C {c : ℝ} (hc : 0 ≤ c) : LukacsCone 0 (Polynomial.C c) := by
  have h : Polynomial.C c = (Polynomial.C (Real.sqrt c)) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt hc]
  rw [h]
  exact LukacsCone.even_sq (e := 0) (by simp)

/-- Every real polynomial nonnegative on `[0, 1]` of degree at most `d` lies in `LukacsCone d`. -/
private theorem lukacs_of_nonneg {d : ℕ} {p : Polynomial ℝ} (hdeg : p.natDegree ≤ d)
    (hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval t) : LukacsCone d p := by
  have hmain : ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ n →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval t) → LukacsCone n p := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hdeg hnn
      by_cases hp0 : p = 0
      · subst hp0; exact LukacsCone.zero n
      by_cases hd0 : p.natDegree = 0
      · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc : 0 ≤ p.coeff 0 := by
          have := hnn 0 ⟨le_rfl, zero_le_one⟩
          rwa [hpC, Polynomial.eval_C] at this
        rw [hpC]
        exact lukacs_mono (Nat.zero_le n) (lukacs_C hc)
      -- Since `p.natDegree ≥ 1`, `p.map (algebraMap ℝ ℂ)` has a root `z ∈ ℂ`!
      have hdeg_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hd0
      have hdegC : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
        exact Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hdegC
      by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
        have hr_root : p.IsRoot r := by
          have hev : (p.map (algebraMap ℝ ℂ)).eval z = ((p.eval r : ℝ) : ℂ) := by
            rw [hz_eq]
            simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) r (p := p)
          have h0 : ((p.eval r : ℝ) : ℂ) = 0 := hev.symm.trans hz
          exact Complex.ofReal_eq_zero.mp h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
        have hq_ne : q ≠ 0 := fun h0 => hp0 (by rw [hq, h0, mul_zero])
        have hq_deg : q.natDegree + 1 = p.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne,
            Polynomial.natDegree_X_sub_C, add_comm]
        by_cases hr0 : r ≤ 0
        · -- `X - r = (1 - r) * X + (-r) * (1 - X)` is in `LukacsCone 1`, and `q ≥ 0` on `[0, 1]`!
          have hq_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q.eval t := by
            intro t ht
            by_cases htr : t = r
            · -- `t = 0 = r`: by continuity from `t > 0`!
              have hlim : Tendsto (fun s : ℝ => q.eval s) (𝓝[>] 0) (𝓝 (q.eval 0)) :=
                q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ q.eval s := by
                filter_upwards [self_mem_nhdsWithin,
                  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s (hs0 : 0 < s)
                    (hs1 : s < 1)
                have hps := hnn s ⟨hs0.le, hs1.le⟩
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C] at hps
                exact nonneg_of_mul_nonneg_right hps (by linarith)
              have ht0 : t = 0 := by linarith [ht.1]
              rw [ht0]
              exact ge_of_tendsto hlim hev
            · have hpt := hnn t ht
              rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at hpt
              exact nonneg_of_mul_nonneg_right hpt (by
                have : r < t := lt_of_le_of_ne (hr0.trans ht.1) (Ne.symm htr)
                linarith)
          have hlin : LukacsCone 1 (Polynomial.X - Polynomial.C r) := by
            have heq : Polynomial.X - Polynomial.C r =
                Polynomial.X * (Polynomial.C (Real.sqrt (1 - r))) ^ 2 +
                (1 - Polynomial.X) * (Polynomial.C (Real.sqrt (-r))) ^ 2 := by
              rw [← map_pow, ← map_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
              simp only [map_sub, map_one, map_neg]
              ring
            rw [heq]
            exact LukacsCone.add (LukacsCone.odd_left (e := 0) (by simp))
              (LukacsCone.odd_right (e := 0) (by simp))
          have hq_luk := ih (n - 1) (by omega) q (by omega) hq_nn
          have hn_eq : 1 + (n - 1) = n := by omega
          rw [hq, ← hn_eq]
          exact lukacs_mul hlin hq_luk
        · by_cases hr1 : 1 ≤ r
          · -- `r - X = (r - 1) * X + r * (1 - X)` is in `LukacsCone 1`, and `-q ≥ 0` on `[0, 1]`!
            have hq_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (-q).eval t := by
              intro t ht
              by_cases htr : t = r
              · have ht1 : t = 1 := by linarith [ht.2]
                rw [ht1]
                have hlim : Tendsto (fun s : ℝ => (-q).eval s) (𝓝[<] 1) (𝓝 ((-q).eval 1)) :=
                  (-q).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ (-q).eval s := by
                  filter_upwards [self_mem_nhdsWithin,
                    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with s (hs1 : s < 1)
                      (hs0 : 0 < s)
                  have hps := hnn s ⟨hs0.le, hs1.le⟩
                  rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                    Polynomial.eval_C] at hps
                  have : 0 ≤ (r - s) * (-q.eval s) := by linarith
                  simpa using nonneg_of_mul_nonneg_right this (by linarith)
                exact ge_of_tendsto hlim hev
              · have hpt := hnn t ht
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C] at hpt
                have : 0 ≤ (r - t) * (-q.eval t) := by linarith
                simpa using nonneg_of_mul_nonneg_right this (by
                  have : t < r := lt_of_le_of_ne (ht.2.trans hr1) htr
                  linarith)
            have hlin : LukacsCone 1 (Polynomial.C r - Polynomial.X) := by
              have heq : Polynomial.C r - Polynomial.X =
                  Polynomial.X * (Polynomial.C (Real.sqrt (r - 1))) ^ 2 +
                  (1 - Polynomial.X) * (Polynomial.C (Real.sqrt r)) ^ 2 := by
                rw [← map_pow, ← map_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
                simp only [map_sub, map_one]
                ring
              rw [heq]
              exact LukacsCone.add (LukacsCone.odd_left (e := 0) (by simp))
                (LukacsCone.odd_right (e := 0) (by simp))
            have hq_luk := ih (n - 1) (by omega) (-q)
              (by rw [Polynomial.natDegree_neg]; omega) hq_nn
            have hn_eq : 1 + (n - 1) = n := by omega
            have hp_eq : p = (Polynomial.C r - Polynomial.X) * (-q) := by rw [hq]; ring
            rw [hp_eq, ← hn_eq]
            exact lukacs_mul hlin hq_luk
          · -- Interior root `r ∈ (0, 1)`: must be a double root!
            push Not at hr0 hr1
            have hq_root : q.IsRoot r := by
              by_contra hqr
              have hq_ne0 : q.eval r ≠ 0 := hqr
              -- If `q.eval r ≠ 0`, `p(t) = (t - r) * q(t)` changes sign across `r ∈ (0, 1)`!
              have hcont := q.continuous.continuousAt (x := r)
              rcases lt_or_gt_of_ne hq_ne0 with hneg | hpos
              · have hev : ∀ᶠ s in 𝓝 r, q.eval s < 0 := hcont.eventually (Iio_mem_nhds hneg)
                rw [Metric.eventually_nhds_iff] at hev
                obtain ⟨δ, hδ, hball⟩ := hev
                let ε := min (δ / 2) ((1 - r) / 2)
                have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (by linarith))
                have hmem : r + ε ∈ Icc (0 : ℝ) 1 :=
                  ⟨by linarith, by linarith [min_le_right (δ / 2) ((1 - r) / 2)]⟩
                have hq_neg : q.eval (r + ε) < 0 := hball (by
                  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
                  linarith [min_le_left (δ / 2) ((1 - r) / 2)])
                have hp_nn := hnn (r + ε) hmem
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, add_sub_cancel_left] at hp_nn
                nlinarith
              · have hev : ∀ᶠ s in 𝓝 r, 0 < q.eval s := hcont.eventually (Ioi_mem_nhds hpos)
                rw [Metric.eventually_nhds_iff] at hev
                obtain ⟨δ, hδ, hball⟩ := hev
                let ε := min (δ / 2) (r / 2)
                have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hr0)
                have hmem : r - ε ∈ Icc (0 : ℝ) 1 :=
                  ⟨by linarith [min_le_right (δ / 2) (r / 2)], by linarith⟩
                have hq_pos : 0 < q.eval (r - ε) := hball (by
                  rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
                  linarith [min_le_left (δ / 2) (r / 2)])
                have hp_nn := hnn (r - ε) hmem
                rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, sub_sub_cancel_left] at hp_nn
                nlinarith
            obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq_root
            have hp_eq : p = (Polynomial.X - Polynomial.C r) ^ 2 * q₂ := by
              rw [hq, hq₂]; ring
            have hq₂_ne : q₂ ≠ 0 := fun h0 => hp0 (by rw [hp_eq, h0, mul_zero])
            have hq₂_deg : q₂.natDegree + 2 = p.natDegree := by
              rw [hp_eq, Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r))
                hq₂_ne, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, add_comm]
            have hq₂_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q₂.eval t := by
              intro t ht
              by_cases htr : t = r
              · subst htr
                have hlim : Tendsto (fun s : ℝ => q₂.eval s) (𝓝[>] r) (𝓝 (q₂.eval r)) :=
                  q₂.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have hev : ∀ᶠ s in 𝓝[>] r, 0 ≤ q₂.eval s := by
                  filter_upwards [self_mem_nhdsWithin,
                    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr1)] with s (hs : r < s) (hs1 : s < 1)
                  have hps := hnn s ⟨hr0.le.trans hs.le, hs1.le⟩
                  rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C] at hps
                  exact nonneg_of_mul_nonneg_right hps (sq_pos_of_pos (sub_pos.mpr hs))
                exact ge_of_tendsto hlim hev
              · have hpt := hnn t ht
                rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at hpt
                exact nonneg_of_mul_nonneg_right hpt (sq_pos_of_ne_zero (sub_ne_zero.mpr htr))
            have hsq : LukacsCone 2 ((Polynomial.X - Polynomial.C r) ^ 2) :=
              LukacsCone.even_sq (e := 1) (by rw [Polynomial.natDegree_X_sub_C])
            have hq₂_luk := ih (n - 2) (by omega) q₂ (by omega) hq₂_nn
            have hn_eq : 2 + (n - 2) = n := by omega
            rw [hp_eq, ← hn_eq]
            exact lukacs_mul hsq hq₂_luk
      · -- Non-real root `z` (`z.im ≠ 0`): quadratic factor `(X - z.re)^2 + z.im^2 ∣ p`!
        let α := z.re
        let β := z.im
        let quad : Polynomial ℝ := (Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)
        have hquad_pos : ∀ t : ℝ, 0 < quad.eval t := fun t => by
          simp only [quad, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          have hβ : 0 < β ^ 2 := sq_pos_of_ne_zero hzim
          positivity
        have hquad_deg : quad.natDegree = 2 := by
          have h1 : quad = Polynomial.X ^ 2 + (Polynomial.C (-2 * α) * Polynomial.X +
              Polynomial.C (α ^ 2 + β ^ 2)) := by
            simp only [quad, map_add, map_mul, map_neg, map_ofNat, map_pow]
            ring
          have hlt : (Polynomial.C (-2 * α) * Polynomial.X +
              Polynomial.C (α ^ 2 + β ^ 2)).natDegree <
              (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
            have hA : (Polynomial.C (-2 * α) * Polynomial.X).natDegree ≤ 1 :=
              Polynomial.natDegree_mul_le.trans
                (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
            have hB : (Polynomial.C (α ^ 2 + β ^ 2)).natDegree ≤ 0 := by
              rw [Polynomial.natDegree_C]
            have hAB := Polynomial.natDegree_add_le (Polynomial.C (-2 * α) * Polynomial.X)
              (Polynomial.C (α ^ 2 + β ^ 2))
            rw [Polynomial.natDegree_X_pow]
            omega
          rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        have hquad_monic : quad.Monic := by
          have h1 : quad = Polynomial.X ^ 2 + (Polynomial.C (-2 * α) * Polynomial.X +
              Polynomial.C (α ^ 2 + β ^ 2)) := by
            simp only [quad, map_add, map_mul, map_neg, map_ofNat, map_pow]; ring
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hquad_deg, h1]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
            OfNat.ofNat_ne_zero, ite_false, add_zero]
          norm_num
        let q := p /ₘ quad
        let R := p %ₘ quad
        have hdiv : R + quad * q = p := Polynomial.modByMonic_add_div p quad
        have hR_deg : R.degree < quad.degree := Polynomial.degree_modByMonic_lt p hquad_monic
        have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, add_zero]
            have hlt : R.natDegree < k + 2 := by
              by_cases hR0 : R = 0
              · simp [hR0]
              · have h2 : (R.natDegree : WithBot ℕ) < (quad.natDegree : WithBot ℕ) := by
                  rwa [← Polynomial.degree_eq_natDegree hR0,
                    ← Polynomial.degree_eq_natDegree hquad_monic.ne_zero]
                have h3 : R.natDegree < quad.natDegree := WithBot.coe_lt_coe.mp h2
                omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        have hquad_z : (quad.map (algebraMap ℝ ℂ)).eval z = 0 := by
          simp only [quad, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
            Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          have hz_decomp : z - (α : ℂ) = (β : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [α, β]
          change (z - (α : ℂ)) ^ 2 + ((β ^ 2 : ℝ) : ℂ) = 0
          rw [hz_decomp, mul_pow, Complex.I_sq]
          push_cast; ring
        have hR_z : (R.map (algebraMap ℝ ℂ)).eval z = 0 := by
          have hmap := congrArg (fun f => (f.map (algebraMap ℝ ℂ)).eval z) hdiv
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
            Polynomial.eval_mul, hquad_z, zero_mul, add_zero] at hmap
          exact hmap.trans hz
        have hR0 : R = 0 := by
          rw [hR_eq] at hR_z ⊢
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hR_z
          have him := congrArg Complex.im hR_z
          simp only [Complex.coe_algebraMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
          have hc1 : R.coeff 1 = 0 := (mul_eq_zero.mp him).resolve_right hzim
          rw [hc1] at hR_z ⊢
          simp only [Complex.coe_algebraMap, Complex.ofReal_zero, zero_mul, zero_add,
            Complex.ofReal_eq_zero] at hR_z
          simp [hR_z]
        have hp_eq : p = quad * q := by rw [← hdiv, hR0, zero_add]
        have hq_ne : q ≠ 0 := fun h0 => hp0 (by rw [hp_eq, h0, mul_zero])
        have hq_deg : q.natDegree + 2 = p.natDegree := by
          have hmul := Polynomial.natDegree_mul (p := quad) (q := q) hquad_monic.ne_zero hq_ne
          rw [← hp_eq, hquad_deg] at hmul
          omega
        have hq_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q.eval t := fun t ht => by
          have hpt := hnn t ht
          rw [hp_eq, Polynomial.eval_mul] at hpt
          exact nonneg_of_mul_nonneg_right hpt (hquad_pos t)
        have hquad_luk : LukacsCone 2 quad := by
          refine LukacsCone.add (LukacsCone.even_sq (e := 1) (by rw [Polynomial.natDegree_X_sub_C]))
            ?_
          have : Polynomial.C (β ^ 2) = (Polynomial.C β) ^ 2 := by rw [← map_pow]
          rw [this]
          exact LukacsCone.even_sq (e := 1) (by simp)
        have hq_luk := ih (n - 2) (by omega) q (by omega) hq_nn
        have hn_eq : 2 + (n - 2) = n := by omega
        rw [hp_eq, ← hn_eq]
        exact lukacs_mul hquad_luk hq_luk
  exact hmain d p hdeg hnn

/-- Evaluation of a polynomial against a consecutive moment vector `m : Iic d → ℝ`. -/
private def polyPair (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ j : Finset.Iic d, p.coeff j.val * m j

private lemma polyPair_add (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) (p q : Polynomial ℝ) :
    polyPair d m (p + q) = polyPair d m p + polyPair d m q := by
  simp only [polyPair, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma polyPair_sub (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) (p q : Polynomial ℝ) :
    polyPair d m (p - q) = polyPair d m p - polyPair d m q := by
  simp only [polyPair, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

private lemma polyPair_C_mul (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) (c : ℝ) (p : Polynomial ℝ) :
    polyPair d m (Polynomial.C c * p) = c * polyPair d m p := by
  simp only [polyPair, Polynomial.coeff_C_mul, mul_assoc, Finset.mul_sum]

private lemma polyPair_sum {ι : Type*} (s : Finset ι) (d : ℕ) (m : ↥(Finset.Iic d) → ℝ)
    (f : ι → Polynomial ℝ) :
    polyPair d m (∑ i ∈ s, f i) = ∑ i ∈ s, polyPair d m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyPair]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, polyPair_add, ih, Finset.sum_insert ha]

private lemma polyPair_X_pow (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) (k : ℕ) :
    polyPair d m (Polynomial.X ^ k) =
      if h : k ≤ d then m ⟨k, Finset.mem_Iic.mpr h⟩ else 0 := by
  unfold polyPair
  by_cases hk : k ≤ d
  · rw [dite_eq_left hk]
    rw [Finset.sum_eq_single ⟨k, Finset.mem_Iic.mpr hk⟩]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hne
      have hval : j.val ≠ k := fun h => hne (Subtype.ext h)
      simp [Polynomial.coeff_X_pow, hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hval : j.val ≠ k := fun h => hk (h ▸ Finset.mem_Iic.mp j.property)
    simp [Polynomial.coeff_X_pow, hval]

private lemma poly_eq_sum_fin {n : ℕ} (A : Polynomial ℝ) (hA : A.natDegree < n) :
    A = ∑ i : Fin n, Polynomial.C (A.coeff i.val) * Polynomial.X ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (A.coeff i) * Polynomial.X ^ i) n]
  exact Polynomial.as_sum_range_C_mul_X_pow' A hA

private lemma polyPair_nonneg_of_hausdorffPSD {d : ℕ} {m : ↥(Finset.Iic d) → ℝ}
    (hm : hausdorffPSD d m) {p : Polynomial ℝ} (hp : LukacsCone d p) :
    0 ≤ polyPair d m p := by
  have hquad_pos : ∀ {n : ℕ} (f : ℕ → ℝ) (hpsd : (hankelFin n f).PosSemidef) (v : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * f (i.val + j.val) * v j := by
    intro n f hpsd v
    have h0 : 0 ≤ star v ⬝ᵥ (hankelFin n f).mulVec v :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    simpa [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      mul_left_comm, mul_comm] using h0
  induction hp with
  | zero _ => simp [polyPair]
  | add _ _ ih₁ ih₂ =>
    rw [polyPair_add]; exact add_nonneg (ih₁ hm) (ih₂ hm)
  | @even_sq e A hA =>
    have hev : Even (2 * e) := ⟨e, by omega⟩
    dsimp only [hausdorffPSD] at hm
    rw [ite_eq_left hev, Nat.mul_div_cancel_left e two_pos] at hm
    have h0 := hquad_pos (fun j => if h : j ≤ 2 * e then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0)
      hm.1 (fun i : Fin (e + 1) => A.coeff i.val)
    have hA_eq := poly_eq_sum_fin A (by omega : A.natDegree < e + 1)
    have heq : polyPair (2 * e) m (A ^ 2) =
        ∑ i : Fin (e + 1), ∑ j : Fin (e + 1),
          A.coeff i.val * (if h : i.val + j.val ≤ 2 * e then
            m ⟨i.val + j.val, Finset.mem_Iic.mpr h⟩ else 0) * A.coeff j.val := by
      conv_lhs => rw [sq, hA_eq]
      rw [Finset.sum_mul, polyPair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : Polynomial.C (A.coeff i.val) * Polynomial.X ^ i.val *
          (Polynomial.C (A.coeff j.val) * Polynomial.X ^ j.val) =
          Polynomial.C (A.coeff i.val * A.coeff j.val) * Polynomial.X ^ (i.val + j.val) := by
        rw [map_mul, pow_add]; ring
      rw [hterm, polyPair_C_mul, polyPair_X_pow]
      ring
    linarith
  | @even_mid e B hB =>
    have hev : Even (2 * e) := ⟨e, by omega⟩
    dsimp only [hausdorffPSD] at hm
    rw [ite_eq_left hev, Nat.mul_div_cancel_left e two_pos] at hm
    let s : ℕ → ℝ := fun j => if h : j ≤ 2 * e then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0
    have h0 := hquad_pos (fun j => s (j + 1) - s (j + 2)) hm.2 (fun i : Fin e => B.coeff i.val)
    have hB_eq := poly_eq_sum_fin B (by omega : B.natDegree < e)
    have heq : polyPair (2 * e) m (Polynomial.X * (1 - Polynomial.X) * B ^ 2) =
        ∑ i : Fin e, ∑ j : Fin e,
          B.coeff i.val * (s (i.val + j.val + 1) - s (i.val + j.val + 2)) * B.coeff j.val := by
      conv_lhs => rw [sq, hB_eq]
      rw [Finset.sum_mul, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : Polynomial.X * (1 - Polynomial.X) *
          (Polynomial.C (B.coeff i.val) * Polynomial.X ^ i.val *
            (Polynomial.C (B.coeff j.val) * Polynomial.X ^ j.val)) =
          Polynomial.C (B.coeff i.val * B.coeff j.val) *
            (Polynomial.X ^ (i.val + j.val + 1) - Polynomial.X ^ (i.val + j.val + 2)) := by
        rw [map_mul, pow_add, pow_add, pow_add, pow_one, sq]; ring
      rw [hterm, polyPair_C_mul, polyPair_sub, polyPair_X_pow, polyPair_X_pow]
      dsimp only [s]; ring
    linarith
  | @odd_left e A hA =>
    have hodd : ¬ Even (2 * e + 1) := by simp
    have hdiv : (2 * e + 1) / 2 = e := by omega
    dsimp only [hausdorffPSD] at hm
    rw [ite_eq_right hodd, hdiv] at hm
    let s : ℕ → ℝ := fun j => if h : j ≤ 2 * e + 1 then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0
    have h0 := hquad_pos (fun j => s (j + 1)) hm.1 (fun i : Fin (e + 1) => A.coeff i.val)
    have hA_eq := poly_eq_sum_fin A (by omega : A.natDegree < e + 1)
    have heq : polyPair (2 * e + 1) m (Polynomial.X * A ^ 2) =
        ∑ i : Fin (e + 1), ∑ j : Fin (e + 1),
          A.coeff i.val * s (i.val + j.val + 1) * A.coeff j.val := by
      conv_lhs => rw [sq, hA_eq]
      rw [Finset.sum_mul, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : Polynomial.X * (Polynomial.C (A.coeff i.val) * Polynomial.X ^ i.val *
          (Polynomial.C (A.coeff j.val) * Polynomial.X ^ j.val)) =
          Polynomial.C (A.coeff i.val * A.coeff j.val) * Polynomial.X ^ (i.val + j.val + 1) := by
        rw [map_mul, pow_add, pow_add, pow_one]; ring
      rw [hterm, polyPair_C_mul, polyPair_X_pow]
      dsimp only [s]; ring
    linarith
  | @odd_right e B hB =>
    have hodd : ¬ Even (2 * e + 1) := by simp
    have hdiv : (2 * e + 1) / 2 = e := by omega
    dsimp only [hausdorffPSD] at hm
    rw [ite_eq_right hodd, hdiv] at hm
    let s : ℕ → ℝ := fun j => if h : j ≤ 2 * e + 1 then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0
    have h0 := hquad_pos (fun j => s j - s (j + 1)) hm.2 (fun i : Fin (e + 1) => B.coeff i.val)
    have hB_eq := poly_eq_sum_fin B (by omega : B.natDegree < e + 1)
    have heq : polyPair (2 * e + 1) m ((1 - Polynomial.X) * B ^ 2) =
        ∑ i : Fin (e + 1), ∑ j : Fin (e + 1),
          B.coeff i.val * (s (i.val + j.val) - s (i.val + j.val + 1)) * B.coeff j.val := by
      conv_lhs => rw [sq, hB_eq]
      rw [Finset.sum_mul, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, polyPair_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : (1 - Polynomial.X) * (Polynomial.C (B.coeff i.val) * Polynomial.X ^ i.val *
          (Polynomial.C (B.coeff j.val) * Polynomial.X ^ j.val)) =
          Polynomial.C (B.coeff i.val * B.coeff j.val) *
            (Polynomial.X ^ (i.val + j.val) - Polynomial.X ^ (i.val + j.val + 1)) := by
        rw [map_mul, pow_add, pow_add, pow_one]; ring
      rw [hterm, polyPair_C_mul, polyPair_sub, polyPair_X_pow, polyPair_X_pow]
      dsimp only [s]; ring
    linarith

private lemma hankel_posSemidef_of_nonneg_quad {n : ℕ} (f : ℕ → ℝ)
    (h : ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * f (i.val + j.val) * v j) :
    (hankelFin n f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp [hankelFin, add_comm]
  · simpa [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      mul_left_comm, mul_comm] using h v

/-- For consecutive exponents, the two parity-dependent Hankel inequalities characterize
membership in the moment cone: K. Schmüdgen, *The Moment Problem* (2017), Theorems 10.1–10.2,
as cited in Rosen–Scholten–Vinzant, Theorem 4.1. Degree zero reduces to `0 ≤ m₀`. -/
public theorem consecutiveMomentCone_eq_psd (d : ℕ) :
    momentCone (Finset.Iic d) = {m | hausdorffPSD d m} := by
  have hAne : (Finset.Iic d).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩
  have hmin0 : (Finset.Iic d).min' hAne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le d))) (Nat.zero_le _)
  apply Set.Subset.antisymm
  · let P : PointedCone ℝ (↥(Finset.Iic d) → ℝ) := {
      carrier := {m | hausdorffPSD d m}
      zero_mem' := by
        dsimp only [Set.mem_ofPred_eq, hausdorffPSD]
        split_ifs
        · exact ⟨hankel_posSemidef_of_nonneg_quad _ fun _ => by simp,
            hankel_posSemidef_of_nonneg_quad _ fun _ => by simp⟩
        · exact ⟨hankel_posSemidef_of_nonneg_quad _ fun _ => by simp,
            hankel_posSemidef_of_nonneg_quad _ fun _ => by simp⟩
      add_mem' := by
        intro m₁ m₂ hm₁ hm₂
        by_cases hev : Even d
        · simp only [Set.mem_ofPred_eq, hausdorffPSD, ite_eq_left hev] at hm₁ hm₂ ⊢
          refine ⟨?_, ?_⟩
          · have hadd : hankelFin (d / 2 + 1)
                (fun j => if h : j ≤ d then (m₁ + m₂) ⟨j, Finset.mem_Iic.mpr h⟩ else 0) =
                hankelFin (d / 2 + 1)
                  (fun j => if h : j ≤ d then m₁ ⟨j, Finset.mem_Iic.mpr h⟩ else 0) +
                hankelFin (d / 2 + 1)
                  (fun j => if h : j ≤ d then m₂ ⟨j, Finset.mem_Iic.mpr h⟩ else 0) := by
              ext i j; simp only [hankelFin, Matrix.add_apply]; split_ifs <;> simp
            rw [hadd]; exact hm₁.1.add hm₂.1
          · have hadd : hankelFin (d / 2)
                (fun j => (if h : j + 1 ≤ d then (m₁ + m₂) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                  (if h : j + 2 ≤ d then (m₁ + m₂) ⟨j + 2, Finset.mem_Iic.mpr h⟩ else 0)) =
                hankelFin (d / 2)
                  (fun j => (if h : j + 1 ≤ d then m₁ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 2 ≤ d then m₁ ⟨j + 2, Finset.mem_Iic.mpr h⟩ else 0)) +
                hankelFin (d / 2)
                  (fun j => (if h : j + 1 ≤ d then m₂ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 2 ≤ d then m₂ ⟨j + 2, Finset.mem_Iic.mpr h⟩ else 0)) := by
              ext i j; simp only [hankelFin, Matrix.add_apply]; split_ifs <;> simp <;> ring
            rw [hadd]; exact hm₁.2.add hm₂.2
        · simp only [Set.mem_ofPred_eq, hausdorffPSD, ite_eq_right hev] at hm₁ hm₂ ⊢
          refine ⟨?_, ?_⟩
          · have hadd : hankelFin (d / 2 + 1)
                (fun j => if h : j + 1 ≤ d then (m₁ + m₂) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) =
                hankelFin (d / 2 + 1)
                  (fun j => if h : j + 1 ≤ d then m₁ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) +
                hankelFin (d / 2 + 1)
                  (fun j => if h : j + 1 ≤ d then m₂ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) := by
              ext i j; simp only [hankelFin, Matrix.add_apply]; split_ifs <;> simp
            rw [hadd]; exact hm₁.1.add hm₂.1
          · have hadd : hankelFin (d / 2 + 1)
                (fun j => (if h : j ≤ d then (m₁ + m₂) ⟨j, Finset.mem_Iic.mpr h⟩ else 0) -
                  (if h : j + 1 ≤ d then (m₁ + m₂) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0)) =
                hankelFin (d / 2 + 1)
                  (fun j => (if h : j ≤ d then m₁ ⟨j, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 1 ≤ d then m₁ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0)) +
                hankelFin (d / 2 + 1)
                  (fun j => (if h : j ≤ d then m₂ ⟨j, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 1 ≤ d then m₂ ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0)) := by
              ext i j; simp only [hankelFin, Matrix.add_apply]; split_ifs <;> simp <;> ring
            rw [hadd]; exact hm₁.2.add hm₂.2
      smul_mem' := by
        intro c m hm
        have hsmul_apply : ∀ x : Finset.Iic d, (c • m) x = c.val * m x := fun _ => rfl
        by_cases hev : Even d
        · simp only [Set.mem_ofPred_eq, hausdorffPSD, ite_eq_left hev] at hm ⊢
          refine ⟨?_, ?_⟩
          · have hsm : hankelFin (d / 2 + 1)
                (fun j => if h : j ≤ d then (c • m) ⟨j, Finset.mem_Iic.mpr h⟩ else 0) =
                c.val • hankelFin (d / 2 + 1)
                  (fun j => if h : j ≤ d then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0) := by
              ext i j; simp only [hankelFin, Matrix.smul_apply, smul_eq_mul, hsmul_apply]
              split_ifs <;> ring
            rw [hsm]; exact hm.1.smul c.property
          · have hsm : hankelFin (d / 2)
                (fun j => (if h : j + 1 ≤ d then (c • m) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                  (if h : j + 2 ≤ d then (c • m) ⟨j + 2, Finset.mem_Iic.mpr h⟩ else 0)) =
                c.val • hankelFin (d / 2)
                  (fun j => (if h : j + 1 ≤ d then m ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 2 ≤ d then m ⟨j + 2, Finset.mem_Iic.mpr h⟩ else 0)) := by
              ext i j; simp only [hankelFin, Matrix.smul_apply, smul_eq_mul, hsmul_apply]
              split_ifs <;> ring
            rw [hsm]; exact hm.2.smul c.property
        · simp only [Set.mem_ofPred_eq, hausdorffPSD, ite_eq_right hev] at hm ⊢
          refine ⟨?_, ?_⟩
          · have hsm : hankelFin (d / 2 + 1)
                (fun j => if h : j + 1 ≤ d then (c • m) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) =
                c.val • hankelFin (d / 2 + 1)
                  (fun j => if h : j + 1 ≤ d then m ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0) := by
              ext i j; simp only [hankelFin, Matrix.smul_apply, smul_eq_mul, hsmul_apply]
              split_ifs <;> ring
            rw [hsm]; exact hm.1.smul c.property
          · have hsm : hankelFin (d / 2 + 1)
                (fun j => (if h : j ≤ d then (c • m) ⟨j, Finset.mem_Iic.mpr h⟩ else 0) -
                  (if h : j + 1 ≤ d then (c • m) ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0)) =
                c.val • hankelFin (d / 2 + 1)
                  (fun j => (if h : j ≤ d then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0) -
                    (if h : j + 1 ≤ d then m ⟨j + 1, Finset.mem_Iic.mpr h⟩ else 0)) := by
              ext i j; simp only [hankelFin, Matrix.smul_apply, smul_eq_mul, hsmul_apply]
              split_ifs <;> ring
            rw [hsm]; exact hm.2.smul c.property }
    have hsub : momentPointedCone (Finset.Iic d) ≤ P := by
      rw [momentPointedCone_eq_hull (Finset.Iic d) hAne]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [SetLike.mem_coe, P, Set.mem_ofPred_eq, hausdorffPSD]
      split_ifs with hev
      · refine ⟨hankel_posSemidef_of_nonneg_quad _ fun v => ?_,
          hankel_posSemidef_of_nonneg_quad _ fun v => ?_⟩
        · have heq : ∑ i : Fin (d / 2 + 1), ∑ j : Fin (d / 2 + 1),
              v i * (if h : i.val + j.val ≤ d then
                shiftedCurve (Finset.Iic d) hAne t ⟨i.val + j.val, Finset.mem_Iic.mpr h⟩ else 0) *
                v j = (∑ i : Fin (d / 2 + 1), v i * t ^ i.val) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hle : i.val + j.val ≤ d := by
              have := i.isLt; have := j.isLt; obtain ⟨e, rfl⟩ := hev; omega
            rw [dite_eq_left hle]
            simp only [shiftedCurve, hmin0, Nat.sub_zero, pow_add]; ring
          rw [heq]; positivity
        · have heq : ∑ i : Fin (d / 2), ∑ j : Fin (d / 2),
              v i * ((if h : i.val + j.val + 1 ≤ d then
                shiftedCurve (Finset.Iic d) hAne t
                  ⟨i.val + j.val + 1, Finset.mem_Iic.mpr h⟩ else 0) -
                (if h : i.val + j.val + 2 ≤ d then
                shiftedCurve (Finset.Iic d) hAne t
                  ⟨i.val + j.val + 2, Finset.mem_Iic.mpr h⟩ else 0)) *
                v j = t * (1 - t) * (∑ i : Fin (d / 2), v i * t ^ i.val) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hle1 : i.val + j.val + 1 ≤ d := by
              have := i.isLt; have := j.isLt; obtain ⟨e, rfl⟩ := hev; omega
            have hle2 : i.val + j.val + 2 ≤ d := by
              have := i.isLt; have := j.isLt; obtain ⟨e, rfl⟩ := hev; omega
            rw [dite_eq_left hle1, dite_eq_left hle2]
            simp only [shiftedCurve, hmin0, Nat.sub_zero, pow_add, pow_one, sq]; ring
          rw [heq]
          exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
      · refine ⟨hankel_posSemidef_of_nonneg_quad _ fun v => ?_,
          hankel_posSemidef_of_nonneg_quad _ fun v => ?_⟩
        · have heq : ∑ i : Fin (d / 2 + 1), ∑ j : Fin (d / 2 + 1),
              v i * (if h : i.val + j.val + 1 ≤ d then
                shiftedCurve (Finset.Iic d) hAne t
                  ⟨i.val + j.val + 1, Finset.mem_Iic.mpr h⟩ else 0) *
                v j = t * (∑ i : Fin (d / 2 + 1), v i * t ^ i.val) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hle : i.val + j.val + 1 ≤ d := by
              have := i.isLt; have := j.isLt
              have hmod : d % 2 = 1 := Nat.not_even_iff.mp hev
              omega
            rw [dite_eq_left hle]
            simp only [shiftedCurve, hmin0, Nat.sub_zero, pow_add, pow_one]; ring
          rw [heq]
          exact mul_nonneg ht.1 (sq_nonneg _)
        · have heq : ∑ i : Fin (d / 2 + 1), ∑ j : Fin (d / 2 + 1),
              v i * ((if h : i.val + j.val ≤ d then
                shiftedCurve (Finset.Iic d) hAne t ⟨i.val + j.val, Finset.mem_Iic.mpr h⟩ else 0) -
                (if h : i.val + j.val + 1 ≤ d then
                shiftedCurve (Finset.Iic d) hAne t
                  ⟨i.val + j.val + 1, Finset.mem_Iic.mpr h⟩ else 0)) *
                v j = (1 - t) * (∑ i : Fin (d / 2 + 1), v i * t ^ i.val) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hle1 : i.val + j.val ≤ d := by
              have := i.isLt; have := j.isLt
              have hmod : d % 2 = 1 := Nat.not_even_iff.mp hev
              omega
            have hle2 : i.val + j.val + 1 ≤ d := by
              have := i.isLt; have := j.isLt
              have hmod : d % 2 = 1 := Nat.not_even_iff.mp hev
              omega
            rw [dite_eq_left hle1, dite_eq_left hle2]
            simp only [shiftedCurve, hmin0, Nat.sub_zero, pow_add, pow_one]; ring
          rw [heq]
          exact mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    exact hsub
  · -- `{m | hausdorffPSD d m} ⊆ momentCone (Iic d)` via Hahn-Banach + Lukács!
    intro m hm
    by_contra hnot
    have hclosed : IsClosed (momentCone (Finset.Iic d)) := isClosed_closure
    obtain ⟨L, u, hLu, hLm⟩ :=
      geometric_hahn_banach_closed_point (momentPointedCone (Finset.Iic d)).convex hclosed hnot
    have hL0 : 0 < u := by simpa using hLu 0 (momentPointedCone (Finset.Iic d)).zero_mem
    have hL_nonpos : ∀ x ∈ momentCone (Finset.Iic d), L x ≤ 0 := by
      intro x hx
      by_contra hpos; push Not at hpos
      have hbig : L ((u / L x + 1) • x) < u :=
        hLu _ ((momentPointedCone (Finset.Iic d)).smul_mem (by positivity) hx)
      rw [map_smul, smul_eq_mul] at hbig
      have : (u / L x + 1) * L x = u + L x := by field_simp [hpos.ne']
      linarith
    have hLm_pos : 0 < L m := by linarith
    let c : Finset.Iic d → ℝ := fun j => -L (Pi.single j 1)
    have hL_coord : ∀ x : Finset.Iic d → ℝ, -L x = ∑ j : Finset.Iic d, c j * x j := by
      intro x
      conv_lhs => rw [show x = ∑ j : Finset.Iic d, x j • Pi.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring
    let p : Polynomial ℝ := shiftedPoly (Finset.Iic d) hAne c
    have hp_deg : p.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [show p = shiftedPoly (Finset.Iic d) hAne c from rfl, shiftedPoly, coeff_finset_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_monomial, hmin0, Nat.sub_zero]
      have hj : j.val ≤ d := Finset.mem_Iic.mp j.property
      exact Finsupp.single_eq_of_ne (by omega)
    have hp_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval t := by
      intro t ht
      rw [show p = shiftedPoly (Finset.Iic d) hAne c from rfl, eval_shiftedPoly]
      change 0 ≤ ∑ j : Finset.Iic d, c j * shiftedCurve (Finset.Iic d) hAne t j
      rw [← hL_coord]
      have := hL_nonpos _ (shiftedCurve_mem_momentCone (Finset.Iic d) hAne ht)
      linarith
    have hp_luk : LukacsCone d p := lukacs_of_nonneg hp_deg hp_nn
    have hpair_nn : 0 ≤ polyPair d m p := polyPair_nonneg_of_hausdorffPSD hm hp_luk
    have hpair_eq : polyPair d m p = -L m := by
      rw [hL_coord]
      unfold polyPair
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc := coeff_shiftedPoly (Finset.Iic d) hAne c j
      rw [hmin0, Nat.sub_zero] at hc
      rw [hc]
    linarith

/-! ### Section 5: Theorem 5 (`image_consecutiveMomentCone`) -/

private lemma integral_indicator_Iic (a : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in (0 : ℝ)..1, x ^ a * (if x ≤ t then (1 : ℝ) else 0) = t ^ (a + 1) / ((a : ℝ) + 1) := by
  have heq : (∫ x in (0 : ℝ)..1, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) =
      (∫ x in (0 : ℝ)..t, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) +
      (∫ x in t..1, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact ((continuous_id.pow a).intervalIntegrable 0 t).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
          rw [Set.uIoc_of_le ht0] at hx; simp [hx.2])
    · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
          rw [Set.uIoc_of_le ht1] at hx; simp [not_le.mpr hx.1])
  rw [heq]
  have h1 : (∫ x in (0 : ℝ)..t, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) =
      t ^ (a + 1) / ((a : ℝ) + 1) := by
    have hcongr : (∫ x in (0 : ℝ)..t, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) =
        ∫ x in (0 : ℝ)..t, x ^ a := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le ht0] at hx
      simp [hx.2]
    rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
  have h2 : (∫ x in t..1, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) = 0 := by
    have hcongr : (∫ x in t..1, x ^ a * (if x ≤ t then (1 : ℝ) else 0)) =
        ∫ _x in t..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le ht1] at hx
      simp [not_le.mpr hx.1]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h1, h2, add_zero]

private lemma integral_indicator_Ioi (a : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in (0 : ℝ)..1, x ^ a * (if t < x then (1 : ℝ) else 0) =
      (1 - t ^ (a + 1)) / ((a : ℝ) + 1) := by
  have heq : (∫ x in (0 : ℝ)..1, x ^ a * (if t < x then (1 : ℝ) else 0)) =
      (∫ x in (0 : ℝ)..t, x ^ a * (if t < x then (1 : ℝ) else 0)) +
      (∫ x in t..1, x ^ a * (if t < x then (1 : ℝ) else 0)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
          rw [Set.uIoc_of_le ht0] at hx; simp [not_lt.mpr hx.2])
    · exact ((continuous_id.pow a).intervalIntegrable t 1).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
          rw [Set.uIoc_of_le ht1] at hx; simp [hx.1])
  rw [heq]
  have h1 : (∫ x in (0 : ℝ)..t, x ^ a * (if t < x then (1 : ℝ) else 0)) = 0 := by
    have hcongr : (∫ x in (0 : ℝ)..t, x ^ a * (if t < x then (1 : ℝ) else 0)) =
        ∫ _x in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le ht0] at hx
      simp [not_lt.mpr hx.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have h2 : (∫ x in t..1, x ^ a * (if t < x then (1 : ℝ) else 0)) =
      (1 - t ^ (a + 1)) / ((a : ℝ) + 1) := by
    have hcongr : (∫ x in t..1, x ^ a * (if t < x then (1 : ℝ) else 0)) =
        ∫ x in t..1, x ^ a := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.uIoc_of_le ht1] at hx
      simp [hx.1]
    rw [hcongr, integral_pow, one_pow]
  rw [h1, h2, zero_add]

private lemma densityMoment_decreasing_step (A : Finset ℕ) (hA : A.Nonempty) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    densityMoment A (fun x => if x ≤ t then (t ^ (A.min' hA + 1))⁻¹ else 0) =
      momentProjection A hA (some .decreasing)
        (shiftedCurve (Finset.Iic (A.max' hA)) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ t) := by
  have hdne : (Finset.Iic (A.max' hA)).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  have hmin0 : (Finset.Iic (A.max' hA)).min' hdne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le _))) (Nat.zero_le _)
  funext a
  have h1 : densityMoment A (fun x => if x ≤ t then (t ^ (A.min' hA + 1))⁻¹ else 0) a =
      (t ^ (A.min' hA + 1))⁻¹ *
        (∫ x in (0 : ℝ)..1, x ^ a.val * (if x ≤ t then (1 : ℝ) else 0)) := by
    unfold densityMoment
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    by_cases h : x ≤ t <;> simp [h]; ring
  rw [h1, integral_indicator_Iic a.val ht0.le ht1]
  simp only [momentProjection, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero]
  have hle : A.min' hA ≤ a.val := A.min'_le a.val a.property
  have hexp : a.val + 1 = (a.val - A.min' hA) + (A.min' hA + 1) := by omega
  rw [hexp, pow_add]
  have htne : t ^ (A.min' hA + 1) ≠ 0 := pow_ne_zero _ ht0.ne'
  have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp [htne, ha1]
  ring

private lemma densityMoment_increasing_step (A : Finset ℕ) (hA : A.Nonempty) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    densityMoment A (fun x => if t < x then (1 - t)⁻¹ else 0) =
      momentProjection A hA (some .increasing)
        (shiftedCurve (Finset.Iic (A.max' hA)) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩ t) := by
  have hdne : (Finset.Iic (A.max' hA)).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  have hmin0 : (Finset.Iic (A.max' hA)).min' hdne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le _))) (Nat.zero_le _)
  funext a
  have h1 : densityMoment A (fun x => if t < x then (1 - t)⁻¹ else 0) a =
      (1 - t)⁻¹ * (∫ x in (0 : ℝ)..1, x ^ a.val * (if t < x then (1 : ℝ) else 0)) := by
    unfold densityMoment
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    by_cases h : t < x <;> simp [h]; ring
  rw [h1, integral_indicator_Ioi a.val ht0 ht1.le]
  simp only [momentProjection, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul]
  have hsum_eq : (∑ j : Finset.Iic (A.max' hA),
      (if j.val ≤ a.val then LinearMap.proj (R := ℝ) j else 0)
        (shiftedCurve (Finset.Iic (A.max' hA)) hdne t)) =
      ∑ j ∈ Finset.range (a.val + 1), t ^ j := by
    have hstep : ∀ j : Finset.Iic (A.max' hA),
        (if j.val ≤ a.val then LinearMap.proj (R := ℝ) j else 0)
          (shiftedCurve (Finset.Iic (A.max' hA)) hdne t) =
        if j.val ≤ a.val then t ^ j.val else 0 := fun j => by
      split_ifs <;> simp [shiftedCurve, hmin0]
    rw [Finset.sum_congr rfl fun j _ => hstep j, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun x _ y _ h => Subtype.ext h)
      (fun k hk => ?_) (fun _ _ => rfl)
    have hka : k ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨⟨k, Finset.mem_Iic.mpr (hka.trans (A.le_max' a.val a.property))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
  rw [hsum_eq]
  have hgeom : (1 - t) * ∑ j ∈ Finset.range (a.val + 1), t ^ j = 1 - t ^ (a.val + 1) := by
    have := geom_sum_mul t (a.val + 1)
    linarith
  have h1t : 1 - t ≠ 0 := by linarith
  have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1t, ha1]
  linarith

private lemma monotoneMoments_isClosed_cone (A : Finset ℕ) (dir : Direction) :
    IsClosed (monotoneMoments A dir) ∧ (0 : A → ℝ) ∈ monotoneMoments A dir ∧
      (∀ v ∈ monotoneMoments A dir, ∀ w ∈ monotoneMoments A dir, v + w ∈ monotoneMoments A dir) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ v ∈ monotoneMoments A dir, c • v ∈ monotoneMoments A dir) := by
  have h0 : (0 : A → ℝ) ∈ monotoneMoments A dir := by
    apply subset_closure
    refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, ?_⟩, funext fun a => by simp [densityMoment]⟩
    cases dir
    · exact monotoneOn_const
    · exact antitoneOn_const
  have hdens_int : ∀ f ∈ monotoneDensities dir, ∀ a : A,
      IntervalIntegrable (fun x : ℝ => x ^ a.val * f x) volume 0 1 := by
    intro f hf a
    have hfi : IntervalIntegrable f volume 0 1 := by
      cases dir
      · exact (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.2).intervalIntegrable
      · exact (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.2).intervalIntegrable
    exact hfi.continuousOn_mul (continuous_id.pow a.val).continuousOn
  have hadd_img : ∀ v ∈ densityMoment A '' monotoneDensities dir,
      ∀ w ∈ densityMoment A '' monotoneDensities dir,
      v + w ∈ densityMoment A '' monotoneDensities dir := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x + g x, ⟨fun x hx => add_nonneg (hf.1 x hx) (hg.1 x hx), ?_⟩, ?_⟩
    · cases dir
      · exact hf.2.add hg.2
      · exact hf.2.add hg.2
    · funext a
      simp only [densityMoment, Pi.add_apply, mul_add]
      exact intervalIntegral.integral_add (hdens_int f hf a) (hdens_int g hg a)
  have hsmul_img : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ densityMoment A '' monotoneDensities dir,
      c • v ∈ densityMoment A '' monotoneDensities dir := by
    rintro c hc _ ⟨f, hf, rfl⟩
    refine ⟨fun x => c * f x, ⟨fun x hx => mul_nonneg hc (hf.1 x hx), ?_⟩, ?_⟩
    · cases dir
      · exact fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hf.2 hx hy hxy) hc
      · exact fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hf.2 hx hy hxy) hc
    · funext a
      simp only [densityMoment, Pi.smul_apply, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
  refine ⟨isClosed_closure, h0, ?_, ?_⟩
  · intro v hv w hw
    have hmem : (v, w) ∈ closure ((densityMoment A '' monotoneDensities dir) ×ˢ
        (densityMoment A '' monotoneDensities dir)) := by
      rw [closure_prod_eq]; exact ⟨hv, hw⟩
    have h1 : v + w ∈ closure ((fun p : (A → ℝ) × (A → ℝ) => p.1 + p.2) ''
        ((densityMoment A '' monotoneDensities dir) ×ˢ
          (densityMoment A '' monotoneDensities dir))) :=
      image_closure_subset_closure_image continuous_add ⟨(v, w), hmem, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hadd_img x hx y hy
  · intro c hc v hv
    have h1 : c • v ∈ closure ((fun x : A → ℝ => c • x) ''
        (densityMoment A '' monotoneDensities dir)) :=
      image_closure_subset_closure_image (continuous_const_smul c) ⟨v, hv, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    exact hsmul_img c hc x hx

/-- Each of the three cones is the indicated linear image of the full consecutive moment
cone, with no outer closure (Corollary 4.2). `none` uses shifted exponents when `0 ∉ A`;
the other choices use Definition 2.1's increasing or decreasing polynomial curve. Together
with the Hankel criterion this gives linear-matrix feasibility for membership. Minimizing
`t` with the additional constraint `distancePencil (v - p) t` positive semidefinite finds
a nearest point to `p` by `distancePencil_posSemidef_iff`. -/
public theorem image_consecutiveMomentCone (A : Finset ℕ) (hA : A.Nonempty)
    (dir : Option Direction) :
    momentProjection A hA dir '' momentCone (Finset.Iic (A.max' hA)) =
      dir.elim (momentCone A) (monotoneMoments A) := by
  let d := A.max' hA
  have hdne : (Finset.Iic d).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩
  have hmin0 : (Finset.Iic d).min' hdne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le d))) (Nat.zero_le _)
  let K_d : Set (↥(Finset.Iic d) → ℝ) := shiftedCurve (Finset.Iic d) hdne '' Icc (0 : ℝ) 1
  let L := momentProjection A hA dir
  have hL_img : L '' momentCone (Finset.Iic d) = (PointedCone.hull ℝ (L '' K_d) : Set (A → ℝ)) := by
    rw [← coe_momentPointedCone, momentPointedCone_eq_hull (Finset.Iic d) hdne]
    change (L.restrictScalars (Nonneg ℝ)) '' (Submodule.span (Nonneg ℝ) K_d : Set _) =
      (Submodule.span (Nonneg ℝ) (L '' K_d) : Set _)
    exact congrArg SetLike.coe (Submodule.map_span (L.restrictScalars (Nonneg ℝ)) K_d)
  -- `L '' K_d` is compact, nonempty, and strictly positive on coordinate `a₀ = min' A`:
  have hLK_comp : IsCompact (L '' K_d) :=
    (isCompact_shiftedCurve (Finset.Iic d) hdne).image L.continuous_of_finiteDimensional
  have hLK_ne : (L '' K_d).Nonempty :=
    ⟨L (shiftedCurve (Finset.Iic d) hdne 0), shiftedCurve (Finset.Iic d) hdne 0,
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩
  let a₀ : A := ⟨A.min' hA, A.min'_mem hA⟩
  have hφ_pos : ∀ x ∈ L '' K_d, 0 < (ContinuousLinearMap.proj a₀ : (A → ℝ) →L[ℝ] ℝ) x := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    simp only [ContinuousLinearMap.proj_apply, L, momentProjection, LinearMap.pi_apply]
    cases dir with
    | none =>
      simp [shiftedCurve, hmin0, a₀]
    | some dir' =>
      cases dir' with
      | decreasing =>
        simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0,
          a₀, Nat.sub_self, pow_zero, mul_one]
        positivity
      | increasing =>
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, a₀]
        refine mul_pos (by positivity) ?_
        have h0le : (1 : ℝ) ≤ ∑ j : Finset.Iic d,
            (if j.val ≤ A.min' hA then LinearMap.proj (R := ℝ) j else 0)
              (shiftedCurve (Finset.Iic d) hdne t) := by
          have h0mem : (⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩ : Finset.Iic d) ∈ Finset.univ :=
            Finset.mem_univ _
          calc (1 : ℝ) = (if (0 : ℕ) ≤ A.min' hA then
                LinearMap.proj (R := ℝ) (⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩ : Finset.Iic d)
              else 0) (shiftedCurve (Finset.Iic d) hdne t) := by
                simp [shiftedCurve, hmin0]
            _ ≤ ∑ j : Finset.Iic d,
                (if j.val ≤ A.min' hA then LinearMap.proj (R := ℝ) j else 0)
                  (shiftedCurve (Finset.Iic d) hdne t) :=
                Finset.single_le_sum (f := fun j : Finset.Iic d =>
                  (if j.val ≤ A.min' hA then LinearMap.proj (R := ℝ) j else 0)
                    (shiftedCurve (Finset.Iic d) hdne t))
                  (fun j _ => by
                    by_cases hj : j.val ≤ A.min' hA
                    · simp [hj, shiftedCurve, hmin0, pow_nonneg ht.1]
                    · simp [hj]) h0mem
        linarith
  have hclosed : IsClosed (PointedCone.hull ℝ (L '' K_d) : Set (A → ℝ)) :=
    (isClosed_pointedCone_hull_of_compact hLK_comp hLK_ne (ContinuousLinearMap.proj a₀) hφ_pos).1
  rw [hL_img]
  cases dir with
  | none =>
    simp only [Option.elim_none]
    have hK_eq : L '' K_d = shiftedCurve A hA '' Icc (0 : ℝ) 1 := by
      ext v
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        funext a
        simp [L, momentProjection, shiftedCurve, hmin0]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨shiftedCurve (Finset.Iic d) hdne t, ⟨t, ht, rfl⟩, ?_⟩
        funext a
        simp [L, momentProjection, shiftedCurve, hmin0]
    rw [hK_eq, ← momentPointedCone_eq_hull A hA, coe_momentPointedCone]
  | some dir' =>
    simp only [Option.elim_some]
    have ⟨hM_closed, hM_zero, hM_add, hM_smul⟩ := monotoneMoments_isClosed_cone A dir'
    let P_M : PointedCone ℝ (A → ℝ) := {
      carrier := monotoneMoments A dir'
      zero_mem' := hM_zero
      add_mem' := fun hx hy => hM_add _ hx _ hy
      smul_mem' := fun c _ hx => hM_smul c.val c.property _ hx }
    apply Set.Subset.antisymm
    · -- `PointedCone.hull ℝ (L '' K_d) ⊆ monotoneMoments A dir'`:
      change (PointedCone.hull ℝ (L '' K_d) : Set (A → ℝ)) ⊆ (P_M : Set (A → ℝ))
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      cases dir' with
      | decreasing =>
        by_cases ht0 : t = 0
        · subst ht0
          have hlim : Tendsto (fun s => L (shiftedCurve (Finset.Iic d) hdne s)) (𝓝[>] 0)
              (𝓝 (L (shiftedCurve (Finset.Iic d) hdne 0))) :=
            (L.continuous_of_finiteDimensional.comp (continuous_pi fun j : Finset.Iic d =>
              continuous_id.pow (j.val - (Finset.Iic d).min' hdne))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
              L (shiftedCurve (Finset.Iic d) hdne s) ∈ monotoneMoments A .decreasing := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s (hs0 : 0 < s)
                (hs1 : s < 1)
            rw [← densityMoment_decreasing_step A hA hs0 hs1.le]
            apply subset_closure
            refine ⟨fun x => if x ≤ s then (s ^ (A.min' hA + 1))⁻¹ else 0, ?_, rfl⟩
            dsimp only [monotoneDensities]
            refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_⟩
            · dsimp only; by_cases hxs : x ≤ s
              · simp only [hxs, ↓reduceIte]; positivity
              · simp [hxs]
            · dsimp only
              by_cases hys : y ≤ s
              · simp [hys, hxy.trans hys]
              · by_cases hxs : x ≤ s
                · simp only [hys, hxs, ↓reduceIte]; positivity
                · simp [hys, hxs]
          exact hM_closed.mem_of_tendsto hlim hev
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          rw [← densityMoment_decreasing_step A hA htpos ht.2]
          apply subset_closure
          refine ⟨fun x => if x ≤ t then (t ^ (A.min' hA + 1))⁻¹ else 0, ?_, rfl⟩
          dsimp only [monotoneDensities]
          refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_⟩
          · dsimp only; by_cases hxt : x ≤ t
            · simp only [hxt, ↓reduceIte]; positivity
            · simp [hxt]
          · dsimp only
            by_cases hyt : y ≤ t
            · simp [hyt, hxy.trans hyt]
            · by_cases hxt : x ≤ t
              · simp only [hyt, hxt, ↓reduceIte]; positivity
              · simp [hyt, hxt]
      | increasing =>
        by_cases ht1 : t = 1
        · subst ht1
          have hlim : Tendsto (fun s => L (shiftedCurve (Finset.Iic d) hdne s)) (𝓝[<] 1)
              (𝓝 (L (shiftedCurve (Finset.Iic d) hdne 1))) :=
            (L.continuous_of_finiteDimensional.comp (continuous_pi fun j : Finset.Iic d =>
              continuous_id.pow (j.val - (Finset.Iic d).min' hdne))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ),
              L (shiftedCurve (Finset.Iic d) hdne s) ∈ monotoneMoments A .increasing := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with s (hs1 : s < 1)
                (hs0 : 0 < s)
            rw [← densityMoment_increasing_step A hA hs0.le hs1]
            apply subset_closure
            refine ⟨fun x => if s < x then (1 - s)⁻¹ else 0, ?_, rfl⟩
            dsimp only [monotoneDensities]
            refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_⟩
            · dsimp only; by_cases hsx : s < x <;> simp [hsx]; linarith
            · dsimp only
              by_cases hsx : s < x
              · simp [hsx, hsx.trans_le hxy]
              · by_cases hsy : s < y <;> simp [hsx, hsy]; linarith
          exact hM_closed.mem_of_tendsto hlim hev
        · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
          rw [← densityMoment_increasing_step A hA ht.1 htlt]
          apply subset_closure
          refine ⟨fun x => if t < x then (1 - t)⁻¹ else 0, ?_, rfl⟩
          dsimp only [monotoneDensities]
          refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_⟩
          · dsimp only; by_cases htx : t < x <;> simp [htx]; linarith
          · dsimp only
            by_cases htx : t < x
            · simp [htx, htx.trans_le hxy]
            · by_cases hty : t < y <;> simp [htx, hty]; linarith
    · -- `monotoneMoments A dir' ⊆ PointedCone.hull ℝ (L '' K_d)` via Riemann step approx:
      apply closure_minimal _ hclosed
      rintro _ ⟨f, hf, rfl⟩
      cases dir' with
      | decreasing =>
        -- For `N ≥ 1`, approximate `f` from above by the decreasing step function `f_N`:
        let fN (N : ℕ) (x : ℝ) : ℝ :=
          f 1 + ∑ k ∈ Finset.range N, (f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N)) *
            (if x ≤ ((k : ℝ) + 1) / N then (1 : ℝ) else 0)
        have hfN_mem : ∀ N : ℕ, 0 < N →
            densityMoment A (fN N) ∈ (PointedCone.hull ℝ (L '' K_d) : Set (A → ℝ)) := by
          intro N hN
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hdecomp : densityMoment A (fN N) =
              f 1 • L (shiftedCurve (Finset.Iic d) hdne 1) +
              ∑ k ∈ Finset.range N,
                ((f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N)) *
                  (((k : ℝ) + 1) / N) ^ (A.min' hA + 1)) •
                L (shiftedCurve (Finset.Iic d) hdne (((k : ℝ) + 1) / N)) := by
            funext a
            have hterm_int : ∀ k ∈ Finset.range N,
                IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  ((f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N)) *
                    (if x ≤ ((k : ℝ) + 1) / N then (1 : ℝ) else 0))) volume 0 1 := by
              intro k hk
              have hk1 : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by
                have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ N))
              have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  (if x ≤ ((k : ℝ) + 1) / N then (1 : ℝ) else 0)) volume 0 1 := by
                refine IntervalIntegrable.trans
                  (b := ((k : ℝ) + 1) / N) ?_ ?_
                · exact ((continuous_id.pow a.val).intervalIntegrable 0 _).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / N)] at hx
                      simp [hx.2])
                · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le hk1] at hx
                      simp [not_le.mpr hx.1])
              have h2 := h1.const_mul (f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N))
              convert h2 using 1; ext x; ring
            unfold densityMoment
            simp only [fN, mul_add, Finset.mul_sum]
            have hconst_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * f 1) volume 0 1 :=
              Continuous.intervalIntegrable (by fun_prop) 0 1
            have hsum_int : IntervalIntegrable (fun x : ℝ => ∑ i ∈ Finset.range N,
                x ^ a.val * ((f ((i : ℝ) / N) - f (((i : ℝ) + 1) / N)) *
                  (if x ≤ ((i : ℝ) + 1) / N then (1 : ℝ) else 0))) volume 0 1 := by
              convert IntervalIntegrable.sum _ hterm_int using 1; ext x; simp [Finset.sum_apply]
            rw [intervalIntegral.integral_add hconst_int hsum_int,
              intervalIntegral.integral_finsetSum hterm_int]
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
                sub_zero, one_pow]
              simp only [L, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
                LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero, one_pow,
                mul_one]
              ring
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hkpos : (0 : ℝ) < ((k : ℝ) + 1) / N := by positivity
              have hk1 : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by
                have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k + 1 ≤ N))
              have hpull : (∫ x in (0 : ℝ)..1, x ^ a.val *
                  ((f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N)) *
                    (if x ≤ ((k : ℝ) + 1) / N then (1 : ℝ) else 0))) =
                  (f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N)) *
                  (∫ x in (0 : ℝ)..1, x ^ a.val *
                    (if x ≤ ((k : ℝ) + 1) / N then (1 : ℝ) else 0)) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun x _ => by ring
              rw [hpull, integral_indicator_Iic a.val hkpos.le hk1]
              simp only [L, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
                LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero]
              have hle : A.min' hA ≤ a.val := A.min'_le a.val a.property
              have hexp : a.val + 1 = (a.val - A.min' hA) + (A.min' hA + 1) := by omega
              rw [hexp, pow_add]; ring
          rw [hdecomp]
          refine (PointedCone.hull ℝ (L '' K_d)).add_mem ?_ ?_
          · exact (PointedCone.hull ℝ (L '' K_d)).smul_mem (hf.1 1 ⟨zero_le_one, le_rfl⟩)
              (PointedCone.subset_hull ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩)
          · refine (PointedCone.hull ℝ (L '' K_d)).sum_mem fun k hk => ?_
            have hklt : k < N := Finset.mem_range.mp hk
            have hk0 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
              (div_le_one hNpos).mpr (by exact_mod_cast hklt.le)⟩
            have hk1 : ((k : ℝ) + 1) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
              (div_le_one hNpos).mpr (by exact_mod_cast (by omega : k + 1 ≤ N))⟩
            have hdiff : 0 ≤ f ((k : ℝ) / N) - f (((k : ℝ) + 1) / N) :=
              sub_nonneg.mpr (hf.2 hk0 hk1 (div_le_div_of_nonneg_right (by linarith) hNpos.le))
            exact (PointedCone.hull ℝ (L '' K_d)).smul_mem
              (mul_nonneg hdiff (pow_nonneg hk1.1 _))
              (PointedCone.subset_hull ⟨_, ⟨_, hk1, rfl⟩, rfl⟩)
        -- Show `densityMoment A (fN (N + 1)) → densityMoment A f` as `N → ∞`!
        have hlim : Tendsto (fun N : ℕ => densityMoment A (fN (N + 1))) atTop
            (𝓝 (densityMoment A f)) := by
          rw [tendsto_pi_nhds]
          intro a
          have hbound : ∀ N : ℕ, |densityMoment A (fN (N + 1)) a - densityMoment A f a| ≤
              (f 0 - f 1) / ((N : ℝ) + 1) := by
            intro N
            have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            -- Split `[0, 1]` into `N + 1` subintervals `[m/(N+1), (m+1)/(N+1)]`:
            let M := N + 1
            have hMpos : (0 : ℝ) < M := by positivity
            have hf_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * f x) volume 0 1 := by
              have hfu : AntitoneOn f (Set.uIcc 0 1) :=
                Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.2
              exact hfu.intervalIntegrable.continuousOn_mul (continuous_pow a.val).continuousOn
            have hfN_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * fN M x) volume 0 1 := by
              have hmon : AntitoneOn (fN M) (Icc 0 1) := by
                intro x _ y _ hxy
                dsimp only [fN]
                refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
                have hklt : k < M := Finset.mem_range.mp hk
                have hk0 : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast hklt.le)⟩
                have hk1 : ((k : ℝ) + 1) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast (by omega : k + 1 ≤ M))⟩
                have hdiff : 0 ≤ f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M) :=
                  sub_nonneg.mpr (hf.2 hk0 hk1 (div_le_div_of_nonneg_right (by linarith) hMpos.le))
                refine mul_le_mul_of_nonneg_left ?_ hdiff
                by_cases hy : y ≤ ((k : ℝ) + 1) / M
                · simp [hy, hxy.trans hy]
                · by_cases hx : x ≤ ((k : ℝ) + 1) / M <;> simp [hy, hx]
              have hmonu : AntitoneOn (fN M) (Set.uIcc 0 1) :=
                Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmon
              exact hmonu.intervalIntegrable.continuousOn_mul (continuous_pow a.val).continuousOn
            have hdiff_eq : densityMoment A (fN M) a - densityMoment A f a =
                ∫ x in (0 : ℝ)..1, x ^ a.val * (fN M x - f x) := by
              unfold densityMoment
              rw [← intervalIntegral.integral_sub hfN_int hf_int]
              refine intervalIntegral.integral_congr fun x _ => by ring
            rw [hdiff_eq]
            -- On `(m/M, (m+1)/M]`, `fN M x = f (m/M)`.
            have hfN_val : ∀ m : ℕ, m < M → ∀ x : ℝ, (m : ℝ) / M < x → x ≤ ((m : ℝ) + 1) / M →
                fN M x = f ((m : ℝ) / M) := by
              intro m hm x hxm hxm1
              dsimp only [fN]
              have hsplit : ∑ k ∈ Finset.range M, (f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M)) *
                  (if x ≤ ((k : ℝ) + 1) / M then (1 : ℝ) else 0) =
                  ∑ k ∈ Finset.Ico m M, (f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M)) := by
                have hite : ∀ k : ℕ, (f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M)) *
                    (if x ≤ ((k : ℝ) + 1) / M then (1 : ℝ) else 0) =
                    if x ≤ ((k : ℝ) + 1) / M then f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M) else 0 :=
                  fun k => by split_ifs <;> ring
                simp_rw [hite]
                rw [← Finset.sum_filter]
                have hfilt : (Finset.range M).filter (fun k : ℕ => x ≤ ((k : ℝ) + 1) / M) =
                    Finset.Ico m M := by
                  ext k
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                  constructor
                  · rintro ⟨hkM, hxk⟩
                    refine ⟨?_, hkM⟩
                    by_contra hlt; push Not at hlt
                    have : ((k : ℝ) + 1) / M ≤ (m : ℝ) / M :=
                      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ m)) hMpos.le
                    linarith
                  · rintro ⟨hmk, hkM⟩
                    refine ⟨hkM, hxm1.trans ?_⟩
                    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ k + 1))
                      hMpos.le
                rw [hfilt]
              rw [hsplit]
              -- Telescoping sum `∑ k ∈ Ico m M, (f (k/M) - f ((k+1)/M)) = f (m/M) - f (M/M)`:
              have htele : ∑ k ∈ Finset.Ico m M, (f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M)) =
                  f ((m : ℝ) / M) - f 1 := by
                have h1 := Finset.sum_Ico_sub (fun k : ℕ => f ((k : ℝ) / M)) hm.le
                have heq1 : ∑ k ∈ Finset.Ico m M, (f (((k + 1 : ℕ) : ℝ) / M) - f ((k : ℝ) / M)) =
                    f ((M : ℝ) / M) - f ((m : ℝ) / M) := h1
                have heq2 : ∑ k ∈ Finset.Ico m M, (f ((k : ℝ) / M) - f (((k : ℝ) + 1) / M)) =
                    -(∑ k ∈ Finset.Ico m M, (f (((k + 1 : ℕ) : ℝ) / M) - f ((k : ℝ) / M))) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun k _ => by push_cast; ring
                rw [heq2, heq1, div_self hMpos.ne']; ring
              rw [htele]; ring
            -- Split integral `∫_0^1` into `∑ m ∈ range M, ∫_{m/M}^{(m+1)/M}`:
            have hint_split : (∫ x in (0 : ℝ)..1, x ^ a.val * (fN M x - f x)) =
                ∑ m ∈ Finset.range M,
                  ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x) := by
              have h1 := intervalIntegral.sum_integral_adjacent_intervals
                (a := fun m : ℕ => (m : ℝ) / M) (n := M)
                (f := fun x : ℝ => x ^ a.val * (fN M x - f x)) fun m hm => by
                  have hsub : Set.uIcc ((m : ℝ) / M) (((m + 1 : ℕ) : ℝ) / M) ⊆
                      Set.uIcc (0 : ℝ) 1 := by
                    rw [Set.uIcc_of_le
                        (div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le),
                      Set.uIcc_of_le zero_le_one]
                    exact Set.Icc_subset_Icc (by positivity) ((div_le_one hMpos).mpr (by
                      exact_mod_cast (by omega : m + 1 ≤ M)))
                  have htot : IntervalIntegrable (fun x : ℝ => x ^ a.val * (fN M x - f x))
                      volume 0 1 := by
                    simpa [mul_sub] using hfN_int.sub hf_int
                  exact htot.mono_set hsub
              simp only [Nat.cast_zero, zero_div, div_self hMpos.ne'] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
            rw [hint_split]
            -- On each subinterval, `0 ≤ ∫ ≤ (f(m/M) - f((m+1)/M)) / M`:
            have hsub_nn : ∀ m ∈ Finset.range M,
                0 ≤ ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x) := by
              intro m hm
              have hmlt : m < M := Finset.mem_range.mp hm
              refine intervalIntegral.integral_nonneg_of_ae_restrict
                (div_le_div_of_nonneg_right (by linarith) hMpos.le) ?_
              rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
              refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
              dsimp only
              rw [hfN_val m hmlt x hx.1 hx.2]
              have hm0 : (m : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                (div_le_one hMpos).mpr (by exact_mod_cast hmlt.le)⟩
              have hxmem : x ∈ Icc (0 : ℝ) 1 :=
                ⟨(by positivity : (0 : ℝ) ≤ (m : ℝ) / M).trans hx.1.le,
                hx.2.trans ((div_le_one hMpos).mpr (by exact_mod_cast (by omega : m + 1 ≤ M)))⟩
              exact mul_nonneg (pow_nonneg hxmem.1 _) (sub_nonneg.mpr (hf.2 hm0 hxmem hx.1.le))
            have hsub_le : ∀ m ∈ Finset.range M,
                (∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x)) ≤
                (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) / M := by
              intro m hm
              have hmlt : m < M := Finset.mem_range.mp hm
              have hle_end : (m : ℝ) / M ≤ ((m : ℝ) + 1) / M :=
                div_le_div_of_nonneg_right (by linarith) hMpos.le
              have hconst : (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) / M =
                  ∫ _x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M),
                    (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                field_simp [hMpos.ne']; ring
              rw [hconst]
              refine intervalIntegral.integral_mono_ae_restrict hle_end ?_
                intervalIntegrable_const ?_
              · have hsub : Set.uIcc ((m : ℝ) / M) (((m : ℝ) + 1) / M) ⊆ Set.uIcc (0 : ℝ) 1 := by
                  rw [Set.uIcc_of_le hle_end, Set.uIcc_of_le zero_le_one]
                  exact Set.Icc_subset_Icc (by positivity) ((div_le_one hMpos).mpr (by
                    exact_mod_cast (by omega : m + 1 ≤ M)))
                have htot : IntervalIntegrable (fun x : ℝ => x ^ a.val * (fN M x - f x))
                    volume 0 1 := by
                  simpa [mul_sub] using hfN_int.sub hf_int
                exact htot.mono_set hsub
              · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
                dsimp only
                rw [hfN_val m hmlt x hx.1 hx.2]
                have hxmem : x ∈ Icc (0 : ℝ) 1 :=
                  ⟨(by positivity : (0 : ℝ) ≤ (m : ℝ) / M).trans hx.1.le,
                    hx.2.trans ((div_le_one hMpos).mpr (by exact_mod_cast (by omega : m + 1 ≤ M)))⟩
                have hm1 : ((m : ℝ) + 1) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast (by omega : m + 1 ≤ M))⟩
                have hxpow : x ^ a.val ≤ 1 := pow_le_one₀ hxmem.1 hxmem.2
                have hfdiff : f ((m : ℝ) / M) - f x ≤ f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M) :=
                  sub_le_sub_left (hf.2 hxmem hm1 hx.2) _
                have hfnn : 0 ≤ f ((m : ℝ) / M) - f x :=
                  sub_nonneg.mpr (hf.2 ⟨by positivity, (div_le_one hMpos).mpr
                    (by exact_mod_cast hmlt.le)⟩ hxmem hx.1.le)
                calc x ^ a.val * (f ((m : ℝ) / M) - f x)
                    ≤ 1 * (f ((m : ℝ) / M) - f x) := mul_le_mul_of_nonneg_right hxpow hfnn
                  _ = f ((m : ℝ) / M) - f x := one_mul _
                  _ ≤ f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M) := hfdiff
            rw [abs_of_nonneg (Finset.sum_nonneg hsub_nn)]
            calc ∑ m ∈ Finset.range M,
                    ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x)
                ≤ ∑ m ∈ Finset.range M, (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) / M :=
                  Finset.sum_le_sum hsub_le
              _ = (∑ m ∈ Finset.range M, (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M))) / M := by
                  rw [Finset.sum_div]
              _ = (f 0 - f 1) / ((N : ℝ) + 1) := by
                  have htele : ∑ m ∈ Finset.range M, (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) =
                      f 0 - f 1 := by
                    have h1 := Finset.sum_range_sub (fun m : ℕ => f ((m : ℝ) / M)) M
                    have heq : ∑ m ∈ Finset.range M, (f ((m : ℝ) / M) - f (((m : ℝ) + 1) / M)) =
                        -(∑ m ∈ Finset.range M, (f (((m + 1 : ℕ) : ℝ) / M) - f ((m : ℝ) / M))) := by
                      rw [← Finset.sum_neg_distrib]
                      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
                    rw [heq, h1, Nat.cast_zero, zero_div, div_self hMpos.ne']; ring
                  rw [htele]; push_cast [M]; rfl
          -- Conclude `Tendsto` from `hbound` and `(f 0 - f 1) / (N + 1) → 0`:
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((f 0 - f 1) / ε)
          refine ⟨N₀, fun N hN => ?_⟩
          rw [Real.dist_eq]
          calc |densityMoment A (fN (N + 1)) a - densityMoment A f a|
              ≤ (f 0 - f 1) / ((N : ℝ) + 1) := hbound N
            _ < ε := by
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
                have h1 : (f 0 - f 1) / ε < (N : ℝ) + 1 :=
                  hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ N + 1))
                rwa [div_lt_iff₀ hε, mul_comm] at h1
        exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N =>
          hfN_mem (N + 1) (Nat.succ_pos N))
      | increasing =>
        -- Symmetric telescoping Riemann step approximation from above for increasing `f`:
        let fN (N : ℕ) (x : ℝ) : ℝ :=
          f 0 + ∑ k ∈ Finset.range N, (f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) *
            (if (k : ℝ) / N < x then (1 : ℝ) else 0)
        have hfN_mem : ∀ N : ℕ, 0 < N →
            densityMoment A (fN N) ∈ (PointedCone.hull ℝ (L '' K_d) : Set (A → ℝ)) := by
          intro N hN
          have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hdecomp : densityMoment A (fN N) =
              f 0 • L (shiftedCurve (Finset.Iic d) hdne 0) +
              ∑ k ∈ Finset.range N,
                ((f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) * (1 - (k : ℝ) / N)) •
                L (shiftedCurve (Finset.Iic d) hdne ((k : ℝ) / N)) := by
            funext a
            have hterm_int : ∀ k ∈ Finset.range N,
                IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  ((f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) *
                    (if (k : ℝ) / N < x then (1 : ℝ) else 0))) volume 0 1 := by
              intro k hk
              have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (by
                have := Finset.mem_range.mp hk; exact_mod_cast (by omega : k ≤ N))
              have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  (if (k : ℝ) / N < x then (1 : ℝ) else 0)) volume 0 1 := by
                refine IntervalIntegrable.trans (b := (k : ℝ) / N) ?_ ?_
                · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / N)] at hx
                      simp [not_lt.mpr hx.2])
                · exact ((continuous_id.pow a.val).intervalIntegrable _ 1).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le hk1] at hx; simp [hx.1])
              have h2 := h1.const_mul (f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N))
              convert h2 using 1; ext x; ring
            unfold densityMoment
            simp only [fN, mul_add, Finset.mul_sum]
            have hconst_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * f 0) volume 0 1 :=
              Continuous.intervalIntegrable (by fun_prop) 0 1
            have hsum_int : IntervalIntegrable (fun x : ℝ => ∑ i ∈ Finset.range N,
                x ^ a.val * ((f (((i : ℝ) + 1) / N) - f ((i : ℝ) / N)) *
                  (if (i : ℝ) / N < x then (1 : ℝ) else 0))) volume 0 1 := by
              convert IntervalIntegrable.sum _ hterm_int using 1; ext x; simp [Finset.sum_apply]
            rw [intervalIntegral.integral_add hconst_int hsum_int,
              intervalIntegral.integral_finsetSum hterm_int]
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
                sub_zero, one_pow]
              have h0eq : L (shiftedCurve (Finset.Iic d) hdne 0) a = ((a.val : ℝ) + 1)⁻¹ := by
                have := congrFun (densityMoment_increasing_step A hA le_rfl zero_lt_one) a
                rw [← this]
                unfold densityMoment
                have hcongr : (∫ x in (0 : ℝ)..1, x ^ a.val *
                    (if (0 : ℝ) < x then (1 - 0)⁻¹ else 0)) =
                    ∫ x in (0 : ℝ)..1, x ^ a.val := by
                  refine intervalIntegral.integral_congr_ae
                    (Filter.Eventually.of_forall fun x hx => ?_)
                  rw [Set.uIoc_of_le zero_le_one] at hx
                  simp [hx.1, sub_zero, inv_one]
                rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow,
                  one_div]
              rw [h0eq]; ring
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hklt : k < N := Finset.mem_range.mp hk
              have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
              have hk1 : (k : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hklt)
              have hpull : (∫ x in (0 : ℝ)..1, x ^ a.val *
                  ((f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) *
                    (if (k : ℝ) / N < x then (1 : ℝ) else 0))) =
                  (f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N)) *
                  (∫ x in (0 : ℝ)..1, x ^ a.val *
                    (if (k : ℝ) / N < x then (1 : ℝ) else 0)) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun x _ => by ring
              rw [hpull]
              have hstep := congrFun (densityMoment_increasing_step A hA hk0 hk1) a
              rw [← hstep]
              unfold densityMoment
              have hpull2 : (∫ x in (0 : ℝ)..1, x ^ a.val *
                  (if (k : ℝ) / N < x then (1 - (k : ℝ) / N)⁻¹ else 0)) =
                  (1 - (k : ℝ) / N)⁻¹ * (∫ x in (0 : ℝ)..1, x ^ a.val *
                    (if (k : ℝ) / N < x then (1 : ℝ) else 0)) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun x _ => by split_ifs <;> ring
              rw [hpull2]
              have hne : 1 - (k : ℝ) / N ≠ 0 := by linarith
              have hne2 : (N : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hklt.ne')
              field_simp [hne, hne2]
          rw [hdecomp]
          refine (PointedCone.hull ℝ (L '' K_d)).add_mem ?_ ?_
          · exact (PointedCone.hull ℝ (L '' K_d)).smul_mem (hf.1 0 ⟨le_rfl, zero_le_one⟩)
              (PointedCone.subset_hull ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩)
          · refine (PointedCone.hull ℝ (L '' K_d)).sum_mem fun k hk => ?_
            have hklt : k < N := Finset.mem_range.mp hk
            have hk0 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
              (div_le_one hNpos).mpr (by exact_mod_cast hklt.le)⟩
            have hk1 : ((k : ℝ) + 1) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
              (div_le_one hNpos).mpr (by exact_mod_cast (by omega : k + 1 ≤ N))⟩
            have hdiff : 0 ≤ f (((k : ℝ) + 1) / N) - f ((k : ℝ) / N) :=
              sub_nonneg.mpr (hf.2 hk0 hk1 (div_le_div_of_nonneg_right (by linarith) hNpos.le))
            exact (PointedCone.hull ℝ (L '' K_d)).smul_mem
              (mul_nonneg hdiff (sub_nonneg.mpr hk0.2))
              (PointedCone.subset_hull ⟨_, ⟨_, hk0, rfl⟩, rfl⟩)
        have hlim : Tendsto (fun N : ℕ => densityMoment A (fN (N + 1))) atTop
            (𝓝 (densityMoment A f)) := by
          rw [tendsto_pi_nhds]
          intro a
          have hbound : ∀ N : ℕ, |densityMoment A (fN (N + 1)) a - densityMoment A f a| ≤
              (f 1 - f 0) / ((N : ℝ) + 1) := by
            intro N
            let M := N + 1
            have hMpos : (0 : ℝ) < M := by positivity
            have hf_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * f x) volume 0 1 := by
              have hfu : MonotoneOn f (Set.uIcc 0 1) :=
                Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hf.2
              exact hfu.intervalIntegrable.continuousOn_mul (continuous_pow a.val).continuousOn
            have hfN_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * fN M x) volume 0 1 := by
              have hmon : MonotoneOn (fN M) (Icc 0 1) := by
                intro x _ y _ hxy
                dsimp only [fN]
                refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
                have hklt : k < M := Finset.mem_range.mp hk
                have hk0 : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast hklt.le)⟩
                have hk1 : ((k : ℝ) + 1) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast (by omega : k + 1 ≤ M))⟩
                have hdiff : 0 ≤ f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M) :=
                  sub_nonneg.mpr (hf.2 hk0 hk1 (div_le_div_of_nonneg_right (by linarith) hMpos.le))
                refine mul_le_mul_of_nonneg_left ?_ hdiff
                by_cases hx : (k : ℝ) / M < x
                · simp [hx, hx.trans_le hxy]
                · by_cases hy : (k : ℝ) / M < y <;> simp [hx, hy]
              have hmonu : MonotoneOn (fN M) (Set.uIcc 0 1) :=
                Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmon
              exact hmonu.intervalIntegrable.continuousOn_mul (continuous_pow a.val).continuousOn
            have hdiff_eq : densityMoment A (fN M) a - densityMoment A f a =
                ∫ x in (0 : ℝ)..1, x ^ a.val * (fN M x - f x) := by
              unfold densityMoment
              rw [← intervalIntegral.integral_sub hfN_int hf_int]
              refine intervalIntegral.integral_congr fun x _ => by ring
            rw [hdiff_eq]
            have hfN_val : ∀ m : ℕ, m < M → ∀ x : ℝ, (m : ℝ) / M < x → x ≤ ((m : ℝ) + 1) / M →
                fN M x = f (((m : ℝ) + 1) / M) := by
              intro m hm x hxm hxm1
              dsimp only [fN]
              have hsplit : ∑ k ∈ Finset.range M, (f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M)) *
                  (if (k : ℝ) / M < x then (1 : ℝ) else 0) =
                  ∑ k ∈ Finset.range (m + 1), (f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M)) := by
                have hite : ∀ k : ℕ, (f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M)) *
                    (if (k : ℝ) / M < x then (1 : ℝ) else 0) =
                    if (k : ℝ) / M < x then f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M) else 0 :=
                  fun k => by split_ifs <;> ring
                simp_rw [hite]
                rw [← Finset.sum_filter]
                have hfilt : (Finset.range M).filter (fun k : ℕ => (k : ℝ) / M < x) =
                    Finset.range (m + 1) := by
                  ext k
                  simp only [Finset.mem_filter, Finset.mem_range]
                  constructor
                  · rintro ⟨_, hkx⟩
                    by_contra hge; push Not at hge
                    have : ((m : ℝ) + 1) / M ≤ (k : ℝ) / M :=
                      div_le_div_of_nonneg_right (by exact_mod_cast hge) hMpos.le
                    linarith
                  · intro hk
                    refine ⟨by omega, lt_of_le_of_lt ?_ hxm⟩
                    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ m)) hMpos.le
                rw [hfilt]
              rw [hsplit]
              have htele : ∑ k ∈ Finset.range (m + 1), (f (((k : ℝ) + 1) / M) - f ((k : ℝ) / M)) =
                  f (((m : ℝ) + 1) / M) - f 0 := by
                have h1 := Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) / M)) (m + 1)
                simpa [Nat.cast_zero, zero_div] using h1
              rw [htele]; ring
            have hint_split : (∫ x in (0 : ℝ)..1, x ^ a.val * (fN M x - f x)) =
                ∑ m ∈ Finset.range M,
                  ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x) := by
              have h1 := intervalIntegral.sum_integral_adjacent_intervals
                (a := fun m : ℕ => (m : ℝ) / M) (n := M)
                (f := fun x : ℝ => x ^ a.val * (fN M x - f x)) fun m hm => by
                  have hsub : Set.uIcc ((m : ℝ) / M) (((m + 1 : ℕ) : ℝ) / M) ⊆
                      Set.uIcc (0 : ℝ) 1 := by
                    rw [Set.uIcc_of_le
                        (div_le_div_of_nonneg_right (by push_cast; linarith) hMpos.le),
                      Set.uIcc_of_le zero_le_one]
                    exact Set.Icc_subset_Icc (by positivity) ((div_le_one hMpos).mpr (by
                      exact_mod_cast (by omega : m + 1 ≤ M)))
                  have htot : IntervalIntegrable (fun x : ℝ => x ^ a.val * (fN M x - f x))
                      volume 0 1 := by
                    simpa [mul_sub] using hfN_int.sub hf_int
                  exact htot.mono_set hsub
              simp only [Nat.cast_zero, zero_div, div_self hMpos.ne'] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
            rw [hint_split]
            have hsub_nn : ∀ m ∈ Finset.range M,
                0 ≤ ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x) := by
              intro m hm
              have hmlt : m < M := Finset.mem_range.mp hm
              refine intervalIntegral.integral_nonneg_of_ae_restrict
                (div_le_div_of_nonneg_right (by linarith) hMpos.le) ?_
              rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
              refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
              dsimp only
              rw [hfN_val m hmlt x hx.1 hx.2]
              have hm1 : ((m : ℝ) + 1) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                (div_le_one hMpos).mpr (by exact_mod_cast (by omega : m + 1 ≤ M))⟩
              have hxmem : x ∈ Icc (0 : ℝ) 1 :=
                ⟨(by positivity : (0 : ℝ) ≤ (m : ℝ) / M).trans hx.1.le,
                hx.2.trans hm1.2⟩
              exact mul_nonneg (pow_nonneg hxmem.1 _) (sub_nonneg.mpr (hf.2 hxmem hm1 hx.2))
            have hsub_le : ∀ m ∈ Finset.range M,
                (∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x)) ≤
                (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M)) / M := by
              intro m hm
              have hmlt : m < M := Finset.mem_range.mp hm
              have hle_end : (m : ℝ) / M ≤ ((m : ℝ) + 1) / M :=
                div_le_div_of_nonneg_right (by linarith) hMpos.le
              have hconst : (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M)) / M =
                  ∫ _x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M),
                    (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                field_simp [hMpos.ne']; ring
              rw [hconst]
              refine intervalIntegral.integral_mono_ae_restrict hle_end ?_
                intervalIntegrable_const ?_
              · have hsub : Set.uIcc ((m : ℝ) / M) (((m : ℝ) + 1) / M) ⊆ Set.uIcc (0 : ℝ) 1 := by
                  rw [Set.uIcc_of_le hle_end, Set.uIcc_of_le zero_le_one]
                  exact Set.Icc_subset_Icc (by positivity) ((div_le_one hMpos).mpr (by
                    exact_mod_cast (by omega : m + 1 ≤ M)))
                have htot : IntervalIntegrable (fun x : ℝ => x ^ a.val * (fN M x - f x))
                    volume 0 1 := by
                  simpa [mul_sub] using hfN_int.sub hf_int
                exact htot.mono_set hsub
              · rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
                refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
                dsimp only
                rw [hfN_val m hmlt x hx.1 hx.2]
                have hm0 : (m : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast hmlt.le)⟩
                have hm1 : ((m : ℝ) + 1) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
                  (div_le_one hMpos).mpr (by exact_mod_cast (by omega : m + 1 ≤ M))⟩
                have hxmem : x ∈ Icc (0 : ℝ) 1 := ⟨hm0.1.trans hx.1.le, hx.2.trans hm1.2⟩
                have hxpow : x ^ a.val ≤ 1 := pow_le_one₀ hxmem.1 hxmem.2
                have hfdiff : f (((m : ℝ) + 1) / M) - f x ≤
                    f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M) :=
                  sub_le_sub_left (hf.2 hm0 hxmem hx.1.le) _
                have hfnn : 0 ≤ f (((m : ℝ) + 1) / M) - f x :=
                  sub_nonneg.mpr (hf.2 hxmem hm1 hx.2)
                calc x ^ a.val * (f (((m : ℝ) + 1) / M) - f x)
                    ≤ 1 * (f (((m : ℝ) + 1) / M) - f x) := mul_le_mul_of_nonneg_right hxpow hfnn
                  _ = f (((m : ℝ) + 1) / M) - f x := one_mul _
                  _ ≤ f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M) := hfdiff
            rw [abs_of_nonneg (Finset.sum_nonneg hsub_nn)]
            calc ∑ m ∈ Finset.range M,
                    ∫ x in ((m : ℝ) / M)..(((m : ℝ) + 1) / M), x ^ a.val * (fN M x - f x)
                ≤ ∑ m ∈ Finset.range M, (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M)) / M :=
                  Finset.sum_le_sum hsub_le
              _ = (∑ m ∈ Finset.range M, (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M))) / M := by
                  rw [Finset.sum_div]
              _ = (f 1 - f 0) / ((N : ℝ) + 1) := by
                  have htele : ∑ m ∈ Finset.range M, (f (((m : ℝ) + 1) / M) - f ((m : ℝ) / M)) =
                      f 1 - f 0 := by
                    have h1 := Finset.sum_range_sub (fun m : ℕ => f ((m : ℝ) / M)) M
                    simpa [Nat.cast_zero, zero_div, div_self hMpos.ne'] using h1
                  rw [htele]; push_cast [M]; rfl
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((f 1 - f 0) / ε)
          refine ⟨N₀, fun N hN => ?_⟩
          rw [Real.dist_eq]
          calc |densityMoment A (fN (N + 1)) a - densityMoment A f a|
              ≤ (f 1 - f 0) / ((N : ℝ) + 1) := hbound N
            _ < ε := by
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
                have h1 : (f 1 - f 0) / ε < (N : ℝ) + 1 :=
                  hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ N + 1))
                rwa [div_lt_iff₀ hε, mul_comm] at h1
        exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun N =>
          hfN_mem (N + 1) (Nat.succ_pos N))

/-! ### Section 6: Shared convex-cone boundary, root-index, and step-density lemmas -/

/-- Any boundary point `w` of a closed convex cone `C` along a ray `-u` admits a nonzero
supporting linear functional `c` nonnegative on `C` and vanishing at `w`. -/
private lemma exists_supporting_functional_of_ray_boundary {A : Finset ℕ} {C : Set (A → ℝ)}
    (hC_closed : IsClosed C)
    (hC_add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hC_smul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C)
    {w u : A → ℝ} (hw : w ∈ C) (hray : ∀ r : ℝ, 0 < r → w - r • u ∉ C) :
    ∃ c : A → ℝ, c ≠ 0 ∧ (∀ x ∈ C, 0 ≤ ∑ a : A, c a * x a) ∧ ∑ a : A, c a * w a = 0 := by
  have hC_zero : (0 : A → ℝ) ∈ C := by simpa using hC_smul 0 le_rfl w hw
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    exact hC_add _ (hC_smul a ha x hx) _ (hC_smul b hb y hy)
  -- For each `n : ℕ`, separate `w - (n + 1)⁻¹ • u ∉ C` from `C`:
  have hsep : ∀ n : ℕ, ∃ c : A → ℝ, ‖c‖ = 1 ∧
      (∀ x ∈ C, 0 ≤ ∑ a : A, c a * x a) ∧
      ∑ a : A, c a * (w a - ((n : ℝ) + 1)⁻¹ * u a) < 0 := by
    intro n
    have hnot : w - ((n : ℝ) + 1)⁻¹ • u ∉ C := hray _ (by positivity)
    obtain ⟨f, r, hfx, hfr⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnot
    -- Negate `f`: `g = -f` satisfies `g x > -r` for `x ∈ C` and `g (w - (n+1)⁻¹ • u) < -r`:
    let v : A → ℝ := fun a => -(f (Pi.single a 1))
    have hfv : ∀ x : A → ℝ, -(f x) = ∑ a : A, v a * x a := by
      intro x
      have hx_eq : x = ∑ a : A, x a • Pi.single a (1 : ℝ) := by
        ext b
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_eq]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]; simp [v, mul_comm]
    have hnonneg : ∀ x ∈ C, 0 ≤ -(f x) := by
      intro x hx
      by_contra hlt; push Not at hlt
      have h0 : f 0 < r := hfx 0 hC_zero
      rw [map_zero] at h0
      obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ r < t * f x := by
        have hfx_pos : 0 < f x := by linarith
        refine ⟨max 0 ((r + 1) / f x), le_max_left _ _, ?_⟩
        have h1 : (r + 1) / f x ≤ max 0 ((r + 1) / f x) := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hfx_pos.le
        rw [div_mul_cancel₀ _ hfx_pos.ne'] at h2
        linarith
      have htx : f (t • x) < r := hfx (t • x) (hC_smul t ht0 x hx)
      rw [map_smul, smul_eq_mul] at htx
      linarith
    have hfw : -(f (w - ((n : ℝ) + 1)⁻¹ • u)) < 0 := by
      have h0 : f 0 < r := hfx 0 hC_zero
      rw [map_zero] at h0
      linarith
    have hvne : v ≠ 0 := by
      intro hv0
      have hzero : -(f (w - ((n : ℝ) + 1)⁻¹ • u)) = 0 := by
        rw [hfv]; simp [hv0]
      linarith
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    · intro x hx
      have hsum : ∑ a : A, (‖v‖⁻¹ • v) a * x a = ‖v‖⁻¹ * ∑ a : A, v a * x a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsum, ← hfv x]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (hnonneg x hx)
    · have hsum : ∑ a : A, (‖v‖⁻¹ • v) a * (w a - ((n : ℝ) + 1)⁻¹ * u a) =
          ‖v‖⁻¹ * (-(f (w - ((n : ℝ) + 1)⁻¹ • u))) := by
        rw [hfv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsum]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm) hfw
  choose seq hseq_norm hseq_nn hseq_lt using hsep
  -- By compactness of the unit sphere, extract a convergent subsequence:
  have hcomp : IsCompact (Metric.sphere (0 : A → ℝ) 1) := isCompact_sphere 0 1
  have hmem : ∀ n, seq n ∈ Metric.sphere (0 : A → ℝ) 1 := fun n => by
    simp [hseq_norm n]
  obtain ⟨c, hc_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  have hc_ne : c ≠ 0 := by
    intro hc0
    simp [hc0] at hc_mem
  refine ⟨c, hc_ne, ?_, ?_⟩
  · intro x hx
    have hlim : Tendsto (fun n => ∑ a : A, seq (φ n) a * x a) atTop
        (𝓝 (∑ a : A, c a * x a)) :=
      tendsto_finsetSum _ fun a _ =>
        ((continuous_apply a).continuousAt.tendsto.comp hφ_lim).mul_const (x a)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hseq_nn (φ n) x hx)
  · have hge : 0 ≤ ∑ a : A, c a * w a := by
      have hlim : Tendsto (fun n => ∑ a : A, seq (φ n) a * w a) atTop
          (𝓝 (∑ a : A, c a * w a)) :=
        tendsto_finsetSum _ fun a _ =>
          ((continuous_apply a).continuousAt.tendsto.comp hφ_lim).mul_const (w a)
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hseq_nn (φ n) w hw)
    have hle : ∑ a : A, c a * w a ≤ 0 := by
      have hinv : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
      have hlim : Tendsto (fun n => ∑ a : A, seq (φ n) a * (w a - ((φ n : ℝ) + 1)⁻¹ * u a))
          atTop (𝓝 (∑ a : A, c a * w a)) := by
        have h : Tendsto (fun n => ∑ a : A, seq (φ n) a * (w a - ((φ n : ℝ) + 1)⁻¹ * u a))
            atTop (𝓝 (∑ a : A, c a * (w a - 0 * u a))) :=
          tendsto_finsetSum (Finset.univ : Finset A) fun a _ =>
            ((continuous_apply a).continuousAt.tendsto.comp hφ_lim).mul
              (tendsto_const_nhds.sub (hinv.mul_const (u a)))
        simpa [zero_mul, sub_zero] using h
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hseq_lt (φ n)).le)
    linarith

/-- Shooting a ray `v - r • u` inside a closed convex cone `C` reaches the ray boundary. -/
private lemma exists_ray_boundary {A : Finset ℕ} {C : Set (A → ℝ)}
    (hC_closed : IsClosed C) {a₀ : A} {u : A → ℝ} (hu0 : 0 < u a₀)
    (hC_nn : ∀ x ∈ C, 0 ≤ x a₀) {v : A → ℝ} (hv : v ∈ C) :
    ∃ r : ℝ, 0 ≤ r ∧ v - r • u ∈ C ∧ ∀ s : ℝ, 0 < s → (v - r • u) - s • u ∉ C := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ v - r • u ∈ C}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hv⟩
  have hS_bdd : BddAbove S := by
    refine ⟨v a₀ / u a₀, fun r hr => ?_⟩
    have hnn := hC_nn (v - r • u) hr.2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hnn
    rw [le_div_iff₀ hu0]
    linarith
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hC_closed.preimage
      (continuous_const.sub (continuous_id.smul continuous_const)))
  have hsup_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  refine ⟨sSup S, hsup_mem.1, hsup_mem.2, fun s hs hmem => ?_⟩
  have hmem' : sSup S + s ∈ S := by
    refine ⟨by linarith [hsup_mem.1], ?_⟩
    have heq : v - (sSup S + s) • u = (v - sSup S • u) - s • u := by
      ext a; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact hmem
  have hle := le_csSup hS_bdd hmem'
  linarith

/-- For a nonzero polynomial `p` nonnegative on `(0, 1)`, any interior root in `(0, 1)` has
multiplicity at least `2`. -/
private lemma two_le_rootMultiplicity_of_nonneg_on_Icc {p : Polynomial ℝ} (hp : p ≠ 0)
    (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ p.eval x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hroot : p.eval t = 0) : 2 ≤ p.rootMultiplicity t := by
  have hmin : IsLocalMin (fun x => p.eval x) t := by
    refine Filter.Eventually.mono (Ioo_mem_nhds ht0 ht1) fun x hx => ?_
    dsimp only
    rw [hroot]
    exact hnn x hx
  have hderiv : p.derivative.eval t = 0 := by
    have h1 : deriv (fun x => p.eval x) t = 0 := hmin.deriv_eq_zero
    have h2 : deriv (fun x => p.eval x) t = p.derivative.eval t :=
      (Polynomial.hasDerivAt p t).deriv
    linarith
  have hdvd1 : (Polynomial.X - Polynomial.C t) ∣ p := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q, hq⟩ := hdvd1
  have hq0 : q.eval t = 0 := by
    have hd := congrArg (fun r : Polynomial ℝ => r.eval t) (congrArg Polynomial.derivative hq)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
      add_zero] at hd
    linarith
  have hdvd2 : (Polynomial.X - Polynomial.C t) ^ 2 ∣ p := by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    refine ⟨r, ?_⟩
    rw [hq, hr]; ring
  exact (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd2

/-- Root-index bound for any nonzero polynomial nonnegative on `(0, 1)`. -/
private lemma root_index_le_of_nonneg_on_Icc {p : Polynomial ℝ} (hp : p ≠ 0)
    (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ p.eval x) {Z : Finset ℝ}
    (hZ_root : ∀ t ∈ Z, p.eval t = 0) :
    2 * (Z.filter (fun t => 0 < t ∧ t < 1)).card +
      (if (0 : ℝ) ∈ Z then 1 else 0) + (if (1 : ℝ) ∈ Z then 1 else 0) ≤
      (if p.eval 0 = 0 then 1 else 0) +
        ∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r := by
  let Zint := Z.filter (fun t => 0 < t ∧ t < 1)
  let Z1 := Z.filter (fun t => t = 1)
  have hZ1_card : Z1.card = if (1 : ℝ) ∈ Z then 1 else 0 := by
    by_cases h1 : (1 : ℝ) ∈ Z
    · have : Z1 = {1} := by
        ext t; simp only [Z1, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h1, h⟩⟩
      rw [this, Finset.card_singleton, ite_eq_left h1]
    · have : Z1 = ∅ := by
        ext t; simp only [Z1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl; exact h1 ht
      rw [this, Finset.card_empty, ite_eq_right h1]
  have hdisj : Disjoint Zint Z1 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Zint, Z1, Finset.mem_filter] at ht1 ht2
    linarith [ht1.2.2, ht2.2]
  have hsub : Zint ∪ Z1 ⊆ p.roots.toFinset.filter (0 < ·) := by
    intro t ht
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    rcases Finset.mem_union.mp ht with ht | ht
    · simp only [Zint, Finset.mem_filter] at ht
      exact ⟨hZ_root t ht.1, ht.2.1⟩
    · simp only [Z1, Finset.mem_filter] at ht
      exact ⟨hZ_root t ht.1, by linarith [ht.2]⟩
  have h0le : (if (0 : ℝ) ∈ Z then 1 else 0) ≤ if p.eval 0 = 0 then 1 else 0 := by
    by_cases h0 : (0 : ℝ) ∈ Z
    · simp [h0, hZ_root 0 h0]
    · simp [h0]
  have hint_le : 2 * Zint.card ≤ ∑ r ∈ Zint, p.rootMultiplicity r := by
    calc 2 * Zint.card = ∑ _r ∈ Zint, 2 := by simp [mul_comm]
      _ ≤ ∑ r ∈ Zint, p.rootMultiplicity r := Finset.sum_le_sum fun r hr => by
          simp only [Zint, Finset.mem_filter] at hr
          exact two_le_rootMultiplicity_of_nonneg_on_Icc hp hnn hr.2.1 hr.2.2 (hZ_root r hr.1)
  have h1_le : Z1.card ≤ ∑ r ∈ Z1, p.rootMultiplicity r := by
    calc Z1.card = ∑ _r ∈ Z1, 1 := by simp
      _ ≤ ∑ r ∈ Z1, p.rootMultiplicity r := Finset.sum_le_sum fun r hr => by
          simp only [Z1, Finset.mem_filter] at hr
          exact (Polynomial.rootMultiplicity_pos hp).mpr (hZ_root r hr.1)
  have hsum_le : ∑ r ∈ Zint ∪ Z1, p.rootMultiplicity r ≤
      ∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj] at hsum_le
  dsimp only [Zint] at hint_le hsum_le
  omega

/-- Generic existence of a nonnegative polynomial in a Chebyshev-type linear family `L` with
prescribed zero set `S ⊆ [0, 1]` of maximum index `A.card - 1`. -/
private lemma exists_nonneg_poly_with_exact_zeros {A : Finset ℕ} (hA : A.Nonempty)
    (L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ)
    (hL_inj : ∀ c : A → ℝ, c ≠ 0 → L c ≠ 0)
    (hL_bound : ∀ c : A → ℝ, c ≠ 0 →
      (if (L c).eval 0 = 0 then 1 else 0) +
        ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1)
    {S : Finset ℝ}
    (hS_idx : 2 * (S.filter (fun t => 0 < t ∧ t < 1)).card +
      (if (0 : ℝ) ∈ S then 1 else 0) + (if (1 : ℝ) ∈ S then 1 else 0) = A.card - 1) :
    ∃ c : A → ℝ, c ≠ 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (L c).eval t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (L c).eval t = 0 ↔ t ∈ S) := by
  let Sint := S.filter (fun t => 0 < t ∧ t < 1)
  let Send := S.filter (fun t => t = 0 ∨ t = 1)
  have hSend_card : Send.card =
      (if (0 : ℝ) ∈ S then 1 else 0) + (if (1 : ℝ) ∈ S then 1 else 0) := by
    have hsplit : Send = (S.filter (· = 0)) ∪ (S.filter (· = 1)) := by
      ext t; simp [Send, and_or_left]
    have hdisj : Disjoint (S.filter (· = 0)) (S.filter (· = 1)) := by
      rw [Finset.disjoint_left]; intro t h0 h1
      simp only [Finset.mem_filter] at h0 h1; linarith
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    · by_cases h0 : (0 : ℝ) ∈ S
      · have : S.filter (· = 0) = {0} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
        rw [this, Finset.card_singleton, ite_eq_left h0]
      · have : S.filter (· = 0) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ht rfl; exact h0 ht
        rw [this, Finset.card_empty, ite_eq_right h0]
    · by_cases h1 : (1 : ℝ) ∈ S
      · have : S.filter (· = 1) = {1} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h1, h⟩⟩
        rw [this, Finset.card_singleton, ite_eq_left h1]
      · have : S.filter (· = 1) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ht rfl; exact h1 ht
        rw [this, Finset.card_empty, ite_eq_right h1]
  -- Define linear evaluation map `ev` with `finrank codomain = A.card - 1 < A.card`:
  let ev : (A → ℝ) →ₗ[ℝ] (Sint → ℝ) × (Sint → ℝ) × (Send → ℝ) := {
    toFun := fun c =>
      (fun t => (L c).eval t.val, fun t => (L c).derivative.eval t.val, fun t => (L c).eval t.val)
    map_add' := fun c₁ c₂ => by
      ext t <;> simp [map_add, Polynomial.eval_add]
    map_smul' := fun r c => by
      ext t <;> simp [map_smul, Polynomial.eval_smul] }
  have hfin_dom : Module.finrank ℝ (A → ℝ) = A.card := by
    simp [Fintype.card_coe]
  have hfin_cod : Module.finrank ℝ ((Sint → ℝ) × (Sint → ℝ) × (Send → ℝ)) = A.card - 1 := by
    rw [Module.finrank_prod, Module.finrank_prod]
    simp only [Module.finrank_pi, Fintype.card_coe, hSend_card, Sint]
    omega
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hpos : 0 < A.card := Finset.card_pos.mpr hA
    omega
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let p := L c₀
  have hp_ne : p ≠ 0 := hL_inj c₀ hc₀_ne
  have hp_int : ∀ t ∈ Sint, p.eval t = 0 ∧ p.derivative.eval t = 0 := fun t ht => by
    have h := LinearMap.mem_ker.mp hc₀_ker
    have h1 := congrFun (congrArg Prod.fst h) ⟨t, ht⟩
    have h2 := congrFun (congrArg (fun x => x.2.1) h) ⟨t, ht⟩
    exact ⟨h1, h2⟩
  have hp_end : ∀ t ∈ Send, p.eval t = 0 := fun t ht => by
    have h := LinearMap.mem_ker.mp hc₀_ker
    exact congrFun (congrArg (fun x => x.2.2) h) ⟨t, ht⟩
  have hmult_int : ∀ t ∈ Sint, 2 ≤ p.rootMultiplicity t := by
    intro t ht
    obtain ⟨h0, hd0⟩ := hp_int t ht
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hq0 : q.eval t = 0 := by
      have hd := congrArg (fun r : Polynomial ℝ => r.eval t) (congrArg Polynomial.derivative hq)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        add_zero] at hd
      linarith
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    exact (Polynomial.le_rootMultiplicity_iff hp_ne).mpr ⟨r, by rw [hq, hr]; ring⟩
  -- Let `S1 = S.filter (· = 1)`. Then `Sint ∪ S1 ⊆ p.roots.toFinset.filter (0 < ·)` and
  -- the sum of multiplicities already equals the upper bound `A.card - 1`:
  let S1 := S.filter (· = 1)
  have hS1_card : S1.card = if (1 : ℝ) ∈ S then 1 else 0 := by
    by_cases h1 : (1 : ℝ) ∈ S
    · have : S1 = {1} := by
        ext t; simp only [S1, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h1, h⟩⟩
      rw [this, Finset.card_singleton, ite_eq_left h1]
    · have : S1 = ∅ := by
        ext t; simp only [S1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl; exact h1 ht
      rw [this, Finset.card_empty, ite_eq_right h1]
  have hdisj : Disjoint Sint S1 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Sint, S1, Finset.mem_filter] at ht1 ht2; linarith [ht1.2.2, ht2.2]
  have hsub : Sint ∪ S1 ⊆ p.roots.toFinset.filter (0 < ·) := by
    intro t ht
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ⟨(hp_int t ht).1, (Finset.mem_filter.mp ht).2.1⟩
    · have ht' := Finset.mem_filter.mp ht
      exact ⟨hp_end t (Finset.mem_filter.mpr ⟨ht'.1, Or.inr ht'.2⟩), by linarith [ht'.2]⟩
  have h0_le : (if (0 : ℝ) ∈ S then 1 else 0) ≤ if p.eval 0 = 0 then 1 else 0 := by
    by_cases h0 : (0 : ℝ) ∈ S
    · simp [h0, hp_end 0 (Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩)]
    · simp [h0]
  have hbd := hL_bound c₀ hc₀_ne
  have hint_sum : 2 * Sint.card ≤ ∑ r ∈ Sint, p.rootMultiplicity r := by
    calc 2 * Sint.card = ∑ _r ∈ Sint, 2 := by simp [mul_comm]
      _ ≤ ∑ r ∈ Sint, p.rootMultiplicity r := Finset.sum_le_sum hmult_int
  have hS1_sum : S1.card ≤ ∑ r ∈ S1, p.rootMultiplicity r := by
    calc S1.card = ∑ _r ∈ S1, 1 := by simp
      _ ≤ ∑ r ∈ S1, p.rootMultiplicity r := Finset.sum_le_sum fun r hr => by
          have hr' := Finset.mem_filter.mp hr
          exact (Polynomial.rootMultiplicity_pos hp_ne).mpr
            (hp_end r (Finset.mem_filter.mpr ⟨hr'.1, Or.inr hr'.2⟩))
  have hsum_sub : ∑ r ∈ Sint ∪ S1, p.rootMultiplicity r ≤
      ∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj] at hsum_sub
  -- Every inequality is an equality!
  have hall_eq : (if (0 : ℝ) ∈ S then 1 else 0) = (if p.eval 0 = 0 then 1 else 0) ∧
      (∑ r ∈ Sint, p.rootMultiplicity r = 2 * Sint.card) ∧
      (∑ r ∈ S1, p.rootMultiplicity r = S1.card) ∧
      (∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r =
        ∑ r ∈ Sint ∪ S1, p.rootMultiplicity r) := by
    rw [Finset.sum_union hdisj]
    have hbd' : (if p.eval 0 = 0 then 1 else 0) +
        ∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r ≤ A.card - 1 := hbd
    have hS_idx' : 2 * Sint.card + (if (0 : ℝ) ∈ S then 1 else 0) + S1.card = A.card - 1 := by
      rw [hS1_card]; exact hS_idx
    omega
  -- Hence `p` has exact zero set `S` on `[0, 1]`, and multiplicity 2 at every `t ∈ Sint`:
  have hp_zeros : ∀ t ∈ Icc (0 : ℝ) 1, p.eval t = 0 ↔ t ∈ S := by
    intro t ht
    constructor
    · intro hpt
      by_cases ht0 : t = 0
      · subst ht0
        by_contra h0not
        simp [h0not, hpt] at hall_eq
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htmem : t ∈ p.roots.toFinset.filter (0 < ·) := by
          rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
          exact ⟨hpt, htpos⟩
        by_contra htS
        have htnot : t ∉ Sint ∪ S1 := by
          intro h; rcases Finset.mem_union.mp h with h | h
          · exact htS (Finset.mem_filter.mp h).1
          · exact htS (Finset.mem_filter.mp h).1
        have hpos : 0 < p.rootMultiplicity t := (Polynomial.rootMultiplicity_pos hp_ne).mpr hpt
        have hstrict : ∑ r ∈ Sint ∪ S1, p.rootMultiplicity r <
            ∑ r ∈ p.roots.toFinset.filter (0 < ·), p.rootMultiplicity r := by
          have h1 := Finset.sum_le_sum_of_subset (f := fun r => p.rootMultiplicity r)
            (Finset.insert_subset htmem hsub)
          rw [Finset.sum_insert htnot] at h1
          omega
        omega
    · intro htS
      by_cases ht0 : t = 0
      · exact hp_end t (Finset.mem_filter.mpr ⟨htS, Or.inl ht0⟩)
      · by_cases ht1 : t = 1
        · exact hp_end t (Finset.mem_filter.mpr ⟨htS, Or.inr ht1⟩)
        · exact (hp_int t (Finset.mem_filter.mpr
            ⟨htS, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩)).1
  have hmult_eq2 : ∀ t ∈ Sint, p.rootMultiplicity t = 2 := by
    intro t ht
    by_contra hne
    have hge3 : 3 ≤ p.rootMultiplicity t := by
      have := hmult_int t ht; omega
    have hgt : 2 * Sint.card < ∑ r ∈ Sint, p.rootMultiplicity r := by
      have h1 : 2 * Sint.card = ∑ _r ∈ Sint, 2 := by simp [mul_comm]
      rw [h1]
      exact Finset.sum_lt_sum (fun r hr => hmult_int r hr) ⟨t, ht, by omega⟩
    omega
  -- Factor out the root polynomial `g` on `[0, 1]`:
  -- Equivalently, `p` does not change sign on `[0, 1] \ S` because `p` has even multiplicity at
  -- every interior root!
  -- Define `g` with double roots on `Sint` and simple roots at any endpoints in `S`:
  let g : Polynomial ℝ :=
    (∏ t ∈ Sint, (Polynomial.X - Polynomial.C t) ^ 2) *
      (if (0 : ℝ) ∈ S then Polynomial.X else 1) *
      (if (1 : ℝ) ∈ S then Polynomial.C 1 - Polynomial.X else 1)
  have hg_dvd : g ∣ p := by
    have hd1 : (∏ t ∈ Sint, (Polynomial.X - Polynomial.C t) ^ 2) ∣ p := by
      refine Finset.prod_dvd_of_coprime (fun t₁ ht₁ t₂ ht₂ hne => ?_) (fun t ht => ?_)
      · exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne).pow
      · exact (Polynomial.le_rootMultiplicity_iff hp_ne).mp (hmult_int t ht)
    have hd2 : (if (0 : ℝ) ∈ S then Polynomial.X else 1) ∣ p := by
      split_ifs with h0
      · simpa using Polynomial.dvd_iff_isRoot.mpr
          (hp_end 0 (Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩))
      · exact one_dvd _
    have hd3 : (if (1 : ℝ) ∈ S then Polynomial.C 1 - Polynomial.X else 1) ∣ p := by
      split_ifs with h1
      · have h := Polynomial.dvd_iff_isRoot.mpr (hp_end 1 (Finset.mem_filter.mpr ⟨h1, Or.inr rfl⟩))
        obtain ⟨q, hq⟩ := h
        exact ⟨-q, by rw [hq]; ring⟩
      · exact one_dvd _
    have hcop12 : IsCoprime (∏ t ∈ Sint, (Polynomial.X - Polynomial.C t) ^ 2)
        (if (0 : ℝ) ∈ S then Polynomial.X else 1) := by
      split_ifs with h0
      · refine IsCoprime.prod_left fun t ht => ?_
        have htpos : t ≠ 0 := (Finset.mem_filter.mp ht).2.1.ne'
        have h : IsCoprime ((Polynomial.X - Polynomial.C t) ^ 2)
            (Polynomial.X - Polynomial.C (0 : ℝ)) :=
          (Polynomial.pairwise_coprime_X_sub_C (K := ℝ) Function.injective_id htpos).pow_left
        simpa using h
      · exact isCoprime_one_right
    have hcop13 : IsCoprime (∏ t ∈ Sint, (Polynomial.X - Polynomial.C t) ^ 2)
        (if (1 : ℝ) ∈ S then Polynomial.C 1 - Polynomial.X else 1) := by
      split_ifs with h1
      · refine IsCoprime.prod_left fun t ht => ?_
        have ht1 : t ≠ 1 := (Finset.mem_filter.mp ht).2.2.ne
        have h : IsCoprime ((Polynomial.X - Polynomial.C t) ^ 2)
            (Polynomial.X - Polynomial.C (1 : ℝ)) :=
          (Polynomial.pairwise_coprime_X_sub_C (K := ℝ) Function.injective_id ht1).pow_left
        obtain ⟨a, b, hab⟩ := h
        exact ⟨a, -b, by linear_combination hab⟩
      · exact isCoprime_one_right
    have hcop23 : IsCoprime (if (0 : ℝ) ∈ S then (Polynomial.X : Polynomial ℝ) else 1)
        (if (1 : ℝ) ∈ S then Polynomial.C 1 - Polynomial.X else 1) := by
      split_ifs with h0 h1
      · exact ⟨1, 1, by simp⟩
      · exact isCoprime_one_right
      · exact isCoprime_one_left
      · exact isCoprime_one_left
    exact (hcop12.mul_dvd hd1 hd2 |> fun h12 => (hcop13.mul_left hcop23).mul_dvd h12 hd3)
  obtain ⟨q, hq⟩ := hg_dvd
  -- `q` has NO roots on `(0, 1]`!
  have hq_ne0 : ∀ t ∈ Ioc (0 : ℝ) 1, q.eval t ≠ 0 := by
    intro t ht hqt
    by_cases htS : t ∈ S
    · have hq_dvd : (Polynomial.X - Polynomial.C t) ∣ q := Polynomial.dvd_iff_isRoot.mpr hqt
      by_cases ht1 : t = 1
      · subst ht1
        have h1S : (1 : ℝ) ∈ S := htS
        have hdvd2 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ p := by
          obtain ⟨r, hr⟩ := hq_dvd
          have h1dvd : (Polynomial.X - Polynomial.C 1) ∣ g := by
            refine dvd_mul_of_dvd_right ?_ _
            rw [ite_eq_left h1S]
            exact ⟨-1, by ring⟩
          obtain ⟨s, hs⟩ := h1dvd
          refine ⟨s * r, ?_⟩
          rw [hq, hs, hr]; ring
        have h2le : 2 ≤ p.rootMultiplicity 1 := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr hdvd2
        have h1mem : (1 : ℝ) ∈ S1 := Finset.mem_filter.mpr ⟨h1S, rfl⟩
        have hS1_eq : S1 = {1} := by
          ext x; simp only [S1, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h1S, h⟩⟩
        have hmult1 : p.rootMultiplicity 1 = 1 := by
          have := hall_eq.2.2.1
          rw [hS1_eq, Finset.sum_singleton, Finset.card_singleton] at this
          exact this
        omega
      · have htint : t ∈ Sint :=
          Finset.mem_filter.mpr ⟨htS, ht.1, lt_of_le_of_ne ht.2 ht1⟩
        have hdvd3 : (Polynomial.X - Polynomial.C t) ^ 3 ∣ p := by
          obtain ⟨r, hr⟩ := hq_dvd
          have h2dvd : (Polynomial.X - Polynomial.C t) ^ 2 ∣ g := by
            refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
            exact Finset.dvd_prod_of_mem _ htint
          obtain ⟨s, hs⟩ := h2dvd
          refine ⟨s * r, ?_⟩
          rw [hq, hs, hr]; ring
        have h3le : 3 ≤ p.rootMultiplicity t := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr hdvd3
        have h2eq : p.rootMultiplicity t = 2 := hmult_eq2 t htint
        omega
    · have hp0 : p.eval t = 0 := by rw [hq, Polynomial.eval_mul, hqt, mul_zero]
      exact htS ((hp_zeros t ⟨ht.1.le, ht.2⟩).mp hp0)
  -- Since `q.eval` is continuous and nonzero on the connected interval `(0, 1]`, it has constant
  -- sign on `(0, 1]`, hence `q ≥ 0` on `[0, 1]` or `q ≤ 0` on `[0, 1]`:
  have hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g.eval t := by
    intro t ht
    simp only [g, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun s _ => sq_nonneg _) ?_) ?_
    · split_ifs <;> simp [ht.1]
    · split_ifs <;> simp [ht.2]
  have hsign : (∀ t ∈ Ioc (0 : ℝ) 1, 0 < q.eval t) ∨ (∀ t ∈ Ioc (0 : ℝ) 1, q.eval t < 0) := by
    rcases lt_or_gt_of_ne (hq_ne0 1 ⟨zero_lt_one, le_rfl⟩) with hneg | hpos
    · right
      intro t ht
      by_contra hge; push Not at hge
      have hpos_t : 0 < q.eval t := lt_of_le_of_ne hge (Ne.symm (hq_ne0 t ht))
      have h0mem : (0 : ℝ) ∈ Icc (q.eval 1) (q.eval t) := ⟨hneg.le, hpos_t.le⟩
      have hivt := intermediate_value_Icc' ht.2 q.continuous.continuousOn h0mem
      obtain ⟨s, hs, hqs⟩ := hivt
      exact hq_ne0 s ⟨ht.1.trans_le hs.1, hs.2⟩ hqs
    · left
      intro t ht
      by_contra hle; push Not at hle
      have hneg_t : q.eval t < 0 := lt_of_le_of_ne hle (hq_ne0 t ht)
      have h0mem : (0 : ℝ) ∈ Icc (q.eval t) (q.eval 1) := ⟨hneg_t.le, hpos.le⟩
      have hivt := intermediate_value_Icc ht.2 q.continuous.continuousOn h0mem
      obtain ⟨s, hs, hqs⟩ := hivt
      exact hq_ne0 s ⟨ht.1.trans_le hs.1, hs.2⟩ hqs
  rcases hsign with hpos | hneg
  · refine ⟨c₀, hc₀_ne, fun t ht => ?_, hp_zeros⟩
    rw [show L c₀ = p from rfl, hq, Polynomial.eval_mul]
    refine mul_nonneg (hg_nn t ht) ?_
    by_cases ht0 : t = 0
    · subst ht0
      have hlim : Tendsto (fun s => q.eval s) (𝓝[>] 0) (𝓝 (q.eval 0)) :=
        q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s (hs0 : 0 < s) (hs1 : s < 1)
      exact (hpos s ⟨hs0, hs1.le⟩).le
    · exact (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩).le
  · refine ⟨-c₀, neg_ne_zero.mpr hc₀_ne, fun t ht => ?_, fun t ht => ?_⟩
    · rw [map_neg, Polynomial.eval_neg, show L c₀ = p from rfl, hq, Polynomial.eval_mul,
        ← mul_neg]
      refine mul_nonneg (hg_nn t ht) ?_
      by_cases ht0 : t = 0
      · subst ht0
        have hlim : Tendsto (fun s => -q.eval s) (𝓝[>] 0) (𝓝 (-q.eval 0)) :=
          (q.continuous.neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with s (hs0 : 0 < s) (hs1 : s < 1)
        linarith [hneg s ⟨hs0, hs1.le⟩]
      · linarith [hneg t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩]
    · rw [map_neg, Polynomial.eval_neg, neg_eq_zero]
      exact hp_zeros t ht

/-- Cell decomposition of any step density `f ∈ stepDensities k` into `k + 1` adjacent intervals
`[x_i, x_{i+1}]` with `0 = x_0 ≤ x_1 ≤ ... ≤ x_{k+1} = 1` and nonnegative heights `c_i`. -/
private lemma stepDensities_cell_decomp {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ stepDensities k) :
    ∃ (x : Fin (k + 2) → ℝ) (c : Fin (k + 1) → ℝ),
      Monotone x ∧ x 0 = 0 ∧ x (Fin.last (k + 1)) = 1 ∧
      (∀ i : Fin (k + 1), 0 ≤ c i) ∧
      (∀ i : Fin (k + 1), c i = f (x i.succ)) ∧
      ∀ a : ℕ, (∫ t in (0 : ℝ)..1, t ^ a * f t) =
        ∑ i : Fin (k + 1), c i * ∫ t in (x i.castSucc)..(x i.succ), t ^ a := by
  obtain ⟨hf_nn, cuts, hcuts_sub, hcuts_card, hf_const⟩ := hf
  let m := cuts.card
  let e : Fin m ↪o ℝ := cuts.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin m, e j ∈ Ioo (0 : ℝ) 1 := fun j =>
    hcuts_sub (Finset.orderEmbOfFin_mem cuts rfl j)
  let x : Fin (k + 2) → ℝ := fun i =>
    if h0 : i.val = 0 then 0
    else if hm : i.val ≤ m then e ⟨i.val - 1, by omega⟩
    else 1
  have hx0 : x 0 = 0 := by simp [x]
  have hxlast : x (Fin.last (k + 1)) = 1 := by
    simp only [x, Fin.val_last]
    have hne : k + 1 ≠ 0 := by omega
    have hgt : ¬(k + 1 ≤ m) := by omega
    simp [hgt]
  have hx_mono : Monotone x := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only [x]
    split_ifs with hi0 hj0 hjm him hjm'
    · exact le_rfl
    · exact (he_mem _).1.le
    · exact zero_le_one
    · omega
    · exact e.monotone (by change i.val - 1 ≤ j.val - 1; omega)
    · exact (he_mem _).2.le
    · omega
    · omega
    · exact le_rfl
  have hx_Icc : ∀ i : Fin (k + 2), x i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hx0 ▸ hx_mono (Fin.zero_le i), hxlast ▸ hx_mono (Fin.le_last i)⟩
  let c : Fin (k + 1) → ℝ := fun i => f (x i.succ)
  have hc_nn : ∀ i : Fin (k + 1), 0 ≤ c i := fun i => hf_nn _ (hx_Icc _)
  -- On each cell `(x i.castSucc, x i.succ]`, `f t = c i`:
  have hf_cell : ∀ i : Fin (k + 1), ∀ t ∈ Ioc (x i.castSucc) (x i.succ), f t = c i := by
    intro i t ht
    have hlt : x i.castSucc < x i.succ := lt_of_lt_of_le ht.1 ht.2
    dsimp only [c]
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨(hx_Icc _).1.trans ht.1.le, ht.2.trans (hx_Icc _).2⟩
    refine hf_const t ht_Icc (x i.succ) (hx_Icc _) fun s hs => ?_
    have hs_range : s ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    obtain ⟨j, rfl⟩ := hs_range
    have hj_eq : e j = x ⟨j.val + 1, by omega⟩ := by
      simp only [x]
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 ≤ m := by omega
      simp [h2]
    rw [hj_eq]
    by_cases hji : j.val + 1 ≤ i.val
    · have hle1 : x ⟨j.val + 1, by omega⟩ ≤ x i.castSucc :=
        hx_mono (by change j.val + 1 ≤ i.val; omega)
      have h1 : ¬(t ≤ x ⟨j.val + 1, by omega⟩) := not_le.mpr (lt_of_le_of_lt hle1 ht.1)
      have h2 : ¬(x i.succ ≤ x ⟨j.val + 1, by omega⟩) :=
        not_le.mpr (lt_of_le_of_lt hle1 hlt)
      simp [h1, h2]
    · have hle2 : x i.succ ≤ x ⟨j.val + 1, by omega⟩ :=
        hx_mono (by change i.val + 1 ≤ j.val + 1; omega)
      have h1 : t ≤ x ⟨j.val + 1, by omega⟩ := ht.2.trans hle2
      simp [h1, hle2]
  refine ⟨x, c, hx_mono, hx0, hxlast, hc_nn, fun _ => rfl, fun a => ?_⟩
  have hcell_int : ∀ i : Fin (k + 1),
      IntervalIntegrable (fun t : ℝ => t ^ a * f t) volume (x i.castSucc) (x i.succ) := by
    intro i
    have hle : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
    refine (((continuous_pow a).intervalIntegrable (x i.castSucc) (x i.succ)).mul_const
      (c i)).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [Set.uIoc_of_le hle] at ht
    simp [hf_cell i t ht]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => if h : i < k + 2 then x ⟨i, h⟩ else 1) (n := k + 1)
    (f := fun t : ℝ => t ^ a * f t) (fun i hi => by
      have hi1 : i < k + 2 := by omega
      have hi2 : i + 1 < k + 2 := by omega
      simp only [hi1, hi2, ↓reduceDIte]
      exact hcell_int ⟨i, hi⟩)
  have h0_eq : (if h : (0 : ℕ) < k + 2 then x ⟨0, h⟩ else 1) = 0 := by
    simp [hx0]
  have hend_eq : (if h : k + 1 < k + 2 then x ⟨k + 1, h⟩ else 1) = 1 := by
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    exact hxlast
  rw [h0_eq, hend_eq] at hsplit
  have hrhs : (∑ i : Fin (k + 1), c i * ∫ t in (x i.castSucc)..(x i.succ), t ^ a) =
      ∑ i ∈ Finset.range (k + 1),
        if h : i < k + 1 then c ⟨i, h⟩ * ∫ t in (x (⟨i, h⟩ : Fin (k + 1)).castSucc)..
          (x (⟨i, h⟩ : Fin (k + 1)).succ), t ^ a else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [← hsplit, hrhs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  have hi1 : i < k + 2 := by omega
  have hi2 : i + 1 < k + 2 := by omega
  simp only [hi', hi1, hi2, ↓reduceDIte]
  have hle : x ⟨i, hi1⟩ ≤ x ⟨i + 1, hi2⟩ := hx_mono (by change i ≤ i + 1; omega)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le hle] at ht
  rw [hf_cell ⟨i, hi'⟩ t ht]; ring

/-- Every step density has its moment vector in `momentCone A`. -/
private lemma stepMoments_subset_momentCone (A : Finset ℕ) (k : ℕ) :
    stepMoments A k ⊆ momentCone A := by
  apply closure_minimal _ (isClosed_closure : IsClosed (momentCone A))
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨x, c, hx_mono, hx0, hxlast, hc_nn, _, hdecomp⟩ := stepDensities_cell_decomp hf
  have hx_Icc : ∀ i : Fin (k + 2), x i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hx0 ▸ hx_mono (Fin.zero_le i), hxlast ▸ hx_mono (Fin.le_last i)⟩
  -- Each cell integral `c_i * ∫_{x_i}^{x_{i+1}} t^a dt` is realized by the measure
  -- `⟨c_i, hc_nn i⟩ • volume.restrict (Ioc (x_i) (x_{i+1}))`:
  have hcell_mem : ∀ i : Fin (k + 1),
      (fun a : A => c i * ∫ t in (x i.castSucc)..(x i.succ), t ^ a.val) ∈ momentCone A := by
    intro i
    have hle : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
    let w : NNReal := ⟨c i, hc_nn i⟩
    let μ : Measure ℝ := w • volume.restrict (Ioc (x i.castSucc) (x i.succ))
    have hIoc_sub : Ioc (x i.castSucc) (x i.succ) ⊆ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨(hx_Icc _).1.trans ht.1.le, ht.2.trans (hx_Icc _).2⟩
    refine subset_closure ⟨μ, fun a => ⟨?_, ?_⟩⟩
    · rw [IntegrableOn, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_self_of_subset_right hIoc_sub]
      exact ((continuous_pow a.val).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self |>.smul_measure_nnreal
    · dsimp only
      rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_self_of_subset_right hIoc_sub, integral_smul_nnreal_measure,
        intervalIntegral.integral_of_le hle]
      rfl
  have heq : densityMoment A f =
      ∑ i : Fin (k + 1), (fun a : A => c i * ∫ t in (x i.castSucc)..(x i.succ), t ^ a.val) := by
    funext a
    simp only [densityMoment, Finset.sum_apply, hdecomp a.val]
  rw [heq]
  change (∑ i : Fin (k + 1), _) ∈ (momentPointedCone A : Set (A → ℝ))
  exact (momentPointedCone A).sum_mem fun i _ => hcell_mem i

/-! ### Section 7: Sharp breakpoint budget for general step densities (Theorem 1) -/

/-- Auxiliary lemma: `λ • densityMoment A (fun _ => 1) + ∑ t ∈ Z, α t • shiftedCurve A hA t`
lies in `stepMoments A k` whenever `index(Z) ≤ k`. -/
private lemma shiftedCurve_sum_add_const_mem_stepMoments (A : Finset ℕ) (hA : A.Nonempty)
    {k : ℕ} {Z : Finset ℝ} (hZ_sub : (Z : Set ℝ) ⊆ Icc 0 1)
    (hZ_idx : 2 * (Z.filter (fun t => 0 < t ∧ t < 1)).card +
      (if (0 : ℝ) ∈ Z then 1 else 0) + (if (1 : ℝ) ∈ Z then 1 else 0) ≤ k)
    {α : ℝ → ℝ} (hα : ∀ t ∈ Z, 0 ≤ α t) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam • densityMoment A (fun _ => 1) + ∑ t ∈ Z, α t • shiftedCurve A hA t ∈
      stepMoments A k := by
  let b := A.min' hA
  let Zint := Z.filter (fun t => 0 < t ∧ t < 1)
  -- Choose `δ > 0` small enough so `ε ∈ (0, δ)` keeps all pulses inside `(0, 1)`:
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ t ∈ Zint, t + δ < 1 := by
    by_cases hne : Zint.Nonempty
    · let M := Zint.max' hne
      have hM_mem : M ∈ Zint := Zint.max'_mem hne
      have hM_lt : M < 1 := (Finset.mem_filter.mp hM_mem).2.2
      refine ⟨(1 - M) / 2, by linarith, by linarith [(Finset.mem_filter.mp hM_mem).2.1], ?_⟩
      intro t ht
      have htM : t ≤ M := Zint.le_max' t ht
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun t ht => (hne ⟨t, ht⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_lt1, hδ_int⟩ := hδ_exists
  -- For `ε ∈ (0, δ)`, define the pulse `g ε t` for each `t ∈ Z`:
  let g (ε t x : ℝ) : ℝ :=
    if t = 0 then (if x ≤ ε then α 0 * ((b : ℝ) + 1) / ε ^ (b + 1) else 0)
    else if t = 1 then (if 1 - ε < x then α 1 / ε else 0)
    else (if t < x ∧ x ≤ t + ε then α t / (t ^ b * ε) else 0)
  let f (ε x : ℝ) : ℝ := lam + ∑ t ∈ Z, g ε t x
  -- Show `f ε ∈ stepDensities k` for every `ε ∈ (0, δ)`:
  have hf_mem : ∀ ε : ℝ, 0 < ε → ε < δ → f ε ∈ stepDensities k := by
    intro ε hε0 hεδ
    have hε1 : ε < 1 := hεδ.trans hδ_lt1
    refine ⟨fun x _ => add_nonneg hlam (Finset.sum_nonneg fun t ht => ?_), ?_⟩
    · dsimp only [g]
      split_ifs with ht0 _ ht1 _ _
      · subst ht0; exact div_nonneg (mul_nonneg (hα 0 ht) (by positivity)) (by positivity)
      · exact le_rfl
      · subst ht1; exact div_nonneg (hα 1 ht) hε0.le
      · exact le_rfl
      · have htpos : 0 < t := lt_of_le_of_ne (hZ_sub ht).1 (Ne.symm ht0)
        exact div_nonneg (hα t ht) (by positivity)
      · exact le_rfl
    · let C0 : Finset ℝ := if (0 : ℝ) ∈ Z then {ε} else ∅
      let C1 : Finset ℝ := if (1 : ℝ) ∈ Z then {1 - ε} else ∅
      let Cint : Finset ℝ := Zint.biUnion fun t => {t, t + ε}
      refine ⟨C0 ∪ C1 ∪ Cint, ?_, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_union.mp hs with hs | hs
        · rcases Finset.mem_union.mp hs with hs | hs
          · dsimp only [C0] at hs; split_ifs at hs
            · rw [Finset.mem_singleton.mp hs]; exact ⟨hε0, hε1⟩
            · exact (Finset.notMem_empty _ hs).elim
          · dsimp only [C1] at hs; split_ifs at hs
            · rw [Finset.mem_singleton.mp hs]; exact ⟨by linarith, by linarith⟩
            · exact (Finset.notMem_empty _ hs).elim
        · obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
          have ht' := (Finset.mem_filter.mp ht).2
          rcases Finset.mem_insert.mp hst with rfl | hst
          · exact ⟨ht'.1, ht'.2⟩
          · rw [Finset.mem_singleton.mp hst]
            exact ⟨by linarith, by linarith [hδ_int t ht]⟩
      · have hC0 : C0.card ≤ if (0 : ℝ) ∈ Z then 1 else 0 := by
          dsimp only [C0]; split_ifs <;> simp
        have hC1 : C1.card ≤ if (1 : ℝ) ∈ Z then 1 else 0 := by
          dsimp only [C1]; split_ifs <;> simp
        have hCint : Cint.card ≤ 2 * Zint.card := by
          calc Cint.card ≤ ∑ t ∈ Zint, ({t, t + ε} : Finset ℝ).card := Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ Zint, 2 := Finset.sum_le_sum fun t _ => Finset.card_le_two
            _ = 2 * Zint.card := by simp [mul_comm]
        calc (C0 ∪ C1 ∪ Cint).card ≤ (C0 ∪ C1).card + Cint.card := Finset.card_union_le _ _
          _ ≤ C0.card + C1.card + Cint.card := by linarith [Finset.card_union_le C0 C1]
          _ ≤ k := by dsimp only [Zint] at hCint; omega
      · intro x _ y _ hxy
        dsimp only [f]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        dsimp only [g]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte]
          have hmem : ε ∈ C0 ∪ C1 ∪ Cint :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [C0, ht]))
          simp [hxy ε hmem]
        · by_cases ht1 : t = 1
          · subst ht1
            simp only [ht0, ↓reduceIte]
            have hmem : 1 - ε ∈ C0 ∪ C1 ∪ Cint :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [C1, ht]))
            have hlt : 1 - ε < x ↔ 1 - ε < y := by
              rw [← not_le, ← not_le, hxy (1 - ε) hmem]
            simp [hlt]
          · simp only [ht0, ht1, ↓reduceIte]
            have htint : t ∈ Zint := Finset.mem_filter.mpr
              ⟨ht, lt_of_le_of_ne (hZ_sub ht).1 (Ne.symm ht0),
                lt_of_le_of_ne (hZ_sub ht).2 ht1⟩
            have hmem1 : t ∈ C0 ∪ C1 ∪ Cint :=
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htint, by simp⟩)
            have hmem2 : t + ε ∈ C0 ∪ C1 ∪ Cint :=
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htint, by simp⟩)
            have h1 : t < x ↔ t < y := by rw [← not_le, ← not_le, hxy t hmem1]
            have h2 : x ≤ t + ε ↔ y ≤ t + ε := hxy (t + ε) hmem2
            simp [h1, h2]
  -- Show `densityMoment A (f ε)` converges as `ε → 0⁺`:
  -- as `ε → 0⁺`:
  have hlim : Tendsto (fun ε : ℝ => densityMoment A (f ε)) (𝓝[>] 0)
      (𝓝 (lam • densityMoment A (fun _ => 1) + ∑ t ∈ Z, α t • shiftedCurve A hA t)) := by
    rw [tendsto_pi_nhds]
    intro a
    -- Evaluate `densityMoment A (g ε t) a` for `ε ∈ (0, δ)` and take the limit as `ε → 0⁺`:
    have hg_lim : ∀ t ∈ Z, Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..1, x ^ a.val * g ε t x) (𝓝[>] 0)
        (𝓝 (α t * shiftedCurve A hA t a)) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            (∫ x in (0 : ℝ)..1, x ^ a.val * g ε 0 x) =
              α 0 * (((b : ℝ) + 1) / ((a.val : ℝ) + 1)) * ε ^ (a.val - b) := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε (hε0 : 0 < ε) (hεδ : ε < δ)
          have hε1 : ε ≤ 1 := (hεδ.trans hδ_lt1).le
          have hpull : (∫ x in (0 : ℝ)..1, x ^ a.val * g ε 0 x) =
              (α 0 * ((b : ℝ) + 1) / ε ^ (b + 1)) *
                ∫ x in (0 : ℝ)..1, x ^ a.val * (if x ≤ ε then (1 : ℝ) else 0) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ => ?_
            dsimp only [g]; by_cases hx : x ≤ ε <;> simp [hx]; ring
          rw [hpull, integral_indicator_Iic a.val hε0.le hε1]
          have hle : b ≤ a.val := A.min'_le a.val a.property
          have hexp : a.val + 1 = (a.val - b) + (b + 1) := by omega
          rw [hexp, pow_add]
          have hεne : ε ^ (b + 1) ≠ 0 := pow_ne_zero _ hε0.ne'
          have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hεne, ha1]; ring
        refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
        by_cases hab : a.val = b
        · have hsub0 : a.val - b = 0 := by omega
          have htarget : α 0 * shiftedCurve A hA 0 a =
              α 0 * (((b : ℝ) + 1) / ((a.val : ℝ) + 1)) * (0 : ℝ) ^ (a.val - b) := by
            simp only [shiftedCurve, hab]
            have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
            rw [div_self hb1, mul_one]
          rw [htarget]
          simp [hsub0]
        · have hsub_pos : 0 < a.val - b := by
            have := A.min'_le a.val a.property; omega
          have htarget : α 0 * shiftedCurve A hA 0 a =
              α 0 * (((b : ℝ) + 1) / ((a.val : ℝ) + 1)) * (0 : ℝ) ^ (a.val - b) := by
            simp [shiftedCurve, b, zero_pow hsub_pos.ne']
          rw [htarget]
          exact ((continuous_pow (a.val - b)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).const_mul _
      · by_cases ht1 : t = 1
        · subst ht1
          have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (∫ x in (0 : ℝ)..1, x ^ a.val * g ε 1 x) =
                α 1 * (∑ j ∈ Finset.range (a.val + 1), (1 - ε) ^ j) / ((a.val : ℝ) + 1) := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε (hε0 : 0 < ε) (hεδ : ε < δ)
            have hε1 : ε < 1 := hεδ.trans hδ_lt1
            have hpull : (∫ x in (0 : ℝ)..1, x ^ a.val * g ε 1 x) =
                (α 1 / ε) *
                  ∫ x in (0 : ℝ)..1, x ^ a.val * (if 1 - ε < x then (1 : ℝ) else 0) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun x _ => ?_
              dsimp only [g]; by_cases hx : 1 - ε < x <;> simp [hx]; ring
            rw [hpull, integral_indicator_Ioi a.val (by linarith) (by linarith)]
            have hgeom : (1 - (1 - ε)) * ∑ j ∈ Finset.range (a.val + 1), (1 - ε) ^ j =
                1 - (1 - ε) ^ (a.val + 1) := by
              have := geom_sum_mul (1 - ε) (a.val + 1); linarith
            have h1sub : 1 - (1 - ε) = ε := by ring
            rw [h1sub] at hgeom
            have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
            rw [← hgeom]; field_simp [hε0.ne', ha1]
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have hcont : Continuous (fun ε : ℝ =>
              α 1 * (∑ j ∈ Finset.range (a.val + 1), (1 - ε) ^ j) / ((a.val : ℝ) + 1)) := by
            fun_prop
          have hval : α 1 * (∑ j ∈ Finset.range (a.val + 1), (1 - (0 : ℝ)) ^ j) /
              ((a.val : ℝ) + 1) = α 1 * shiftedCurve A hA 1 a := by
            simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one, shiftedCurve, Nat.cast_add, Nat.cast_one]
            have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
            field_simp [ha1]
          rw [← hval]
          exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · have htint : t ∈ Zint := Finset.mem_filter.mpr
            ⟨ht, lt_of_le_of_ne (hZ_sub ht).1 (Ne.symm ht0),
              lt_of_le_of_ne (hZ_sub ht).2 ht1⟩
          have htpos : 0 < t := (Finset.mem_filter.mp htint).2.1
          have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (∫ x in (0 : ℝ)..1, x ^ a.val * g ε t x) =
                (α t / t ^ b) *
                  (∑ j ∈ Finset.range (a.val + 1), (t + ε) ^ j * t ^ (a.val - j)) /
                  ((a.val : ℝ) + 1) := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε (hε0 : 0 < ε) (hεδ : ε < δ)
            have hte1 : t + ε < 1 := by linarith [hδ_int t htint]
            have hint_sub : (∫ x in (0 : ℝ)..1, x ^ a.val *
                (if t < x ∧ x ≤ t + ε then (1 : ℝ) else 0)) =
                ((t + ε) ^ (a.val + 1) - t ^ (a.val + 1)) / ((a.val : ℝ) + 1) := by
              have hsub_eq : ∀ x : ℝ, (if t < x ∧ x ≤ t + ε then (1 : ℝ) else 0) =
                  (if x ≤ t + ε then (1 : ℝ) else 0) - (if x ≤ t then (1 : ℝ) else 0) := by
                intro x
                by_cases h1 : x ≤ t
                · have h2 : x ≤ t + ε := by linarith
                  simp [h1, h2]
                · by_cases h2 : x ≤ t + ε <;> simp [h1, h2, lt_of_not_ge h1]
              have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  (if x ≤ t + ε then (1 : ℝ) else 0)) volume 0 1 := by
                refine IntervalIntegrable.trans (b := t + ε) ?_ ?_
                · exact ((continuous_pow a.val).intervalIntegrable 0 _).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le (by linarith)] at hx; simp [hx.2])
                · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le hte1.le] at hx; simp [not_le.mpr hx.1])
              have h2 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                  (if x ≤ t then (1 : ℝ) else 0)) volume 0 1 := by
                refine IntervalIntegrable.trans (b := t) ?_ ?_
                · exact ((continuous_pow a.val).intervalIntegrable 0 _).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le htpos.le] at hx; simp [hx.2])
                · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                    (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                      rw [Set.uIoc_of_le (hZ_sub ht).2] at hx; simp [not_le.mpr hx.1])
              have hcongr : (∫ x in (0 : ℝ)..1, x ^ a.val *
                  (if t < x ∧ x ≤ t + ε then (1 : ℝ) else 0)) =
                  (∫ x in (0 : ℝ)..1, x ^ a.val * (if x ≤ t + ε then (1 : ℝ) else 0)) -
                  (∫ x in (0 : ℝ)..1, x ^ a.val * (if x ≤ t then (1 : ℝ) else 0)) := by
                rw [← intervalIntegral.integral_sub h1 h2]
                refine intervalIntegral.integral_congr fun x _ => by rw [hsub_eq x]; ring
              rw [hcongr, integral_indicator_Iic a.val (by linarith) hte1.le,
                integral_indicator_Iic a.val htpos.le (hZ_sub ht).2]
              ring
            have hpull : (∫ x in (0 : ℝ)..1, x ^ a.val * g ε t x) =
                (α t / (t ^ b * ε)) *
                  ∫ x in (0 : ℝ)..1, x ^ a.val * (if t < x ∧ x ≤ t + ε then (1 : ℝ) else 0) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun x _ => ?_
              dsimp only [g]
              rw [ite_eq_right ht0, ite_eq_right ht1]
              by_cases hx : t < x ∧ x ≤ t + ε <;> simp [hx]; ring
            rw [hpull, hint_sub]
            have hgeom : (∑ j ∈ Finset.range (a.val + 1), (t + ε) ^ j * t ^ (a.val - j)) *
                ((t + ε) - t) = (t + ε) ^ (a.val + 1) - t ^ (a.val + 1) := by
              have h := geom_sum₂_mul (t + ε) t (a.val + 1)
              simpa [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] using h
            have hsub_t : (t + ε) - t = ε := by ring
            rw [hsub_t] at hgeom
            have htne : t ^ b ≠ 0 := pow_ne_zero _ htpos.ne'
            have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
            rw [← hgeom]; field_simp [htne, hε0.ne', ha1]
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have hcont : Continuous (fun ε : ℝ =>
              (α t / t ^ b) *
                (∑ j ∈ Finset.range (a.val + 1), (t + ε) ^ j * t ^ (a.val - j)) /
                ((a.val : ℝ) + 1)) := by
            fun_prop
          have hval : (α t / t ^ b) *
              (∑ j ∈ Finset.range (a.val + 1), (t + (0 : ℝ)) ^ j * t ^ (a.val - j)) /
              ((a.val : ℝ) + 1) = α t * shiftedCurve A hA t a := by
            have hsum : ∑ j ∈ Finset.range (a.val + 1), (t + (0 : ℝ)) ^ j * t ^ (a.val - j) =
                ((a.val : ℝ) + 1) * t ^ a.val := by
              have hterm : ∀ j ∈ Finset.range (a.val + 1),
                  (t + (0 : ℝ)) ^ j * t ^ (a.val - j) = t ^ a.val := fun j hj => by
                have hjle : j ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [add_zero, ← pow_add, Nat.add_sub_cancel' hjle]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
            rw [hsum]
            have hle : b ≤ a.val := A.min'_le a.val a.property
            have hexp : a.val = (a.val - b) + b := by omega
            have htne : t ^ b ≠ 0 := pow_ne_zero _ htpos.ne'
            have ha1 : (a.val : ℝ) + 1 ≠ 0 := by positivity
            simp only [shiftedCurve, b]
            conv_lhs => rw [hexp, pow_add]
            field_simp [htne, ha1]; ring
          rw [← hval]
          exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    -- Now combine `lam` and `∑ t ∈ Z, g ε t` inside `densityMoment A (f ε) a`:
    have hf_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        densityMoment A (f ε) a =
          lam * densityMoment A (fun _ => 1) a +
            ∑ t ∈ Z, ∫ x in (0 : ℝ)..1, x ^ a.val * g ε t x := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε (hε0 : 0 < ε) (hεδ : ε < δ)
      have hε1 : ε < 1 := hεδ.trans hδ_lt1
      have hg_int : ∀ t ∈ Z,
          IntervalIntegrable (fun x : ℝ => x ^ a.val * g ε t x) volume 0 1 := by
        intro t ht
        dsimp only [g]
        split_ifs with ht0 ht1
        · have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
              (if x ≤ ε then (1 : ℝ) else 0)) volume 0 1 := by
            refine IntervalIntegrable.trans (b := ε) ?_ ?_
            · exact ((continuous_pow a.val).intervalIntegrable 0 _).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le hε0.le] at hx; simp [hx.2])
            · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le hε1.le] at hx; simp [not_le.mpr hx.1])
          have h2 := h1.const_mul (α 0 * ((b : ℝ) + 1) / ε ^ (b + 1))
          convert h2 using 1; ext x; by_cases hx : x ≤ ε <;> simp [hx]; ring
        · have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
              (if 1 - ε < x then (1 : ℝ) else 0)) volume 0 1 := by
            refine IntervalIntegrable.trans (b := 1 - ε) ?_ ?_
            · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le (by linarith)] at hx; simp [not_lt.mpr hx.2])
            · exact ((continuous_pow a.val).intervalIntegrable _ 1).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le (by linarith)] at hx; simp [hx.1])
          have h2 := h1.const_mul (α 1 / ε)
          convert h2 using 1; ext x; by_cases hx : 1 - ε < x <;> simp [hx]; ring
        · have htint : t ∈ Zint := Finset.mem_filter.mpr
            ⟨ht, lt_of_le_of_ne (hZ_sub ht).1 (Ne.symm ht0),
              lt_of_le_of_ne (hZ_sub ht).2 ht1⟩
          have hte1 : t + ε < 1 := by linarith [hδ_int t htint]
          have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
              (if t < x ∧ x ≤ t + ε then (1 : ℝ) else 0)) volume 0 1 := by
            refine IntervalIntegrable.trans (b := t) ?_
              (IntervalIntegrable.trans (b := t + ε) ?_ ?_)
            · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le (hZ_sub ht).1] at hx; simp [not_lt.mpr hx.2])
            · exact ((continuous_pow a.val).intervalIntegrable t (t + ε)).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le (by linarith)] at hx; simp [hx.1, hx.2])
            · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                  rw [Set.uIoc_of_le hte1.le] at hx; simp [not_le.mpr hx.1])
          have h2 := h1.const_mul (α t / (t ^ b * ε))
          convert h2 using 1; ext x; by_cases hx : t < x ∧ x ≤ t + ε <;> simp [hx]; ring
      unfold densityMoment
      simp only [f, mul_add, Finset.mul_sum]
      have hconst_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * lam) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hsum_int : IntervalIntegrable
          (fun x : ℝ => ∑ t ∈ Z, x ^ a.val * g ε t x) volume 0 1 := by
        convert IntervalIntegrable.sum _ hg_int using 1; ext x; simp [Finset.sum_apply]
      rw [intervalIntegral.integral_add hconst_int hsum_int,
        intervalIntegral.integral_finsetSum hg_int]
      congr 1
      rw [intervalIntegral.integral_mul_const, mul_comm]
      simp [mul_one]
    refine Tendsto.congr' (hf_eq.mono fun _ h => h.symm) ?_
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact tendsto_const_nhds.add (tendsto_finsetSum Z hg_lim)
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ_pos)] with ε (hε0 : 0 < ε) (hεδ : ε < δ)
  exact subset_closure ⟨f ε, hf_mem ε hε0 hεδ, rfl⟩

/-- The nonnegative step densities with at most `k` breakpoints fill the whole sparse moment
cone up to closure exactly for `k ≥ |A| - 1` (Theorem 1.5 and Corollary 1.12). -/
public theorem stepMoments_eq_momentCone_iff (A : Finset ℕ) (k : ℕ) :
    stepMoments A k = momentCone A ↔ A.card - 1 ≤ k := by
  by_cases hcard1 : A.card ≤ 1
  · have hle : A.card - 1 ≤ k := by omega
    simp [stepMoments_eq_of_card_le_one A k hcard1, hle]
  have hcard2 : 2 ≤ A.card := by omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let a₀ : A := ⟨A.min' hA, A.min'_mem hA⟩
  let b := A.min' hA
  constructor
  · -- `stepMoments A k = momentCone A → A.card - 1 ≤ k`:
    intro heq
    by_contra hlt; push Not at hlt
    -- Construct `S ⊆ (0, 1]` of index `A.card - 1` (using `m = (A.card - 1) / 2` interior points
    -- plus `1` if `A.card - 1` is odd):
    let m := (A.card - 1) / 2
    let Sint : Finset ℝ := (Finset.range m).image fun j : ℕ => ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let S : Finset ℝ := if (A.card - 1) % 2 = 1 then insert 1 Sint else Sint
    have hSint_inj : ∀ j₁ j₂ : ℕ, ((j₁ : ℝ) + 1) / ((m : ℝ) + 1) =
        ((j₂ : ℝ) + 1) / ((m : ℝ) + 1) → j₁ = j₂ := by
      intro j₁ j₂ h
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : (j₁ : ℝ) + 1 = (j₂ : ℝ) + 1 := (div_left_inj₀ hmpos.ne').mp h
      exact_mod_cast (by linarith : (j₁ : ℝ) = j₂)
    have hSint_card : Sint.card = m := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => hSint_inj j₁ j₂ h), Finset.card_range]
    have hSint_Ioo : ∀ t ∈ Sint, 0 < t ∧ t < 1 := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hjlt : j < m := Finset.mem_range.mp hj
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine ⟨by positivity, (div_lt_one hmpos).mpr (by exact_mod_cast (by omega : j + 1 < m + 1))⟩
    have h1_not_Sint : (1 : ℝ) ∉ Sint := fun h => (hSint_Ioo 1 h).2.ne rfl
    have h0_not_S : (0 : ℝ) ∉ S := by
      dsimp only [S]; split_ifs
      · rintro h
        rcases Finset.mem_insert.mp h with h | h
        · norm_num at h
        · exact (hSint_Ioo 0 h).1.ne rfl
      · intro h; exact (hSint_Ioo 0 h).1.ne rfl
    have hS_sub : (S : Set ℝ) ⊆ Icc 0 1 := by
      intro t ht
      dsimp only [S] at ht; split_ifs at ht
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨(hSint_Ioo t ht).1.le, (hSint_Ioo t ht).2.le⟩
      · exact ⟨(hSint_Ioo t ht).1.le, (hSint_Ioo t ht).2.le⟩
    have hS_filt : S.filter (fun t => 0 < t ∧ t < 1) = Sint := by
      ext t
      simp only [Finset.mem_filter]
      dsimp only [S]; split_ifs
      · constructor
        · rintro ⟨ht, h0, h1⟩
          rcases Finset.mem_insert.mp ht with rfl | ht
          · linarith
          · exact ht
        · intro ht; exact ⟨Finset.mem_insert_of_mem ht, hSint_Ioo t ht⟩
      · exact ⟨fun h => h.1, fun h => ⟨h, hSint_Ioo t h⟩⟩
    have h1_mem_S : (1 : ℝ) ∈ S ↔ (A.card - 1) % 2 = 1 := by
      dsimp only [S]; split_ifs with hmod
      · simp [hmod]
      · simp [hmod, h1_not_Sint]
    have hS_idx : 2 * (S.filter (fun t => 0 < t ∧ t < 1)).card +
        (if (0 : ℝ) ∈ S then 1 else 0) + (if (1 : ℝ) ∈ S then 1 else 0) = A.card - 1 := by
      rw [hS_filt, hSint_card, ite_eq_right h0_not_S]
      by_cases hmod : (A.card - 1) % 2 = 1
      · rw [ite_eq_left (h1_mem_S.mpr hmod)]; omega
      · rw [ite_eq_right (fun h => hmod (h1_mem_S.mp h))]; omega
    -- Get a nonzero `c : A → ℝ` with `p = shiftedPoly A hA c ≥ 0` on `[0, 1]` and exact zeros `S`:
    let L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ := {
      toFun := fun c => shiftedPoly A hA c
      map_add' := fun c₁ c₂ => by
        simp [shiftedPoly, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext n
        simp only [shiftedPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, coeff_finset_sum,
          Polynomial.coeff_monomial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> ring }
    have hL_apply : ∀ c : A → ℝ, L c = shiftedPoly A hA c := fun _ => rfl
    have hL_inj : ∀ c : A → ℝ, c ≠ 0 → L c ≠ 0 := fun c hc =>
      shiftedPoly_ne_zero A hA hc
    have hL_bound : ∀ c : A → ℝ, c ≠ 0 →
        (if (L c).eval 0 = 0 then 1 else 0) +
          ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1 := by
      intro c hc
      rw [hL_apply]
      have h := shiftedPoly_root_index_le A hA hc (insert 0 (shiftedPoly A hA c).roots.toFinset)
      have hfilt : (insert (0 : ℝ) (shiftedPoly A hA c).roots.toFinset).filter (0 < ·) =
          (shiftedPoly A hA c).roots.toFinset.filter (0 < ·) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hpos⟩
          · linarith
          · exact ⟨hr, hpos⟩
        · rintro ⟨hr, hpos⟩; exact ⟨Or.inr hr, hpos⟩
      rw [hfilt] at h
      simp only [Finset.mem_insert_self, true_and, Polynomial.IsRoot.def] at h
      omega
    obtain ⟨c, hc_ne, hp_nn, hp_zeros⟩ :=
      exists_nonneg_poly_with_exact_zeros hA L hL_inj hL_bound hS_idx
    let p := shiftedPoly A hA c
    -- Define `v = ∑ t ∈ S, shiftedCurve A hA t ∈ momentCone A = stepMoments A k`:
    let v : A → ℝ := ∑ t ∈ S, shiftedCurve A hA t
    have hv_mem : v ∈ stepMoments A k := by
      rw [heq, ← coe_momentPointedCone]
      exact (momentPointedCone A).sum_mem fun t ht => shiftedCurve_mem_momentCone A hA (hS_sub ht)
    have hcv : ∑ a : A, c a * v a = 0 := by
      have h1 : ∑ a : A, c a * v a = ∑ t ∈ S, ∑ a : A, c a * shiftedCurve A hA t a := by
        simp only [v, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [h1]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [← shiftedPoly_eval_eq_sum]
      exact (hp_zeros t (hS_sub ht)).mpr ht
    -- Extract a sequence `f_n ∈ stepDensities k` with `densityMoment A (f_n) → v`:
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hv_mem
    choose f_seq hf_mem hf_eq using hu_mem
    -- Decompose each `f_n` into `k + 1` cells `(x_n i, x_n (i+1)]` with cell masses
    -- `m_n i = c_n i * ∫_{x_n i}^{x_n (i+1)} t^b dt`:
    have hdecomp_all : ∀ n : ℕ, ∃ (x : Fin (k + 2) → ℝ) (h : Fin (k + 1) → ℝ),
        Monotone x ∧ x 0 = 0 ∧ x (Fin.last (k + 1)) = 1 ∧ (∀ i, 0 ≤ h i) ∧
        ∀ a : A, u_seq n a =
          ∑ i : Fin (k + 1), h i * ∫ t in (x i.castSucc)..(x i.succ), t ^ a.val := by
      intro n
      obtain ⟨x, h, hm, h0, h1, hnn, _, hd⟩ := stepDensities_cell_decomp (hf_mem n)
      exact ⟨x, h, hm, h0, h1, hnn, fun a => by rw [← hf_eq n]; exact hd a.val⟩
    choose x_seq h_seq hx_mono hx0 hx1 hh_nn hu_decomp using hdecomp_all
    let mass : ℕ → Fin (k + 1) → ℝ := fun n i =>
      h_seq n i * ∫ t in (x_seq n i.castSucc)..(x_seq n i.succ), t ^ b
    have hmass_nn : ∀ n i, 0 ≤ mass n i := fun n i =>
      mul_nonneg (hh_nn n i) (intervalIntegral.integral_nonneg (hx_mono n (Fin.castSucc_le_succ i))
        fun t ht => pow_nonneg ((hx0 n ▸ hx_mono n (Fin.zero_le i.castSucc)).trans ht.1) _)
    have hmass_sum : ∀ n, ∑ i : Fin (k + 1), mass n i = u_seq n a₀ := fun n =>
      (hu_decomp n a₀).symm
    -- Bound `mass n i ≤ M` uniformly since `u_seq n a₀ → v a₀`:
    have hu0_lim : Tendsto (fun n => u_seq n a₀) atTop (𝓝 (v a₀)) :=
      (continuous_apply a₀).continuousAt.tendsto.comp hu_lim
    obtain ⟨M, hM⟩ := hu0_lim.isBoundedUnder_le
    -- Better: extract explicit upper bound `B ≥ 0` on `u_seq n a₀`:
    obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, u_seq n a₀ ≤ B := by
      rw [Metric.tendsto_atTop] at hu0_lim
      obtain ⟨N₀, hN₀⟩ := hu0_lim 1 zero_lt_one
      let B₀ := max (v a₀ + 1) (Finset.sup' (Finset.range (N₀ + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun n => u_seq n a₀)
      refine ⟨max 0 B₀, le_max_left _ _, fun n => ?_⟩
      by_cases hn : n < N₀ + 1
      · exact (Finset.le_sup' (f := fun n => u_seq n a₀) (Finset.mem_range.mpr hn)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · have hdist := hN₀ n (by omega)
        rw [Real.dist_eq, abs_lt] at hdist
        exact (by linarith : u_seq n a₀ ≤ v a₀ + 1).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    -- Extract a convergent subsequence of `(x_seq n, mass n)` by compactness:
    let K : Set ((Fin (k + 2) → ℝ) × (Fin (k + 1) → ℝ)) :=
      (Set.univ.pi fun _ => Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ => Icc (0 : ℝ) B)
    have hK_comp : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hK_mem : ∀ n, (x_seq n, mass n) ∈ K := fun n =>
      ⟨fun i _ => ⟨hx0 n ▸ hx_mono n (Fin.zero_le i), hx1 n ▸ hx_mono n (Fin.le_last i)⟩,
       fun i _ => ⟨hmass_nn n i, (Finset.single_le_sum (fun j _ => hmass_nn n j)
         (Finset.mem_univ i)).trans ((hmass_sum n).le.trans (hB.2 n))⟩⟩
    obtain ⟨⟨x, μ⟩, hK_lim, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hK_mem
    have hx_lim : ∀ i, Tendsto (fun n => x_seq (φ n) i) atTop (𝓝 (x i)) := fun i =>
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    have hμ_lim : ∀ i, Tendsto (fun n => mass (φ n) i) atTop (𝓝 (μ i)) := fun i =>
      (continuous_apply i).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hφ_lim)
    have hx_mono' : Monotone x := fun i j hij =>
      le_of_tendsto_of_tendsto (hx_lim i) (hx_lim j)
        (Filter.Eventually.of_forall fun n => hx_mono (φ n) hij)
    have hx0' : x 0 = 0 := tendsto_nhds_unique (hx_lim 0)
      (by simp [hx0])
    have hx1' : x (Fin.last (k + 1)) = 1 := tendsto_nhds_unique (hx_lim (Fin.last (k + 1)))
      (by simp [hx1])
    have hμ_nn' : ∀ i, 0 ≤ μ i := fun i => (hK_lim.2 i (Set.mem_univ i)).1
    -- For every non-collapsed cell (`x i.castSucc < x i.succ`), `μ i = 0`!
    have hμ_noncoll : ∀ i : Fin (k + 1), x i.castSucc < x i.succ → μ i = 0 := by
      intro i hlt
      -- On `[x i.castSucc, x i.succ]`, `t^b * p(t)` has strictly positive integral `I_i > 0`:
      have hpos_int : 0 < ∫ t in (x i.castSucc)..(x i.succ), t ^ b * p.eval t := by
        -- Pick a point `t₀ ∈ (x i.castSucc, x i.succ) \ S`:
        have hIoo_inf : (Ioo (x i.castSucc) (x i.succ)).Infinite := Set.Ioo_infinite hlt
        obtain ⟨t₀, ht₀_mem, ht₀_notS⟩ := (hIoo_inf.sdiff S.finite_toSet).nonempty
        have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨(hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)).trans ht₀_mem.1.le,
           ht₀_mem.2.le.trans (hx1' ▸ hx_mono' (Fin.le_last i.succ))⟩
        have ht₀_pos : 0 < t₀ ^ b * p.eval t₀ := by
          have hp_pos : 0 < p.eval t₀ :=
            lt_of_le_of_ne (hp_nn t₀ ht₀_Icc)
              (Ne.symm fun h => ht₀_notS ((hp_zeros t₀ ht₀_Icc).mp h))
          exact mul_pos (pow_pos ((hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)).trans_lt ht₀_mem.1) _)
            hp_pos
        have hcont : Continuous (fun t : ℝ => t ^ b * p.eval t) :=
          (continuous_pow b).mul p.continuous
        have hnn_int : ∀ t ∈ Ioc (x i.castSucc) (x i.succ), 0 ≤ t ^ b * p.eval t := fun t ht =>
          mul_nonneg (pow_nonneg ((hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)).trans ht.1.le) _)
            (hp_nn t ⟨(hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)).trans ht.1.le,
              ht.2.trans (hx1' ▸ hx_mono' (Fin.le_last i.succ))⟩)
        exact intervalIntegral.integral_pos hlt hcont.continuousOn hnn_int
          ⟨t₀, ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩, ht₀_pos⟩
      have hpos_b : 0 < ∫ t in (x i.castSucc)..(x i.succ), t ^ b :=
        intervalIntegral.integral_pos hlt (continuous_pow b).continuousOn
          (fun t ht => pow_nonneg ((hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)).trans ht.1.le) _)
          ⟨(x i.castSucc + x i.succ) / 2, ⟨by linarith, by linarith⟩,
            pow_pos (by linarith [hx0' ▸ hx_mono' (Fin.zero_le i.castSucc)]) _⟩
      -- Lower-bound `∑ a, c a * u_seq (φ n) a` by the `i`-th cell integral:
      have hterm_le : ∀ n, h_seq (φ n) i *
          (∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b * p.eval t) ≤
          ∑ a : A, c a * u_seq (φ n) a := by
        intro n
        have hsum_eq : ∑ a : A, c a * u_seq (φ n) a =
            ∑ j : Fin (k + 1), h_seq (φ n) j *
              ∫ t in (x_seq (φ n) j.castSucc)..(x_seq (φ n) j.succ), t ^ b * p.eval t := by
          simp_rw [hu_decomp (φ n), Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hpull : (∑ a : A, c a * (h_seq (φ n) j *
              ∫ t in (x_seq (φ n) j.castSucc)..(x_seq (φ n) j.succ), t ^ a.val)) =
              h_seq (φ n) j * ∑ a : A,
                ∫ t in (x_seq (φ n) j.castSucc)..(x_seq (φ n) j.succ), c a * t ^ a.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [intervalIntegral.integral_const_mul]; ring
          rw [hpull, ← intervalIntegral.integral_finsetSum (fun a _ =>
            Continuous.intervalIntegrable (by fun_prop) _ _)]
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [shiftedPoly_eval_eq_sum A hA c t, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hle : b ≤ a.val := A.min'_le a.val a.property
          simp only [shiftedCurve, b]
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]
        rw [hsum_eq]
        refine Finset.single_le_sum (f := fun j : Fin (k + 1) =>
            h_seq (φ n) j * ∫ t in (x_seq (φ n) j.castSucc)..(x_seq (φ n) j.succ),
              t ^ b * p.eval t)
          (fun j _ => mul_nonneg (hh_nn (φ n) j) ?_) (Finset.mem_univ i)
        refine intervalIntegral.integral_nonneg
          (hx_mono (φ n) (Fin.castSucc_le_succ j)) fun t ht => ?_
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
          ⟨(hx0 (φ n) ▸ hx_mono (φ n) (Fin.zero_le j.castSucc)).trans ht.1,
           ht.2.trans (hx1 (φ n) ▸ hx_mono (φ n) (Fin.le_last j.succ))⟩
        exact mul_nonneg (pow_nonneg ht_Icc.1 _) (hp_nn t ht_Icc)
      -- Since `∫_{x_n i}^{x_n (i+1)} t^b dt → ∫_{x i}^{x (i+1)} t^b dt > 0` and
      -- `∫_{x_n i}^{x_n (i+1)} t^b p(t) dt → ∫_{x i}^{x (i+1)} t^b p(t) dt > 0`,
      -- `μ i * (I_i / I_b) ≤ 0` forces `μ i = 0`:
      have hIb_lim : Tendsto (fun n => ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b)
          atTop (𝓝 (∫ t in (x i.castSucc)..(x i.succ), t ^ b)) := by
        simp_rw [integral_pow]
        exact (((hx_lim i.succ).pow _).sub ((hx_lim i.castSucc).pow _)).div_const _
      have hIp_lim : Tendsto (fun n =>
          ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b * p.eval t)
          atTop (𝓝 (∫ t in (x i.castSucc)..(x i.succ), t ^ b * p.eval t)) := by
        have hcont_fn : Continuous (fun t : ℝ => t ^ b * p.eval t) :=
          (continuous_pow b).mul p.continuous
        have hcont_int : Continuous (fun q : ℝ × ℝ => ∫ t in q.1..q.2, t ^ b * p.eval t) := by
          have h1 : Continuous (fun y : ℝ => ∫ t in (0 : ℝ)..y, t ^ b * p.eval t) :=
            intervalIntegral.continuous_primitive (fun y₁ y₂ => hcont_fn.intervalIntegrable y₁ y₂) 0
          have heq : (fun q : ℝ × ℝ => ∫ t in q.1..q.2, t ^ b * p.eval t) =
              fun q => (∫ t in (0 : ℝ)..q.2, t ^ b * p.eval t) -
                (∫ t in (0 : ℝ)..q.1, t ^ b * p.eval t) := by
            ext ⟨q1, q2⟩
            have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hcont_fn.intervalIntegrable 0 q1) (hcont_fn.intervalIntegrable q1 q2)
            linarith
          rw [heq]
          exact (h1.comp continuous_snd).sub (h1.comp continuous_fst)
        exact hcont_int.continuousAt.tendsto.comp ((hx_lim i.castSucc).prodMk_nhds (hx_lim i.succ))
      have hcu_lim : Tendsto (fun n => ∑ a : A, c a * u_seq (φ n) a) atTop (𝓝 0) := by
        rw [← hcv]
        exact tendsto_finsetSum _ fun a _ =>
          ((continuous_apply a).continuousAt.tendsto.comp
            (hu_lim.comp hφ_mono.tendsto_atTop)).const_mul _
      have hprod_lim : Tendsto (fun n => h_seq (φ n) i *
          ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b * p.eval t) atTop
          (𝓝 (μ i / (∫ t in (x i.castSucc)..(x i.succ), t ^ b) *
            ∫ t in (x i.castSucc)..(x i.succ), t ^ b * p.eval t)) := by
        have hev : ∀ᶠ n in atTop,
            h_seq (φ n) i *
              (∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b * p.eval t) =
            mass (φ n) i / (∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b) *
              (∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ b * p.eval t) := by
          filter_upwards [hIb_lim.eventually (Ioi_mem_nhds hpos_b)] with n hn
          dsimp only [mass]
          rw [mul_div_cancel_right₀ _ hn.ne']
        exact Tendsto.congr' (hev.mono fun _ h => h.symm)
          (((hμ_lim i).div hIb_lim hpos_b.ne').mul hIp_lim)
      have hle0 : μ i / (∫ t in (x i.castSucc)..(x i.succ), t ^ b) *
          (∫ t in (x i.castSucc)..(x i.succ), t ^ b * p.eval t) ≤ 0 :=
        le_of_tendsto_of_tendsto hprod_lim hcu_lim (Filter.Eventually.of_forall hterm_le)
      have hμ_le0 : μ i ≤ 0 := by
        by_contra hpos; push Not at hpos
        have := mul_pos (div_pos hpos hpos_b) hpos_int
        linarith
      linarith [hμ_nn' i]
    -- Now show `v = ∑ i ∈ coll, μ i • shiftedCurve A hA (x i.castSucc)` where
    -- `coll = Finset.univ.filter (fun i : Fin (k + 1) => x i.castSucc = x i.succ)`!
    let coll : Finset (Fin (k + 1)) := Finset.univ.filter fun i => x i.castSucc = x i.succ
    have hv_eq_coll : v = ∑ i ∈ coll, μ i • shiftedCurve A hA (x i.castSucc) := by
      funext a
      have hterm_lim : ∀ i : Fin (k + 1),
          Tendsto (fun n => h_seq (φ n) i *
            ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ a.val) atTop
            (𝓝 (if x i.castSucc = x i.succ then
              μ i * shiftedCurve A hA (x i.castSucc) a else 0)) := by
        intro i
        have hle_a : b ≤ a.val := A.min'_le a.val a.property
        have hbound_n : ∀ n,
            mass (φ n) i * (x_seq (φ n) i.castSucc) ^ (a.val - b) ≤
              h_seq (φ n) i * ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ a.val ∧
            h_seq (φ n) i * ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ a.val ≤
              mass (φ n) i * (x_seq (φ n) i.succ) ^ (a.val - b) := by
          intro n
          have hle_x := hx_mono (φ n) (Fin.castSucc_le_succ i)
          have h0_le : 0 ≤ x_seq (φ n) i.castSucc := hx0 (φ n) ▸ hx_mono (φ n) (Fin.zero_le _)
          constructor
          · dsimp only [mass]
            rw [mul_assoc, ← intervalIntegral.integral_mul_const]
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on hle_x
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) (hh_nn (φ n) i)
            have hexp : a.val = b + (a.val - b) := by omega
            conv_rhs => rw [hexp, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0_le ht.1 _)
              (pow_nonneg (h0_le.trans ht.1) _)
          · dsimp only [mass]
            rw [mul_assoc, ← intervalIntegral.integral_mul_const]
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on hle_x
                (Continuous.intervalIntegrable (by fun_prop) _ _)
                (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) (hh_nn (φ n) i)
            have hexp : a.val = b + (a.val - b) := by omega
            conv_lhs => rw [hexp, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0_le.trans ht.1) ht.2 _)
              (pow_nonneg (h0_le.trans ht.1) _)
        by_cases hcoll : x i.castSucc = x i.succ
        · rw [ite_eq_left hcoll]
          dsimp only [shiftedCurve, b]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            ((hμ_lim i).mul ((hx_lim i.castSucc).pow (a.val - b)))
            (by simpa [hcoll] using (hμ_lim i).mul ((hx_lim i.succ).pow (a.val - b)))
            (fun n => (hbound_n n).1) (fun n => (hbound_n n).2)
        · rw [ite_eq_right hcoll]
          have hlt_i : x i.castSucc < x i.succ :=
            lt_of_le_of_ne (hx_mono' (Fin.castSucc_le_succ i)) hcoll
          have hμ0 : μ i = 0 := hμ_noncoll i hlt_i
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa [hμ0] using (hμ_lim i).mul ((hx_lim i.castSucc).pow (a.val - b)))
            (by simpa [hμ0] using (hμ_lim i).mul ((hx_lim i.succ).pow (a.val - b)))
            (fun n => (hbound_n n).1) (fun n => (hbound_n n).2)
      have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun i _ => hterm_lim i
      have hu_lim_a : Tendsto (fun n => u_seq (φ n) a) atTop (𝓝 (v a)) :=
        (continuous_apply a).continuousAt.tendsto.comp (hu_lim.comp hφ_mono.tendsto_atTop)
      have hsum_eq : (fun n => ∑ i : Fin (k + 1), h_seq (φ n) i *
          ∫ t in (x_seq (φ n) i.castSucc)..(x_seq (φ n) i.succ), t ^ a.val) =
          fun n => u_seq (φ n) a := funext fun n => (hu_decomp (φ n) a).symm
      rw [hsum_eq] at hsum_lim
      have heq_a := tendsto_nhds_unique hu_lim_a hsum_lim
      rw [heq_a, ← Finset.sum_filter]
      simp [coll, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    -- Every `i ∈ coll` with `μ i > 0` must have `x i.castSucc ∈ S` (since `⟨c, v⟩ = 0`):
    have hcoll_in_S : ∀ i ∈ coll, 0 < μ i → x i.castSucc ∈ S := by
      intro i hi hμpos
      have hsum0 : ∑ j ∈ coll, μ j * p.eval (x j.castSucc) = 0 := by
        have h1 : ∑ a : A, c a * v a = ∑ j ∈ coll, μ j * p.eval (x j.castSucc) := by
          rw [hv_eq_coll]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [shiftedPoly_eval_eq_sum A hA c (x j.castSucc), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        linarith
      have hterm0 : μ i * p.eval (x i.castSucc) = 0 := by
        have hnn : ∀ j ∈ coll, 0 ≤ μ j * p.eval (x j.castSucc) := fun j _ =>
          mul_nonneg (hμ_nn' j) (hp_nn _ (hK_lim.1 _ (Set.mem_univ _)))
        have hle := Finset.single_le_sum hnn hi
        linarith [hnn i hi]
      have hp0 : p.eval (x i.castSucc) = 0 := (mul_eq_zero.mp hterm0).resolve_left hμpos.ne'
      exact (hp_zeros _ (hK_lim.1 _ (Set.mem_univ _))).mp hp0
    -- By linear independence of `{shiftedCurve A hA t : t ∈ S}`, EVERY `t ∈ S` must equal
    -- `x i.castSucc` for some `i ∈ coll`!
    have hS_le_card : S.card ≤ A.card := by
      have h1 : S.card ≤ Sint.card + 1 := by
        dsimp only [S]; split_ifs
        · exact (Finset.card_insert_le 1 Sint)
        · omega
      omega
    have hS_hit : ∀ t ∈ S, ∃ i ∈ coll, x i.castSucc = t := by
      intro t ht
      by_contra hmiss; push Not at hmiss
      -- Write `v = ∑ s ∈ S \ {t}, β s • shiftedCurve A hA s`, contradicting `v = ∑ s ∈ S, 1 • ...`:
      let β : ℝ → ℝ := fun s => ∑ i ∈ coll.filter (fun i => x i.castSucc = s), μ i
      have hv_S : v = ∑ s ∈ S, β s • shiftedCurve A hA s := by
        rw [hv_eq_coll]
        have hsplit : ∑ i ∈ coll, μ i • shiftedCurve A hA (x i.castSucc) =
            ∑ i ∈ coll.filter (fun i => 0 < μ i), μ i • shiftedCurve A hA (x i.castSucc) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
          have hle : μ i ≤ 0 := not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩))
          have h0 : μ i = 0 := le_antisymm hle (hμ_nn' i)
          simp [h0]
        rw [hsplit]
        have hmaps : ∀ i ∈ coll.filter (fun i => 0 < μ i), x i.castSucc ∈ S := fun i hi =>
          hcoll_in_S i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hfib : (coll.filter (fun i => 0 < μ i)).filter (fun i => x i.castSucc = s) ⊆
            coll.filter (fun i => x i.castSucc = s) := fun i hi => by
          simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
        have hsum_eq : ∑ i ∈ (coll.filter (fun i => 0 < μ i)).filter (fun i => x i.castSucc = s),
            μ i • shiftedCurve A hA (x i.castSucc) =
            ∑ i ∈ coll.filter (fun i => x i.castSucc = s), μ i • shiftedCurve A hA s := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
          refine Finset.sum_subset hfib fun i hi hnot => ?_
          have hi' := Finset.mem_filter.mp hi
          have hle : μ i ≤ 0 := not_lt.mp fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi'.1, h⟩, hi'.2⟩)
          have h0 : μ i = 0 := le_antisymm hle (hμ_nn' i)
          simp [h0]
        rw [hsum_eq, ← Finset.sum_smul]
      have hβt : β t = 0 := by
        dsimp only [β]
        have hempty : coll.filter (fun i => x i.castSucc = t) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact hmiss i
        rw [hempty, Finset.sum_empty]
      -- Linear independence on `S`:
      have hli := linearIndependent_shiftedCurve A hA S (fun s hs => (hS_sub hs).1) hS_le_card
      have hdiff0 : ∑ s : S, (1 - β s.val) • shiftedCurve A hA s.val = 0 := by
        simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib]
        rw [Finset.sum_coe_sort S (fun s => shiftedCurve A hA s),
          Finset.sum_coe_sort S (fun s => β s • shiftedCurve A hA s)]
        exact sub_eq_zero.mpr hv_S
      have hzero := (Fintype.linearIndependent_iff.mp hli) (fun s : S => 1 - β s.val) hdiff0
        ⟨t, ht⟩
      linarith
    -- Now count the interior cut indices `{1, ..., k}` used by `S`:
    let cuts_at (t : ℝ) : Finset (Fin k) :=
      Finset.univ.filter fun j : Fin k => x ⟨j.val + 1, by omega⟩ = t
    have hdisj_cuts : (S : Set ℝ).PairwiseDisjoint cuts_at := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    have hcard_int : ∀ t ∈ Sint, 2 ≤ (cuts_at t).card := by
      intro t ht
      have htS : t ∈ S := by
        dsimp only [S]; split_ifs
        · exact Finset.mem_insert_of_mem ht
        · exact ht
      obtain ⟨i, hi_coll, hxi⟩ := hS_hit t htS
      have hxi_succ : x i.succ = t := (Finset.mem_filter.mp hi_coll).2.symm.trans hxi
      have hi_pos : 0 < i.val := by
        by_contra h0
        have hi0 : i.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
        rw [hi0, hx0'] at hxi
        linarith [(hSint_Ioo t ht).1]
      have hi_lt : i.val < k := by
        by_contra hge
        have hilast : i.succ = Fin.last (k + 1) :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [hilast, hx1'] at hxi_succ
        linarith [(hSint_Ioo t ht).2]
      let j₁ : Fin k := ⟨i.val - 1, by omega⟩
      let j₂ : Fin k := ⟨i.val, by omega⟩
      have hj₁_mem : j₁ ∈ cuts_at t := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (⟨j₁.val + 1, by omega⟩ : Fin (k + 2)) = i.castSucc :=
          Fin.ext (by simp only [j₁, Fin.val_castSucc]; omega)
        rw [this, hxi]
      have hj₂_mem : j₂ ∈ cuts_at t := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (⟨j₂.val + 1, by omega⟩ : Fin (k + 2)) = i.succ :=
          Fin.ext (by simp only [j₂, Fin.val_succ])
        rw [this, hxi_succ]
      have hjne : j₁ ≠ j₂ := fun h => by
        have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
      have hpair : ({j₁, j₂} : Finset (Fin k)) ⊆ cuts_at t := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hj₁_mem
        · rw [Finset.mem_singleton.mp hj]; exact hj₂_mem
      calc 2 = ({j₁, j₂} : Finset (Fin k)).card := (Finset.card_pair hjne).symm
        _ ≤ (cuts_at t).card := Finset.card_le_card hpair
    have hcard_1 : (1 : ℝ) ∈ S → 1 ≤ (cuts_at 1).card := by
      intro h1S
      obtain ⟨i, hi_coll, hxi⟩ := hS_hit 1 h1S
      have hi_pos : 0 < i.val := by
        by_contra h0
        have hi0 : i.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
        rw [hi0, hx0'] at hxi
        norm_num at hxi
      let j₁ : Fin k := ⟨i.val - 1, by omega⟩
      have hj₁_mem : j₁ ∈ cuts_at 1 := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have : (⟨j₁.val + 1, by omega⟩ : Fin (k + 2)) = i.castSucc := Fin.ext (by dsimp [j₁]; omega)
        rw [this, hxi]
      exact Finset.card_pos.mpr ⟨j₁, hj₁_mem⟩
    have hsum_le_k : ∑ t ∈ S, (cuts_at t).card ≤ k := by
      calc ∑ t ∈ S, (cuts_at t).card = (S.biUnion cuts_at).card :=
            (Finset.card_biUnion hdisj_cuts).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := by simp
    have hidx_le_sum : A.card - 1 ≤ ∑ t ∈ S, (cuts_at t).card := by
      rw [← hS_idx, hS_filt, ite_eq_right h0_not_S, add_zero]
      by_cases h1S : (1 : ℝ) ∈ S
      · have hS_eq : S = insert 1 Sint := by
          dsimp only [S]; rw [ite_eq_left (h1_mem_S.mp h1S)]
        rw [ite_eq_left h1S, hS_eq, Finset.sum_insert h1_not_Sint]
        have h1 := hcard_1 h1S
        have h2 : 2 * Sint.card ≤ ∑ t ∈ Sint, (cuts_at t).card := by
          calc 2 * Sint.card = ∑ _t ∈ Sint, 2 := by simp [mul_comm]
            _ ≤ ∑ t ∈ Sint, (cuts_at t).card := Finset.sum_le_sum hcard_int
        omega
      · have hS_eq : S = Sint := by
          dsimp only [S]; rw [ite_eq_right (fun h => h1S (h1_mem_S.mpr h))]
        rw [ite_eq_right h1S, add_zero, hS_eq]
        calc 2 * Sint.card = ∑ _t ∈ Sint, 2 := by simp [mul_comm]
          _ ≤ ∑ t ∈ Sint, (cuts_at t).card := Finset.sum_le_sum hcard_int
    omega
  · -- `A.card - 1 ≤ k → stepMoments A k = momentCone A`:
    intro hk
    refine Set.Subset.antisymm (stepMoments_subset_momentCone A k) fun v hv => ?_
    let u : A → ℝ := densityMoment A (fun _ => 1)
    have hu_mem : u ∈ momentCone A :=
      stepMoments_subset_momentCone A 0 (subset_closure ⟨fun _ => 1,
        ⟨fun _ _ => zero_le_one, ∅, by simp, by simp, fun _ _ _ _ _ => rfl⟩, rfl⟩)
    have hu0 : 0 < u a₀ := by
      dsimp only [u]; rw [densityMoment_const]; positivity
    have hC_nn : ∀ x ∈ momentCone A, 0 ≤ x a₀ := by
      intro x hx
      rw [← coe_momentPointedCone, momentPointedCone_eq_hull A hA] at hx
      have hsub : (PointedCone.hull ℝ (shiftedCurve A hA '' Icc 0 1) : Set (A → ℝ)) ⊆
          {y : A → ℝ | 0 ≤ y a₀} := by
        let P : PointedCone ℝ (A → ℝ) := {
          carrier := {y : A → ℝ | 0 ≤ y a₀}
          zero_mem' := by simp
          add_mem' := fun {x y} hx hy => by change 0 ≤ x a₀ + y a₀; exact add_nonneg hx hy
          smul_mem' := fun r _ h => mul_nonneg r.property h }
        change (PointedCone.hull ℝ (shiftedCurve A hA '' Icc 0 1) : Set (A → ℝ)) ⊆ (P : Set (A → ℝ))
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨t, _, rfl⟩
        simp [P, shiftedCurve, a₀]
      exact hsub hx
    obtain ⟨lam, hlam_nn, hw_mem, hray⟩ := exists_ray_boundary
      (isClosed_closure : IsClosed (momentCone A)) hu0 hC_nn hv
    let w := v - lam • u
    have hv_eq : v = lam • u + w := by ext a; simp [w]
    -- Get a nonzero supporting functional `c` nonnegative on `momentCone A` and vanishing at `w`:
    obtain ⟨c, hc_ne, hc_nn, hcw⟩ := exists_supporting_functional_of_ray_boundary
      (isClosed_closure : IsClosed (momentCone A))
      (fun x hx y hy => (momentPointedCone A).add_mem hx hy)
      (fun r hr x hx => (momentPointedCone A).smul_mem hr hx) hw_mem hray
    let p := shiftedPoly A hA c
    have hp_ne : p ≠ 0 := shiftedPoly_ne_zero A hA hc_ne
    have hp_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval t := fun t ht => by
      rw [shiftedPoly_eval_eq_sum]
      exact hc_nn _ (shiftedCurve_mem_momentCone A hA ht)
    -- Express `w ∈ PointedCone.hull ℝ (shiftedCurve A hA '' Icc 0 1)` as a finite nonnegative sum:
    have hw_hull : w ∈ PointedCone.hull ℝ (shiftedCurve A hA '' Icc 0 1) := by
      rw [← momentPointedCone_eq_hull A hA]; exact hw_mem
    obtain ⟨g, hg_supp, hw_sum⟩ := Submodule.mem_span_set.mp hw_hull
    let Z : Finset (A → ℝ) := g.support
    have hZ_sub_img : (Z : Set (A → ℝ)) ⊆ shiftedCurve A hA '' Icc 0 1 := hg_supp
    let α_img : (A → ℝ) → Nonneg ℝ := fun y => g y
    have hw_sum' : ∑ y ∈ Z, (α_img y : ℝ) • y = w := by
      simpa [Z, α_img, Finsupp.sum] using hw_sum
    have hw_rep : ∃ (T : Finset ℝ) (α : ℝ → ℝ), (T : Set ℝ) ⊆ Icc 0 1 ∧
        (∀ t ∈ T, 0 ≤ α t) ∧ (∀ t ∈ T, p.eval t = 0) ∧
        w = ∑ t ∈ T, α t • shiftedCurve A hA t := by
      -- Map each `y ∈ Z` to `t_y ∈ [0, 1]` with `shiftedCurve A hA t_y = y`:
      have hchoose : ∀ y ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, shiftedCurve A hA t = y := fun y hy =>
        hZ_sub_img hy
      choose τ hτ_Icc hτ_eq using hchoose
      let Zpos := Z.filter fun y => 0 < (α_img y : ℝ)
      let T : Finset ℝ := Zpos.attach.image fun y => τ y.val (Finset.mem_filter.mp y.property).1
      let α : ℝ → ℝ := fun t =>
        ∑ y ∈ Zpos.attach.filter (fun y => τ y.val (Finset.mem_filter.mp y.property).1 = t),
          (α_img y.val : ℝ)
      have hT_Icc : (T : Set ℝ) ⊆ Icc 0 1 := by
        rintro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact hτ_Icc y.val (Finset.mem_filter.mp y.property).1
      have hα_nonneg : ∀ t ∈ T, 0 ≤ α t := fun t _ =>
        Finset.sum_nonneg fun y _ => (α_img y.val).property
      have hw_T : w = ∑ t ∈ T, α t • shiftedCurve A hA t := by
        rw [← hw_sum']
        have hdrop : ∑ y ∈ Z, (α_img y : ℝ) • y = ∑ y ∈ Zpos, (α_img y : ℝ) • y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
          have hle : (α_img y : ℝ) ≤ 0 := not_lt.mp fun h =>
            hnot (Finset.mem_filter.mpr ⟨hy, h⟩)
          have h0 : (α_img y : ℝ) = 0 := le_antisymm hle (α_img y).property
          simp [h0]
        rw [hdrop, ← Finset.sum_attach Zpos]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Zpos =>
          τ y.val (Finset.mem_filter.mp y.property).1) (fun y _ =>
            Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_eq : τ y.val (Finset.mem_filter.mp y.property).1 = t :=
          (Finset.mem_filter.mp hy).2
        rw [← hy_eq, hτ_eq]
      have hT_zero : ∀ t ∈ T, p.eval t = 0 := by
        intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        have hy_pos : 0 < (α_img y.val : ℝ) := (Finset.mem_filter.mp y.property).2
        have hα_pos : 0 < α (τ y.val (Finset.mem_filter.mp y.property).1) :=
          lt_of_lt_of_le hy_pos (Finset.single_le_sum (fun (z : Zpos) _ => (α_img z.val).property)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
        have hsum0 : ∑ s ∈ T, α s * p.eval s = 0 := by
          have h1 : ∑ a : A, c a * w a = ∑ s ∈ T, α s * p.eval s := by
            rw [hw_T]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [shiftedPoly_eval_eq_sum A hA c s, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          linarith
        have hterm0 : α (τ y.val (Finset.mem_filter.mp y.property).1) *
            p.eval (τ y.val (Finset.mem_filter.mp y.property).1) = 0 := by
          have hnn : ∀ s ∈ T, 0 ≤ α s * p.eval s := fun s hs =>
            mul_nonneg (hα_nonneg s hs) (hp_nn s (hT_Icc hs))
          have hle := Finset.single_le_sum hnn ht
          linarith [hnn _ ht]
        exact (mul_eq_zero.mp hterm0).resolve_left hα_pos.ne'
      exact ⟨T, α, hT_Icc, hα_nonneg, hT_zero, hw_T⟩
    obtain ⟨T, α, hT_Icc, hα_nn, hT_zero, hw_T⟩ := hw_rep
    have hT_idx : 2 * (T.filter (fun t => 0 < t ∧ t < 1)).card +
        (if (0 : ℝ) ∈ T then 1 else 0) + (if (1 : ℝ) ∈ T then 1 else 0) ≤ k := by
      have h1 := root_index_le_of_nonneg_on_Icc hp_ne
        (fun x hx => hp_nn x (Ioo_subset_Icc_self hx)) hT_zero
      have h2 := shiftedPoly_root_index_le A hA hc_ne (insert 0 p.roots.toFinset)
      have hfilt : (insert (0 : ℝ) p.roots.toFinset).filter (0 < ·) =
          p.roots.toFinset.filter (0 < ·) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hpos⟩
          · linarith
          · exact ⟨hr, hpos⟩
        · rintro ⟨hr, hpos⟩; exact ⟨Or.inr hr, hpos⟩
      rw [hfilt] at h2
      simp only [Finset.mem_insert_self, true_and, Polynomial.IsRoot.def] at h2
      dsimp only [p] at h1 h2
      omega
    rw [hv_eq, hw_T]
    exact shiftedCurve_sum_add_const_mem_stepMoments A hA hT_Icc hT_idx hα_nn hlam_nn

/-! ### Section 8: Sharp breakpoint budget for monotone step densities (Theorem 3) -/

/-- Generic linear independence of a Chebyshev-type curve `γ : ℝ → (A → ℝ)` on any finite subset
`S ⊆ [0, ∞)` of size `≤ A.card`. -/
private lemma linearIndependent_of_poly_bound {A : Finset ℕ}
    (γ : ℝ → (A → ℝ)) (L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ)
    (hL_eval : ∀ c t, (L c).eval t = ∑ a : A, c a * γ t a)
    (hL_inj : ∀ c : A → ℝ, c ≠ 0 → L c ≠ 0)
    (hL_bound : ∀ c : A → ℝ, c ≠ 0 →
      (if (L c).eval 0 = 0 then 1 else 0) +
        ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1)
    {S : Finset ℝ} (hS_sub : (S : Set ℝ) ⊆ Ici 0) (hS_card : S.card ≤ A.card) :
    LinearIndependent ℝ (fun s : S => γ s.val) := by
  -- Pad `S` to `S' ⊇ S` inside `[0, ∞)` with `S'.card = A.card`:
  have hinf : ((Ici (0 : ℝ)) \ (S : Set ℝ)).Infinite :=
    (Set.Ici_infinite 0).sdiff S.finite_toSet
  obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq (A.card - S.card)
  let S' := S ∪ T
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    exact (hT_sub hxT).2 hxS
  have hS'_sub : (S' : Set ℝ) ⊆ Ici 0 := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · exact hS_sub hx
    · exact (hT_sub hx).1
  have hS'_card : S'.card = A.card := by
    rw [Finset.card_union_of_disjoint hST_disj, hT_card]; omega
  -- Evaluation map `ev : (A → ℝ) →ₗ[ℝ] (S' → ℝ)` is injective, hence surjective!
  let ev : (A → ℝ) →ₗ[ℝ] (S' → ℝ) := {
    toFun := fun c s => (L c).eval s.val
    map_add' := fun c₁ c₂ => by ext s; simp [map_add, Polynomial.eval_add]
    map_smul' := fun r c => by ext s; simp [map_smul, Polynomial.eval_smul] }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc_ne
    have hp_ne : L c ≠ 0 := hL_inj c hc_ne
    have hzero : ∀ s ∈ S', (L c).eval s = 0 := fun s hs =>
      congrFun (LinearMap.mem_ker.mp hc) ⟨s, hs⟩
    let S'pos := S'.filter (0 < ·)
    have hpos_sub : S'pos ⊆ (L c).roots.toFinset.filter (0 < ·) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact ⟨hzero r hr'.1, hr'.2⟩
    have hpos_le : S'pos.card ≤
        ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r := by
      calc S'pos.card = ∑ _r ∈ S'pos, 1 := by simp
        _ ≤ ∑ r ∈ S'pos, (L c).rootMultiplicity r := Finset.sum_le_sum fun r hr =>
            (Polynomial.rootMultiplicity_pos hp_ne).mpr (hzero r (Finset.mem_filter.mp hr).1)
        _ ≤ ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r :=
            Finset.sum_le_sum_of_subset hpos_sub
    have hS'_split : S'.card ≤ S'pos.card + (if (0 : ℝ) ∈ S' then 1 else 0) := by
      by_cases h0 : (0 : ℝ) ∈ S'
      · rw [ite_eq_left h0]
        have hsub : S' ⊆ insert 0 S'pos := by
          intro r hr
          by_cases hr0 : r = 0
          · rw [hr0]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨hr, lt_of_le_of_ne (hS'_sub hr) (Ne.symm hr0)⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [ite_eq_right h0, add_zero]
        have hsub : S' ⊆ S'pos := fun r hr => Finset.mem_filter.mpr
          ⟨hr, lt_of_le_of_ne (hS'_sub hr) (fun h => h0 (h ▸ hr))⟩
        exact Finset.card_le_card hsub
    have h0_le : (if (0 : ℝ) ∈ S' then 1 else 0) ≤ if (L c).eval 0 = 0 then 1 else 0 := by
      by_cases h0 : (0 : ℝ) ∈ S'
      · simp [h0, hzero 0 h0]
      · simp [h0]
    have hbd := hL_bound c hc_ne
    have hA_pos : 0 < A.card := by
      by_contra h0
      have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hc_ne (funext fun a => (Finset.notMem_empty a.val (hAe ▸ a.property)).elim)
    omega
  have hev_surj : Function.Surjective ev :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Fintype.card_coe, hS'_card]) |>.mp hev_inj
  rw [Fintype.linearIndependent_iff]
  intro α hα s₀
  obtain ⟨c, hc⟩ := hev_surj (Pi.single ⟨s₀.val, Finset.mem_union_left T s₀.property⟩ (1 : ℝ))
  have hdot : ∑ a : A, c a * (∑ s : S, α s • γ s.val) a = 0 := by
    rw [hα]; simp
  have hdot2 : ∑ a : A, c a * (∑ s : S, α s • γ s.val) a = α s₀ := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ s : S, ∑ a : A, c a * (α s * γ s.val a) = α s * (L c).eval s.val := fun s => by
      rw [hL_eval c s.val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    have heval : ∀ s : S, (L c).eval s.val = if s = s₀ then 1 else 0 := fun s => by
      have h := congrFun hc ⟨s.val, Finset.mem_union_left T s.property⟩
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
      rw [h]
      by_cases hs : s = s₀
      · subst hs; simp
      · have hne : (⟨s.val, Finset.mem_union_left T s.property⟩ : S') ≠
            ⟨s₀.val, Finset.mem_union_left T s₀.property⟩ := fun h =>
          hs (Subtype.ext (congrArg (Subtype.val : S' → ℝ) h))
        simp [hs, hne]
    simp_rw [heval]
    simp
  linarith

/-- Root-index bound for the increasing-monotone polynomial family
`P_inc c = ∑ a : A, C (c a * (a + 1)⁻¹) * ∑ j ∈ range (a + 1), X ^ j`. -/
private lemma increasingPoly_properties (A : Finset ℕ) (hA : A.Nonempty) :
    let d := A.max' hA
    let hdne : (Finset.Iic d).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩
    let γ : ℝ → (A → ℝ) := fun t =>
      momentProjection A hA (some .increasing) (shiftedCurve (Finset.Iic d) hdne t)
    ∃ L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ,
      (∀ c t, (L c).eval t = ∑ a : A, c a * γ t a) ∧
      (∀ c : A → ℝ, c ≠ 0 → L c ≠ 0) ∧
      (∀ c : A → ℝ, c ≠ 0 →
        (if (L c).eval 0 = 0 then 1 else 0) +
          ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1) := by
  intro d hdne γ
  have hmin0 : (Finset.Iic d).min' hdne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le d))) (Nat.zero_le _)
  let L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ := {
    toFun := fun c =>
      ∑ a : A, Polynomial.C (c a * ((a.val : ℝ) + 1)⁻¹) *
        ∑ j ∈ Finset.range (a.val + 1), Polynomial.X ^ j
    map_add' := fun c₁ c₂ => by
      simp only [Pi.add_apply, add_mul, map_add, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      ring_nf }
  have hL_apply : ∀ c : A → ℝ, L c =
      ∑ a : A, Polynomial.C (c a * ((a.val : ℝ) + 1)⁻¹) *
        ∑ j ∈ Finset.range (a.val + 1), Polynomial.X ^ j := fun _ => rfl
  -- Check `(L c).eval t = ∑ a : A, c a * γ t a`:
  have hL_eval : ∀ c t, (L c).eval t = ∑ a : A, c a * γ t a := by
    intro c t
    rw [hL_apply, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    have hγ_a : γ t a = ((a.val : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (a.val + 1), t ^ j := by
      simp only [γ, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        smul_eq_mul]
      congr 1
      have hstep : ∀ j : Finset.Iic d,
          (if j.val ≤ a.val then LinearMap.proj (R := ℝ) j else 0)
            (shiftedCurve (Finset.Iic d) hdne t) =
          if j.val ≤ a.val then t ^ j.val else 0 := fun j => by
        split_ifs <;> simp [shiftedCurve, hmin0]
      rw [Finset.sum_congr rfl fun j _ => hstep j, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
        (fun x _ y _ h => Subtype.ext h)
        (fun k hk => ?_) (fun _ _ => rfl)
      have hka : k ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨k, Finset.mem_Iic.mpr (hka.trans (A.le_max' a.val a.property))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩, rfl⟩
    rw [hγ_a]; ring
  -- Key identity: `(C 1 - X) * L c = Q c`:
  let Q : (A → ℝ) → Polynomial ℝ := fun c =>
    Polynomial.C (∑ a : A, c a * ((a.val : ℝ) + 1)⁻¹) -
      ∑ a : A, Polynomial.monomial (a.val + 1) (c a * ((a.val : ℝ) + 1)⁻¹)
  have hQ_eq : ∀ c, (Polynomial.C 1 - Polynomial.X) * L c = Q c := by
    intro c
    rw [hL_apply]
    dsimp only [Q]
    rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hgeom : (Polynomial.C (1 : ℝ) - Polynomial.X) *
        ∑ j ∈ Finset.range (a.val + 1), Polynomial.X ^ j = 1 - Polynomial.X ^ (a.val + 1) := by
      have h := geom_sum_mul (Polynomial.X : Polynomial ℝ) (a.val + 1)
      have h1 : Polynomial.C (1 : ℝ) - Polynomial.X = -(Polynomial.X - 1) := by simp
      rw [h1, neg_mul, mul_comm, h]; ring
    rw [mul_left_comm, hgeom, mul_sub, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
  have hQ_coeff : ∀ c (a : A), (Q c).coeff (a.val + 1) = -(c a * ((a.val : ℝ) + 1)⁻¹) := by
    intro c a
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _), zero_sub,
      coeff_finset_sum]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [Polynomial.coeff_monomial]
    · intro b _ hba
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne]
      intro h; exact hba (Subtype.ext (by omega))
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hQ_ne : ∀ c : A → ℝ, c ≠ 0 → Q c ≠ 0 := by
    intro c hc hQ0
    apply hc; funext a
    have h0 : (Q c).coeff (a.val + 1) = 0 := by rw [hQ0, Polynomial.coeff_zero]
    rw [hQ_coeff c a, neg_eq_zero] at h0
    have hne : ((a.val : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hL_inj : ∀ c : A → ℝ, c ≠ 0 → L c ≠ 0 := by
    intro c hc hL0
    have hQ0 : Q c = 0 := by rw [← hQ_eq c, hL0, mul_zero]
    exact hQ_ne c hc hQ0
  have hL_bound : ∀ c : A → ℝ, c ≠ 0 →
      (if (L c).eval 0 = 0 then 1 else 0) +
        ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1 := by
    intro c hc
    have hQne : Q c ≠ 0 := hQ_ne c hc
    have hLne : L c ≠ 0 := hL_inj c hc
    have h1X_ne : (Polynomial.C (1 : ℝ) - Polynomial.X) ≠ 0 := by
      intro h
      have := congrArg (fun p : Polynomial ℝ => p.eval 0) h
      simp at this
    -- Relate positive root multiplicities of `Q c = (C 1 - X) * L c` and `L c`:
    have hmult_Q : ∀ r : ℝ, (Q c).rootMultiplicity r =
        (Polynomial.C (1 : ℝ) - Polynomial.X).rootMultiplicity r +
          (L c).rootMultiplicity r := fun r => by
      rw [← hQ_eq c, Polynomial.rootMultiplicity_mul (mul_ne_zero h1X_ne hLne)]
    have hmult_1 : (Polynomial.C (1 : ℝ) - Polynomial.X).rootMultiplicity 1 = 1 := by
      have heq : Polynomial.C (1 : ℝ) - Polynomial.X =
          Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C 1) := by
        rw [map_neg, map_one]; ring
      have hne_c : Polynomial.C (-1 : ℝ) ≠ 0 := by simp
      have hne_x : (Polynomial.X - Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
      rw [heq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne_c hne_x),
        Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C]
      simp
    let R := insert (1 : ℝ) ((L c).roots.toFinset.filter (0 < ·))
    have hR_pos : ∀ r ∈ R, 0 < r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zero_lt_one
      · exact (Finset.mem_filter.mp hr).2
    have hR_sum_le : 1 + ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤
        ∑ r ∈ R, (Q c).rootMultiplicity r := by
      have h1_le : ∑ r ∈ R, (L c).rootMultiplicity r =
          ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r := by
        dsimp only [R]
        by_cases h1 : (1 : ℝ) ∈ (L c).roots.toFinset.filter (0 < ·)
        · rw [Finset.insert_eq_of_mem h1]
        · rw [Finset.sum_insert h1]
          have h10 : (L c).rootMultiplicity 1 = 0 := by
            by_contra hne
            have hroot : (L c).IsRoot 1 := (Polynomial.rootMultiplicity_pos hLne).mp (by omega)
            exact h1 (Finset.mem_filter.mpr
              ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLne).mpr hroot), zero_lt_one⟩)
          omega
      have hsum_add : ∑ r ∈ R, (Q c).rootMultiplicity r =
          ∑ r ∈ R, (Polynomial.C (1 : ℝ) - Polynomial.X).rootMultiplicity r +
          ∑ r ∈ R, (L c).rootMultiplicity r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => hmult_Q r
      have h1_in_R : (1 : ℝ) ∈ R := Finset.mem_insert_self _ _
      have h1_ge : 1 ≤ ∑ r ∈ R, (Polynomial.C (1 : ℝ) - Polynomial.X).rootMultiplicity r := by
        rw [← hmult_1]
        exact Finset.single_le_sum
          (f := fun r => (Polynomial.C (1 : ℝ) - Polynomial.X).rootMultiplicity r)
          (fun _ _ => Nat.zero_le _) h1_in_R
      omega
    have hdescartes := sum_rootMultiplicity_pos_le (Q c) R hR_pos
    -- Bound `(Q c).support.card`:
    by_cases h0 : (L c).eval 0 = 0
    · rw [ite_eq_left h0]
      have hQ0_coeff : (Q c).coeff 0 = 0 := by
        have h := congrArg (fun p : Polynomial ℝ => p.eval 0) (hQ_eq c)
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X, sub_zero, one_mul, h0] at h
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        exact h.symm
      have hsupp : (Q c).support ⊆ A.image (· + 1) := by
        intro n hn
        have hn0 : (Q c).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
        have hnpos : n ≠ 0 := fun h => hn0 (h ▸ hQ0_coeff)
        dsimp only [Q] at hn0
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hnpos, zero_sub, neg_ne_zero,
          coeff_finset_sum] at hn0
        obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn0
        rw [Polynomial.coeff_monomial] at ha
        have heq : a.val + 1 = n := by
          by_contra hne
          exact ha (Finsupp.single_eq_of_ne (Ne.symm hne))
        exact Finset.mem_image.mpr ⟨a.val, a.property, heq⟩
      have hcard_le : (Q c).support.card ≤ A.card :=
        (Finset.card_le_card hsupp).trans Finset.card_image_le
      omega
    · rw [ite_eq_right h0, zero_add]
      have hsupp : (Q c).support ⊆ insert 0 (A.image (· + 1)) := by
        intro n hn
        by_cases hn0 : n = 0
        · rw [hn0]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have hcn : (Q c).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
          dsimp only [Q] at hcn
          rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hn0, zero_sub, neg_ne_zero,
            coeff_finset_sum] at hcn
          obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcn
          rw [Polynomial.coeff_monomial] at ha
          have heq : a.val + 1 = n := by
            by_contra hne
            exact ha (Finsupp.single_eq_of_ne (Ne.symm hne))
          exact Finset.mem_image.mpr ⟨a.val, a.property, heq⟩
      have hcard_le : (Q c).support.card ≤ A.card + 1 :=
        (Finset.card_le_card hsupp).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      omega
  exact ⟨L, hL_eval, hL_inj, hL_bound⟩

/-- For each direction separately, monotone step densities fill the cone of all nonnegative
monotone densities, up to closure, exactly at `k ≥ ⌊|A|/2⌋` (Propositions 2.4–2.5). -/
public theorem monotoneStepMoments_eq_monotoneMoments_iff
    (A : Finset ℕ) (k : ℕ) (dir : Direction) :
    monotoneStepMoments A k dir = monotoneMoments A dir ↔ A.card / 2 ≤ k := by
  have hsub_all : monotoneStepMoments A k dir ⊆ monotoneMoments A dir :=
    closure_mono (Set.image_mono Set.inter_subset_right)
  by_cases hcard1 : A.card ≤ 1
  · have hle : A.card / 2 ≤ k := by omega
    simp only [hle, iff_true]
    refine Set.Subset.antisymm hsub_all fun v hv => ?_
    by_cases hne : A.Nonempty
    · obtain ⟨n, hn⟩ := hne
      let i : A := ⟨n, hn⟩
      have he (a : A) : a = i := (Finset.card_le_one_iff_subsingleton_coe.mp hcard1).allEq a i
      have hvi : 0 ≤ v i := by
        have hc : IsClosed {w : A → ℝ | 0 ≤ w i} :=
          isClosed_le continuous_const (continuous_apply i)
        apply closure_minimal _ hc hv
        rintro _ ⟨f, hf, rfl⟩
        exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
          mul_nonneg (pow_nonneg hx.1 _) (hf.1 x hx)
      let c := v i * ((n : ℝ) + 1)
      apply subset_closure
      refine ⟨fun _ => c, ⟨⟨fun _ _ => mul_nonneg hvi (by positivity), ∅, by simp, by simp,
        fun _ _ _ _ _ => rfl⟩, ⟨fun _ _ => mul_nonneg hvi (by positivity), ?_⟩⟩, funext fun a => ?_⟩
      · cases dir
        · exact monotoneOn_const
        · exact antitoneOn_const
      · rw [he a, densityMoment_const]
        change v i * ((n : ℝ) + 1) / ((n : ℝ) + 1) = v i
        field_simp
    · have hfalse (a : A) : False := hne ⟨a.val, a.property⟩
      apply subset_closure
      refine ⟨fun _ => 0, ⟨⟨fun _ _ => le_rfl, ∅, by simp, by simp, fun _ _ _ _ _ => rfl⟩,
        ⟨fun _ _ => le_rfl, ?_⟩⟩, funext fun a => (hfalse a).elim⟩
      cases dir
      · exact monotoneOn_const
      · exact antitoneOn_const
  -- Now `2 ≤ A.card`:
  have hcard2 : 2 ≤ A.card := by omega
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let d := A.max' hA
  have hdne : (Finset.Iic d).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩
  have hmin0 : (Finset.Iic d).min' hdne = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_Iic.mpr (Nat.zero_le d))) (Nat.zero_le _)
  let a₀ : A := ⟨A.min' hA, A.min'_mem hA⟩
  let b := A.min' hA
  let proj := momentProjection A hA (some dir)
  let γ : ℝ → (A → ℝ) := fun t => proj (shiftedCurve (Finset.Iic d) hdne t)
  have hγ_cont : Continuous γ :=
    proj.continuous_of_finiteDimensional.comp (continuous_pi fun j : Finset.Iic d =>
      continuous_pow (j.val - (Finset.Iic d).min' hdne))
  -- By Theorem 5, `monotoneMoments A dir = PointedCone.hull ℝ (γ '' Icc 0 1)`:
  have hcone_eq : monotoneMoments A dir = (PointedCone.hull ℝ (γ '' Icc 0 1) : Set (A → ℝ)) := by
    have himg := image_consecutiveMomentCone A hA (some dir)
    simp only [Option.elim_some] at himg
    rw [← himg, ← coe_momentPointedCone, momentPointedCone_eq_hull (Finset.Iic d) hdne]
    have hmap : (proj.restrictScalars (Nonneg ℝ)) ''
        (Submodule.span (Nonneg ℝ) (shiftedCurve (Finset.Iic d) hdne '' Icc 0 1) : Set _) =
        (Submodule.span (Nonneg ℝ)
          (proj '' (shiftedCurve (Finset.Iic d) hdne '' Icc 0 1)) : Set _) :=
      congrArg SetLike.coe (Submodule.map_span (proj.restrictScalars (Nonneg ℝ)) _)
    rw [show proj '' (PointedCone.hull ℝ (shiftedCurve (Finset.Iic d) hdne '' Icc 0 1) : Set _) =
      (proj.restrictScalars (Nonneg ℝ)) ''
        (Submodule.span (Nonneg ℝ) (shiftedCurve (Finset.Iic d) hdne '' Icc 0 1) : Set _) from rfl,
      hmap]
    have hset : proj '' (shiftedCurve (Finset.Iic d) hdne '' Icc 0 1) = γ '' Icc 0 1 := by
      ext v
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨shiftedCurve (Finset.Iic d) hdne t, ⟨t, ht, rfl⟩, rfl⟩
    rw [hset]
  have ⟨hM_closed, hM_zero, hM_add, hM_smul⟩ := monotoneMoments_isClosed_cone A dir
  -- Strictly positive lower bound on `γ t a₀ ≥ (b + 1)⁻¹ > 0` for all `t ∈ [0, 1]`:
  have hγ_a0_ge : ∀ t ∈ Icc (0 : ℝ) 1, ((b : ℝ) + 1)⁻¹ ≤ γ t a₀ := by
    intro t ht
    cases dir with
    | decreasing =>
      simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, a₀, b, Nat.sub_self, pow_zero,
        mul_one, le_refl]
    | increasing =>
      simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul, a₀, b]
      have h1 : (1 : ℝ) ≤ ∑ j : Finset.Iic d,
          (if j.val ≤ A.min' hA then LinearMap.proj (R := ℝ) j else 0)
            (shiftedCurve (Finset.Iic d) hdne t) := by
        have h0mem : (⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩ : Finset.Iic d) ∈ Finset.univ :=
          Finset.mem_univ _
        calc (1 : ℝ) = (if (0 : ℕ) ≤ A.min' hA then
              LinearMap.proj (R := ℝ) (⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩ : Finset.Iic d)
            else 0) (shiftedCurve (Finset.Iic d) hdne t) := by simp [shiftedCurve, hmin0]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Finset.Iic d =>
              (if j.val ≤ A.min' hA then LinearMap.proj (R := ℝ) j else 0)
                (shiftedCurve (Finset.Iic d) hdne t))
              (fun j _ => by
                by_cases hj : j.val ≤ A.min' hA
                · simp [hj, shiftedCurve, hmin0, pow_nonneg ht.1]
                · simp [hj]) h0mem
      calc ((A.min' hA : ℝ) + 1)⁻¹ = ((A.min' hA : ℝ) + 1)⁻¹ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Obtain the polynomial family `L` for `γ`:
  have hL_exists : ∃ L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ,
      (∀ c t, (L c).eval t = ∑ a : A, c a * γ t a) ∧
      (∀ c : A → ℝ, c ≠ 0 → L c ≠ 0) ∧
      (∀ c : A → ℝ, c ≠ 0 →
        (if (L c).eval 0 = 0 then 1 else 0) +
          ∑ r ∈ (L c).roots.toFinset.filter (0 < ·), (L c).rootMultiplicity r ≤ A.card - 1) := by
    cases dir with
    | increasing => exact increasingPoly_properties A hA
    | decreasing =>
      let L : (A → ℝ) →ₗ[ℝ] Polynomial ℝ := {
        toFun := fun c => shiftedPoly A hA (fun a => c a * ((a.val : ℝ) + 1)⁻¹)
        map_add' := fun c₁ c₂ => by
          simp [shiftedPoly, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext n
          simp only [shiftedPoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, coeff_finset_sum,
          Polynomial.coeff_monomial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> ring }
      have hL_apply : ∀ c : A → ℝ,
          L c = shiftedPoly A hA (fun a => c a * ((a.val : ℝ) + 1)⁻¹) := fun _ => rfl
      refine ⟨L, fun c t => ?_, fun c hc => ?_, fun c hc => ?_⟩
      · rw [hL_apply, shiftedPoly_eval_eq_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero]
        ring
      · rw [hL_apply]
        refine shiftedPoly_ne_zero A hA fun h => hc (funext fun a => ?_)
        have h0 := congrFun h a
        exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (by positivity))
      · rw [hL_apply]
        have hc' : (fun a : A => c a * ((a.val : ℝ) + 1)⁻¹) ≠ 0 := fun h => hc (funext fun a =>
          (mul_eq_zero.mp (congrFun h a)).resolve_right (inv_ne_zero (by positivity)))
        have h := shiftedPoly_root_index_le A hA hc'
          (insert 0 (shiftedPoly A hA (fun a => c a * ((a.val : ℝ) + 1)⁻¹)).roots.toFinset)
        have hfilt : (insert (0 : ℝ)
              (shiftedPoly A hA (fun a => c a * ((a.val : ℝ) + 1)⁻¹)).roots.toFinset).filter
              (0 < ·) =
            (shiftedPoly A hA (fun a => c a * ((a.val : ℝ) + 1)⁻¹)).roots.toFinset.filter
              (0 < ·) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (by linarith), h2⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hfilt] at h
        simp only [Finset.mem_insert_self, true_and, Polynomial.IsRoot.def] at h
        omega
  obtain ⟨L, hL_eval, hL_inj, hL_bound⟩ := hL_exists
  constructor
  · -- `monotoneStepMoments A k dir = monotoneMoments A dir → A.card / 2 ≤ k`:
    intro heq
    by_contra hlt; push Not at hlt
    -- Anchor point `t₀`: `1` for `.decreasing`, `0` for `.increasing`.
    -- Construct `S ⊆ [0, 1]` with `t₀ ∉ S`, `S.card = A.card / 2 > k`, and `index(S) = A.card - 1`:
    let m := (A.card - 1) / 2
    let Sint : Finset ℝ := (Finset.range m).image fun j : ℕ => ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let ep : ℝ := match dir with | .decreasing => 0 | .increasing => 1
    let t₀ : ℝ := match dir with | .decreasing => 1 | .increasing => 0
    let S : Finset ℝ := if (A.card - 1) % 2 = 1 then insert ep Sint else Sint
    have hSint_inj : ∀ j₁ j₂ : ℕ, ((j₁ : ℝ) + 1) / ((m : ℝ) + 1) =
        ((j₂ : ℝ) + 1) / ((m : ℝ) + 1) → j₁ = j₂ := by
      intro j₁ j₂ h
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : (j₁ : ℝ) + 1 = (j₂ : ℝ) + 1 := (div_left_inj₀ hmpos.ne').mp h
      exact_mod_cast (by linarith : (j₁ : ℝ) = j₂)
    have hSint_card : Sint.card = m := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => hSint_inj j₁ j₂ h), Finset.card_range]
    have hSint_Ioo : ∀ t ∈ Sint, 0 < t ∧ t < 1 := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hjlt : j < m := Finset.mem_range.mp hj
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine ⟨by positivity, (div_lt_one hmpos).mpr (by exact_mod_cast (by omega : j + 1 < m + 1))⟩
    have hep_not_Sint : ep ∉ Sint := fun h => by
      cases dir
      · exact (hSint_Ioo 1 h).2.ne rfl
      · exact (hSint_Ioo 0 h).1.ne rfl
    have ht0_not_S : t₀ ∉ S := by
      cases dir <;> dsimp only [S, ep, t₀] <;> split_ifs
      · intro h; rcases Finset.mem_insert.mp h with h | h
        · norm_num at h
        · exact (hSint_Ioo 0 h).1.ne rfl
      · intro h; exact (hSint_Ioo 0 h).1.ne rfl
      · intro h; rcases Finset.mem_insert.mp h with h | h
        · norm_num at h
        · exact (hSint_Ioo 1 h).2.ne rfl
      · intro h; exact (hSint_Ioo 1 h).2.ne rfl
    have hS_sub : (S : Set ℝ) ⊆ Icc 0 1 := by
      intro t ht
      dsimp only [S] at ht; split_ifs at ht
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · cases dir <;> simp [ep]
        · exact ⟨(hSint_Ioo t ht).1.le, (hSint_Ioo t ht).2.le⟩
      · exact ⟨(hSint_Ioo t ht).1.le, (hSint_Ioo t ht).2.le⟩
    have hS_card : S.card = A.card / 2 := by
      dsimp only [S]; split_ifs with hmod
      · rw [Finset.card_insert_of_notMem hep_not_Sint, hSint_card]; omega
      · rw [hSint_card]; omega
    have hS_filt : S.filter (fun t => 0 < t ∧ t < 1) = Sint := by
      ext t; simp only [Finset.mem_filter]
      dsimp only [S]; split_ifs
      · constructor
        · rintro ⟨ht, h0, h1⟩
          rcases Finset.mem_insert.mp ht with rfl | ht
          · cases dir <;> simp [ep] at h0 h1
          · exact ht
        · intro ht; exact ⟨Finset.mem_insert_of_mem ht, hSint_Ioo t ht⟩
      · exact ⟨fun h => h.1, fun h => ⟨h, hSint_Ioo t h⟩⟩
    have hS_idx : 2 * (S.filter (fun t => 0 < t ∧ t < 1)).card +
        (if (0 : ℝ) ∈ S then 1 else 0) + (if (1 : ℝ) ∈ S then 1 else 0) = A.card - 1 := by
      rw [hS_filt, hSint_card]
      cases dir with
      | decreasing =>
        have h1not : (1 : ℝ) ∉ S := ht0_not_S
        have h0iff : (0 : ℝ) ∈ S ↔ (A.card - 1) % 2 = 1 := by
          dsimp only [S, ep]; split_ifs with hmod
          · simp [hmod]
          · exact ⟨fun h => (hep_not_Sint h).elim, fun h => (hmod h).elim⟩
        rw [ite_eq_right h1not, add_zero]
        by_cases hmod : (A.card - 1) % 2 = 1
        · rw [ite_eq_left (h0iff.mpr hmod)]; omega
        · rw [ite_eq_right (fun h => hmod (h0iff.mp h))]; omega
      | increasing =>
        have h0not : (0 : ℝ) ∉ S := ht0_not_S
        have h1iff : (1 : ℝ) ∈ S ↔ (A.card - 1) % 2 = 1 := by
          dsimp only [S, ep]; split_ifs with hmod
          · simp [hmod]
          · exact ⟨fun h => (hep_not_Sint h).elim, fun h => (hmod h).elim⟩
        rw [ite_eq_right h0not, add_zero]
        by_cases hmod : (A.card - 1) % 2 = 1
        · rw [ite_eq_left (h1iff.mpr hmod)]; omega
        · rw [ite_eq_right (fun h => hmod (h1iff.mp h))]; omega
    -- Get a nonzero `c : A → ℝ` with `(L c).eval ≥ 0` on `[0, 1]` and exact zero set `S`:
    obtain ⟨c, hc_ne, hp_nn, hp_zeros⟩ :=
      exists_nonneg_poly_with_exact_zeros hA L hL_inj hL_bound hS_idx
    -- Let `v = ∑ s ∈ S, γ s ∈ monotoneMoments A dir = monotoneStepMoments A k dir`:
    let v : A → ℝ := ∑ s ∈ S, γ s
    have hv_mem : v ∈ monotoneStepMoments A k dir := by
      rw [heq, hcone_eq]
      exact (PointedCone.hull ℝ (γ '' Icc 0 1)).sum_mem fun s hs =>
        PointedCone.subset_hull ⟨s, hS_sub hs, rfl⟩
    have hcv : ∑ a : A, c a * v a = 0 := by
      have h1 : ∑ a : A, c a * v a = ∑ s ∈ S, ∑ a : A, c a * γ s a := by
        simp only [v, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [h1]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [← hL_eval c s]
      exact (hp_zeros s (hS_sub hs)).mpr hs
    -- Every `f ∈ stepDensities k ∩ monotoneDensities dir` has
    -- `densityMoment A f = α₀ • γ t₀ + ∑ j : Fin k, β j • γ (z j)` with `α₀, β j ≥ 0`:
    have hstep_rep : ∀ f ∈ stepDensities k ∩ monotoneDensities dir,
        ∃ (α₀ : ℝ) (β : Fin k → ℝ) (z : Fin k → ℝ),
          0 ≤ α₀ ∧ (∀ j, 0 ≤ β j) ∧ (∀ j, z j ∈ Icc (0 : ℝ) 1) ∧
          densityMoment A f = α₀ • γ t₀ + ∑ j : Fin k, β j • γ (z j) := by
      rintro f ⟨hf_step, hf_mon⟩
      obtain ⟨x, h, hx_mono, hx0, hx1, hh_nn, hh_eq, hdecomp⟩ := stepDensities_cell_decomp hf_step
      have hx_Icc : ∀ i : Fin (k + 2), x i ∈ Icc (0 : ℝ) 1 := fun i =>
        ⟨hx0 ▸ hx_mono (Fin.zero_le i), hx1 ▸ hx_mono (Fin.le_last i)⟩
      cases dir with
      | decreasing =>
        have hh_anti : Antitone h := fun i j hij => by
          rw [hh_eq i, hh_eq j]
          exact hf_mon.2 (hx_Icc _) (hx_Icc _) (hx_mono (Fin.succ_le_succ_iff.mpr hij))
        refine ⟨h (Fin.last k),
          fun j => (h j.castSucc - h j.succ) * (x j.succ.castSucc) ^ (b + 1),
          fun j => x j.succ.castSucc, hh_nn _,
          fun j => mul_nonneg (sub_nonneg.mpr (hh_anti (Fin.castSucc_le_succ j)))
            (pow_nonneg (hx_Icc _).1 _),
          fun j => hx_Icc _, ?_⟩
        funext a
        simp only [densityMoment, hdecomp a.val, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, t₀]
        -- Abel summation: `∑ i : Fin (k + 1), h i * (F (x i.succ) - F (x i.castSucc))`
        -- `= h (last k) * F 1 + ∑ j : Fin k, (h j.castSucc - h j.succ) * F (x j.succ.castSucc)`
        -- where `F t = t ^ (a + 1) / (a + 1)`:
        have hF : ∀ i : Fin (k + 1), ∫ t in (x i.castSucc)..(x i.succ), t ^ a.val =
            (x i.succ) ^ (a.val + 1) / ((a.val : ℝ) + 1) -
            (x i.castSucc) ^ (a.val + 1) / ((a.val : ℝ) + 1) := fun i => by
          rw [integral_pow, sub_div]
        simp_rw [hF]
        have habel : ∀ (n : ℕ) (u : Fin (n + 1) → ℝ) (F : Fin (n + 2) → ℝ), F 0 = 0 →
            ∑ i : Fin (n + 1), u i * (F i.succ - F i.castSucc) =
              u (Fin.last n) * F (Fin.last (n + 1)) +
              ∑ j : Fin n, (u j.castSucc - u j.succ) * F j.succ.castSucc := by
          intro n
          induction n with
          | zero =>
            intro u F hF0
            simp [hF0]
          | succ n ih =>
            intro u F hF0
            conv_lhs => rw [Fin.sum_univ_castSucc]
            conv_rhs => rw [Fin.sum_univ_castSucc]
            have hih := ih (fun i => u i.castSucc) (fun i => F i.castSucc)
              (by simpa [Fin.castSucc_zero] using hF0)
            simp only [Fin.castSucc_succ] at hih ⊢
            have hlast1 : (Fin.last n).castSucc.succ = (Fin.last (n + 1)).castSucc := by
              ext; simp
            have hlast2 : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
            have hlast3 : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := by
              ext; simp
            have hlast4 : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by ext; simp
            rw [hih, hlast1, hlast2, hlast3, hlast4]
            ring
        have hF0 : (x 0) ^ (a.val + 1) / ((a.val : ℝ) + 1) = 0 := by
          rw [hx0, zero_pow (Nat.succ_ne_zero _), zero_div]
        rw [habel k h (fun i => (x i) ^ (a.val + 1) / ((a.val : ℝ) + 1)) hF0, hx1, one_pow]
        congr 1
        · simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero, one_pow, mul_one]
          ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero, b]
          have hle : A.min' hA ≤ a.val := A.min'_le a.val a.property
          have hexp : a.val + 1 = (A.min' hA + 1) + (a.val - A.min' hA) := by omega
          rw [hexp, pow_add]; ring
      | increasing =>
        have hh_mono : Monotone h := fun i j hij => by
          rw [hh_eq i, hh_eq j]
          exact hf_mon.2 (hx_Icc _) (hx_Icc _) (hx_mono (Fin.succ_le_succ_iff.mpr hij))
        refine ⟨h 0,
          fun j => (h j.succ - h j.castSucc) * (1 - x j.succ.castSucc),
          fun j => x j.succ.castSucc, hh_nn 0,
          fun j => mul_nonneg (sub_nonneg.mpr (hh_mono (Fin.castSucc_le_succ j)))
            (sub_nonneg.mpr (hx_Icc _).2),
          fun j => hx_Icc _, ?_⟩
        funext a
        simp only [densityMoment, hdecomp a.val, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, t₀]
        have hF : ∀ i : Fin (k + 1), ∫ t in (x i.castSucc)..(x i.succ), t ^ a.val =
            ((1 - (x i.castSucc) ^ (a.val + 1)) / ((a.val : ℝ) + 1)) -
            ((1 - (x i.succ) ^ (a.val + 1)) / ((a.val : ℝ) + 1)) := fun i => by
          rw [integral_pow]; ring
        simp_rw [hF]
        have habel : ∀ (n : ℕ) (u : Fin (n + 1) → ℝ) (G : Fin (n + 2) → ℝ),
            G (Fin.last (n + 1)) = 0 →
            ∑ i : Fin (n + 1), u i * (G i.castSucc - G i.succ) =
              u 0 * G 0 + ∑ j : Fin n, (u j.succ - u j.castSucc) * G j.succ.castSucc := by
          intro n
          induction n with
          | zero =>
            intro u G hG1
            have h0 : Fin.castSucc (0 : Fin 1) = 0 := rfl
            have h1 : Fin.succ (0 : Fin 1) = Fin.last 1 := rfl
            rw [Fin.sum_univ_one, h0, h1, hG1]
            simp
          | succ n ih =>
            intro u G hG1
            conv_lhs => rw [Fin.sum_univ_succ]
            conv_rhs => rw [Fin.sum_univ_succ]
            have hih := ih (fun i => u i.succ) (fun i => G i.succ) (by simpa using hG1)
            simp only [Fin.succ_castSucc] at hih ⊢
            have h0 : Fin.castSucc (0 : Fin (n + 2)) = 0 := rfl
            have h0' : Fin.castSucc (0 : Fin (n + 1)) = 0 := rfl
            have h1 : (Fin.succ (0 : Fin (n + 1))).castSucc = Fin.succ (0 : Fin (n + 2)) := rfl
            rw [hih, h0, h0', h1]
            ring
        have hG1 : (1 - (x (Fin.last (k + 1))) ^ (a.val + 1)) / ((a.val : ℝ) + 1) = 0 := by
          rw [hx1, one_pow, sub_self, zero_div]
        rw [habel k h (fun i => (1 - (x i) ^ (a.val + 1)) / ((a.val : ℝ) + 1)) hG1, hx0,
          zero_pow (Nat.succ_ne_zero _), sub_zero]
        have hγ_inc : ∀ t : ℝ, (1 - t) * γ t a = (1 - t ^ (a.val + 1)) / ((a.val : ℝ) + 1) := by
          intro t
          have hγ_a : γ t a = ((a.val : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (a.val + 1), t ^ j := by
            simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
              LinearMap.sum_apply, smul_eq_mul]
            congr 1
            have hstep : ∀ j : Finset.Iic d,
                (if j.val ≤ a.val then LinearMap.proj (R := ℝ) j else 0)
                  (shiftedCurve (Finset.Iic d) hdne t) =
                if j.val ≤ a.val then t ^ j.val else 0 := fun j => by
              split_ifs <;> simp [shiftedCurve, hmin0]
            rw [Finset.sum_congr rfl fun j _ => hstep j, ← Finset.sum_filter]
            refine Finset.sum_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun x _ y _ h => Subtype.ext h)
              (fun r hr => ?_) (fun _ _ => rfl)
            have hra : r ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            exact ⟨⟨r, Finset.mem_Iic.mpr (hra.trans (A.le_max' a.val a.property))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra⟩, rfl⟩
          rw [hγ_a]
          have hgeom : (1 - t) * ∑ j ∈ Finset.range (a.val + 1), t ^ j = 1 - t ^ (a.val + 1) := by
            have := geom_sum_mul t (a.val + 1); linarith
          calc (1 - t) * (((a.val : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (a.val + 1), t ^ j)
              = ((a.val : ℝ) + 1)⁻¹ * ((1 - t) * ∑ j ∈ Finset.range (a.val + 1), t ^ j) := by ring
            _ = (1 - t ^ (a.val + 1)) / ((a.val : ℝ) + 1) := by rw [hgeom]; ring
        congr 1
        · have h0 := hγ_inc 0
          simp only [sub_zero, one_mul, zero_pow (Nat.succ_ne_zero _)] at h0
          rw [h0]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, hγ_inc]
    -- Extract a sequence `f_n` with `densityMoment A f_n → v`, pass to a convergent subsequence
    -- of `(α₀_n, β_n, z_n)` in compact `[0, B] × [0, B]^k × [0, 1]^k`:
    obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hv_mem
    have hrep_all : ∀ n, ∃ (α₀ : ℝ) (β : Fin k → ℝ) (z : Fin k → ℝ),
        0 ≤ α₀ ∧ (∀ j, 0 ≤ β j) ∧ (∀ j, z j ∈ Icc (0 : ℝ) 1) ∧
        u_seq n = α₀ • γ t₀ + ∑ j : Fin k, β j • γ (z j) := by
      intro n
      obtain ⟨f, hf, hfeq⟩ := hu_mem n
      obtain ⟨α₀, β, z, h1, h2, h3, h4⟩ := hstep_rep f hf
      exact ⟨α₀, β, z, h1, h2, h3, hfeq ▸ h4⟩
    choose α₀_seq β_seq z_seq hα₀_nn hβ_nn hz_Icc hu_rep using hrep_all
    -- Uniform bound on `α₀_seq n + ∑ j, β_seq n j ≤ (b + 1) * u_seq n a₀ ≤ B`:
    have hu0_lim : Tendsto (fun n => u_seq n a₀) atTop (𝓝 (v a₀)) :=
      (continuous_apply a₀).continuousAt.tendsto.comp hu_lim
    obtain ⟨B0, hB0_nn, hB0_le⟩ : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ n, u_seq n a₀ ≤ B0 := by
      rw [Metric.tendsto_atTop] at hu0_lim
      obtain ⟨N₀, hN₀⟩ := hu0_lim 1 zero_lt_one
      let B' := max (v a₀ + 1) (Finset.sup' (Finset.range (N₀ + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun n => u_seq n a₀)
      refine ⟨max 0 B', le_max_left _ _, fun n => ?_⟩
      by_cases hn : n < N₀ + 1
      · exact (Finset.le_sup' (f := fun n => u_seq n a₀) (Finset.mem_range.mpr hn)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · have hdist := hN₀ n (by omega)
        rw [Real.dist_eq, abs_lt] at hdist
        exact (by linarith : u_seq n a₀ ≤ v a₀ + 1).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    let B := ((b : ℝ) + 1) * B0
    have hcoeff_bdd : ∀ n, α₀_seq n ≤ B ∧ ∀ j, β_seq n j ≤ B := by
      intro n
      have ht0_Icc : t₀ ∈ Icc (0 : ℝ) 1 := by cases dir <;> simp [t₀]
      have hsum_le : ((b : ℝ) + 1)⁻¹ * (α₀_seq n + ∑ j : Fin k, β_seq n j) ≤ u_seq n a₀ := by
        rw [hu_rep n]
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
          Finset.mul_sum]
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hγ_a0_ge t₀ ht0_Icc) (hα₀_nn n)
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hγ_a0_ge _ (hz_Icc n j)) (hβ_nn n j)
      have htot : α₀_seq n + ∑ j : Fin k, β_seq n j ≤ B := by
        have hpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hsum_le.trans (hB0_le n)) hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h1
      have hsum_nn : 0 ≤ ∑ j : Fin k, β_seq n j := Finset.sum_nonneg fun j _ => hβ_nn n j
      refine ⟨by linarith, fun j => ?_⟩
      have hj := Finset.single_le_sum (fun i _ => hβ_nn n i) (Finset.mem_univ j)
      linarith [hα₀_nn n]
    let K : Set (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) :=
      Icc (0 : ℝ) B ×ˢ (Set.univ.pi fun _ => Icc (0 : ℝ) B) ×ˢ (Set.univ.pi fun _ => Icc (0 : ℝ) 1)
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc))
    have hK_mem : ∀ n, (α₀_seq n, β_seq n, z_seq n) ∈ K := fun n =>
      ⟨⟨hα₀_nn n, (hcoeff_bdd n).1⟩,
       ⟨fun j _ => ⟨hβ_nn n j, (hcoeff_bdd n).2 j⟩, fun j _ => hz_Icc n j⟩⟩
    obtain ⟨⟨α₀, β, z⟩, hK_lim, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hK_mem
    have hα₀_lim : Tendsto (fun n => α₀_seq (φ n)) atTop (𝓝 α₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hβ_lim : ∀ j, Tendsto (fun n => β_seq (φ n) j) atTop (𝓝 (β j)) := fun j =>
      (continuous_apply j).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_lim))
    have hz_lim : ∀ j, Tendsto (fun n => z_seq (φ n) j) atTop (𝓝 (z j)) := fun j =>
      (continuous_apply j).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_lim))
    have hv_lim_eq : v = α₀ • γ t₀ + ∑ j : Fin k, β j • γ (z j) := by
      have hlim1 : Tendsto (fun n => u_seq (φ n)) atTop (𝓝 v) :=
        hu_lim.comp hφ_mono.tendsto_atTop
      have hlim2 : Tendsto (fun n => u_seq (φ n)) atTop
          (𝓝 (α₀ • γ t₀ + ∑ j : Fin k, β j • γ (z j))) := by
        simp_rw [hu_rep]
        exact (hα₀_lim.smul_const _).add (tendsto_finsetSum _ fun j _ =>
          (hβ_lim j).smul (hγ_cont.continuousAt.tendsto.comp (hz_lim j)))
      exact tendsto_nhds_unique hlim1 hlim2
    -- Dot with `c`: `0 = α₀ * (L c).eval t₀ + ∑ j, β j * (L c).eval (z j)` forces `α₀ = 0`
    -- and `z j ∈ S` whenever `0 < β j`!
    have hdot_eq : α₀ * (L c).eval t₀ + ∑ j : Fin k, β j * (L c).eval (z j) = 0 := by
      have h1 : ∑ a : A, c a * v a =
          α₀ * (L c).eval t₀ + ∑ j : Fin k, β j * (L c).eval (z j) := by
        rw [hv_lim_eq]
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [hL_eval c t₀, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hL_eval c (z j), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      linarith
    have ht0_Icc : t₀ ∈ Icc (0 : ℝ) 1 := by cases dir <;> simp [t₀]
    have ht0_pos : 0 < (L c).eval t₀ :=
      lt_of_le_of_ne (hp_nn t₀ ht0_Icc) (Ne.symm fun h => ht0_not_S ((hp_zeros t₀ ht0_Icc).mp h))
    have hβ_term_nn : ∀ j : Fin k, 0 ≤ β j * (L c).eval (z j) := fun j =>
      mul_nonneg (hK_lim.2.1 j (Set.mem_univ j)).1 (hp_nn _ (hK_lim.2.2 j (Set.mem_univ j)))
    have hα₀_zero : α₀ = 0 := by
      have hsum_nn : 0 ≤ ∑ j : Fin k, β j * (L c).eval (z j) :=
        Finset.sum_nonneg fun j _ => hβ_term_nn j
      have hprod_le : α₀ * (L c).eval t₀ ≤ 0 := by linarith
      have hprod_nn : 0 ≤ α₀ * (L c).eval t₀ := mul_nonneg hK_lim.1.1 ht0_pos.le
      exact (mul_eq_zero.mp (le_antisymm hprod_le hprod_nn)).resolve_right ht0_pos.ne'
    have hz_in_S : ∀ j : Fin k, 0 < β j → z j ∈ S := by
      intro j hβpos
      have hle : β j * (L c).eval (z j) ≤ ∑ i : Fin k, β i * (L c).eval (z i) :=
        Finset.single_le_sum (fun i _ => hβ_term_nn i) (Finset.mem_univ j)
      have h0 : β j * (L c).eval (z j) = 0 := by
        have hsum0 : ∑ i : Fin k, β i * (L c).eval (z i) = 0 := by
          rw [hα₀_zero, zero_mul, zero_add] at hdot_eq; exact hdot_eq
        linarith [hβ_term_nn j]
      exact (hp_zeros (z j) (hK_lim.2.2 j (Set.mem_univ j))).mp
        ((mul_eq_zero.mp h0).resolve_left hβpos.ne')
    -- Therefore `v = ∑ s ∈ S, w s • γ s` with `w s = ∑_{j : z j = s} β j`, and since `k < S.card`,
    -- some `s₀ ∈ S` is missed by `z`, contradicting linear independence of `γ` on `S`:
    have hmiss : ∃ s₀ ∈ S, ∀ j : Fin k, z j ≠ s₀ := by
      by_contra hall; push Not at hall
      have hsub : S ⊆ Finset.univ.image z := fun s hs => by
        obtain ⟨j, hj⟩ := hall s hs
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hle : S.card ≤ k :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      omega
    obtain ⟨s₀, hs₀_mem, hs₀_miss⟩ := hmiss
    let w : ℝ → ℝ := fun s => ∑ j ∈ Finset.univ.filter (fun j : Fin k => z j = s), β j
    have hv_w : v = ∑ s ∈ S, w s • γ s := by
      rw [hv_lim_eq, hα₀_zero, zero_smul, zero_add]
      have hdrop : ∑ j : Fin k, β j • γ (z j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => 0 < β j), β j • γ (z j) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
        have hle : β j ≤ 0 := not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have h0 : β j = 0 := le_antisymm hle (hK_lim.2.1 j (Set.mem_univ j)).1
        simp [h0]
      rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (fun j hj =>
        hz_in_S j (Finset.mem_filter.mp hj).2)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfib : (Finset.univ.filter (fun j : Fin k => 0 < β j)).filter (fun j => z j = s) ⊆
          Finset.univ.filter (fun j : Fin k => z j = s) := fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ j, hj.2⟩
      have hsum_eq :
          ∑ j ∈ (Finset.univ.filter (fun j : Fin k => 0 < β j)).filter (fun j => z j = s),
          β j • γ (z j) = ∑ j ∈ Finset.univ.filter (fun j : Fin k => z j = s), β j • γ s := by
        rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]]
        refine Finset.sum_subset hfib fun j hj hnot => ?_
        have hj' := Finset.mem_filter.mp hj
        have hle : β j ≤ 0 := not_lt.mp fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, hj'.2⟩)
        have h0 : β j = 0 := le_antisymm hle (hK_lim.2.1 j (Set.mem_univ j)).1
        simp [h0]
      rw [hsum_eq, ← Finset.sum_smul]
    have hws0 : w s₀ = 0 := by
      dsimp only [w]
      have hempty : Finset.univ.filter (fun j : Fin k => z j = s₀) = ∅ := by
        ext j; simp [hs₀_miss j]
      rw [hempty, Finset.sum_empty]
    have hli := linearIndependent_of_poly_bound γ L hL_eval hL_inj hL_bound
      (hS_sub.trans Icc_subset_Ici_self) (by omega)
    have hdiff0 : ∑ s : S, (1 - w s.val) • γ s.val = 0 := by
      simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_coe_sort S (fun s => γ s), Finset.sum_coe_sort S (fun s => w s • γ s)]
      exact sub_eq_zero.mpr hv_w
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun s : S => 1 - w s.val) hdiff0
      ⟨s₀, hs₀_mem⟩
    linarith
  · -- `A.card / 2 ≤ k → monotoneStepMoments A k dir = monotoneMoments A dir`:
    intro hk
    refine Set.Subset.antisymm hsub_all fun v hv => ?_
    let t₀ : ℝ := match dir with | .decreasing => 1 | .increasing => 0
    have ht0_Icc : t₀ ∈ Icc (0 : ℝ) 1 := by cases dir <;> simp [t₀]
    let u : A → ℝ := γ t₀
    have hu0 : 0 < u a₀ := lt_of_lt_of_le (by positivity) (hγ_a0_ge t₀ ht0_Icc)
    have hC_nn : ∀ x ∈ monotoneMoments A dir, 0 ≤ x a₀ := by
      intro x hx
      have hc : IsClosed {y : A → ℝ | 0 ≤ y a₀} :=
        isClosed_le continuous_const (continuous_apply a₀)
      apply closure_minimal _ hc hx
      rintro _ ⟨f, hf, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        mul_nonneg (pow_nonneg ht.1 _) (hf.1 t ht)
    obtain ⟨lam, hlam_nn, hw_mem, hray⟩ := exists_ray_boundary hM_closed hu0 hC_nn hv
    let w := v - lam • u
    have hv_eq : v = lam • u + w := by ext a; simp [w]
    obtain ⟨c, hc_ne, hc_nn, hcw⟩ := exists_supporting_functional_of_ray_boundary
      hM_closed hM_add hM_smul hw_mem hray
    let p := L c
    have hp_ne : p ≠ 0 := hL_inj c hc_ne
    have hp_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval t := fun t ht => by
      rw [hL_eval]
      exact hc_nn _ (by rw [hcone_eq]; exact PointedCone.subset_hull ⟨t, ht, rfl⟩)
    -- Express `w ∈ PointedCone.hull ℝ (γ '' Icc 0 1)` as `∑ t ∈ T, α t • γ t` with `p.eval t = 0`:
    have hw_hull : w ∈ PointedCone.hull ℝ (γ '' Icc 0 1) := by
      change w ∈ (PointedCone.hull ℝ (γ '' Icc 0 1) : Set (A → ℝ))
      rw [← hcone_eq]; exact hw_mem
    obtain ⟨g, hg_supp, hw_sum⟩ := Submodule.mem_span_set.mp hw_hull
    let Z : Finset (A → ℝ) := g.support
    have hZ_sub_img : (Z : Set (A → ℝ)) ⊆ γ '' Icc 0 1 := hg_supp
    let α_img : (A → ℝ) → Nonneg ℝ := fun y => g y
    have hw_sum' : ∑ y ∈ Z, (α_img y : ℝ) • y = w := by
      simpa [Z, α_img, Finsupp.sum] using hw_sum
    have hw_rep : ∃ (T : Finset ℝ) (α : ℝ → ℝ), (T : Set ℝ) ⊆ Icc 0 1 ∧
        (∀ t ∈ T, 0 ≤ α t) ∧ (∀ t ∈ T, p.eval t = 0) ∧ w = ∑ t ∈ T, α t • γ t := by
      have hchoose : ∀ y ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, γ t = y := fun y hy => hZ_sub_img hy
      choose τ hτ_Icc hτ_eq using hchoose
      let Zpos := Z.filter fun y => 0 < (α_img y : ℝ)
      let T : Finset ℝ := Zpos.attach.image fun y => τ y.val (Finset.mem_filter.mp y.property).1
      let α : ℝ → ℝ := fun t =>
        ∑ y ∈ Zpos.attach.filter (fun y => τ y.val (Finset.mem_filter.mp y.property).1 = t),
          (α_img y.val : ℝ)
      have hT_Icc : (T : Set ℝ) ⊆ Icc 0 1 := by
        rintro t ht; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact hτ_Icc y.val (Finset.mem_filter.mp y.property).1
      have hα_nonneg : ∀ t ∈ T, 0 ≤ α t := fun t _ =>
        Finset.sum_nonneg fun y _ => (α_img y.val).property
      have hw_T : w = ∑ t ∈ T, α t • γ t := by
        rw [← hw_sum']
        have hdrop : ∑ y ∈ Z, (α_img y : ℝ) • y = ∑ y ∈ Zpos, (α_img y : ℝ) • y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
          have hle : (α_img y : ℝ) ≤ 0 := not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨hy, h⟩)
          have h0 : (α_img y : ℝ) = 0 := le_antisymm hle (α_img y).property
          simp [h0]
        rw [hdrop, ← Finset.sum_attach Zpos,
          ← Finset.sum_fiberwise_of_maps_to (g := fun y : Zpos =>
            τ y.val (Finset.mem_filter.mp y.property).1) (fun y _ =>
              Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_eq := (Finset.mem_filter.mp hy).2
        rw [← hy_eq, hτ_eq]
      have hT_zero : ∀ t ∈ T, p.eval t = 0 := by
        intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        have hy_pos : 0 < (α_img y.val : ℝ) := (Finset.mem_filter.mp y.property).2
        have hα_pos : 0 < α (τ y.val (Finset.mem_filter.mp y.property).1) :=
          lt_of_lt_of_le hy_pos (Finset.single_le_sum (fun (z : Zpos) _ => (α_img z.val).property)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
        have hsum0 : ∑ s ∈ T, α s * p.eval s = 0 := by
          have h1 : ∑ a : A, c a * w a = ∑ s ∈ T, α s * p.eval s := by
            rw [hw_T]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hL_eval c s, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          linarith
        have hterm0 : α (τ y.val (Finset.mem_filter.mp y.property).1) *
            p.eval (τ y.val (Finset.mem_filter.mp y.property).1) = 0 := by
          have hnn : ∀ s ∈ T, 0 ≤ α s * p.eval s := fun s hs =>
            mul_nonneg (hα_nonneg s hs) (hp_nn s (hT_Icc hs))
          have hle := Finset.single_le_sum hnn ht
          linarith [hnn _ ht]
        exact (mul_eq_zero.mp hterm0).resolve_left hα_pos.ne'
      exact ⟨T, α, hT_Icc, hα_nonneg, hT_zero, hw_T⟩
    obtain ⟨T, α, hT_Icc, hα_nn, hT_zero, hw_T⟩ := hw_rep
    have hT_idx : 2 * (T.filter (fun t => 0 < t ∧ t < 1)).card +
        (if (0 : ℝ) ∈ T then 1 else 0) + (if (1 : ℝ) ∈ T then 1 else 0) ≤ A.card - 1 :=
      (root_index_le_of_nonneg_on_Icc hp_ne
        (fun x hx => hp_nn x (Ioo_subset_Icc_self hx)) hT_zero).trans (hL_bound c hc_ne)
    -- Absorb `{t₀}` into `lam' • γ t₀`, leaving `T' = T.erase t₀` with `T'.card ≤ A.card / 2 ≤ k`:
    let T' := T.erase t₀
    let lam' := lam + if t₀ ∈ T then α t₀ else 0
    have hlam'_nn : 0 ≤ lam' :=
      add_nonneg hlam_nn (by split_ifs with h <;> [exact hα_nn t₀ h; exact le_rfl])
    have hv_split : v = lam' • γ t₀ + ∑ t ∈ T', α t • γ t := by
      rw [hv_eq, hw_T]
      dsimp only [u, lam', T']
      by_cases ht0 : t₀ ∈ T
      · rw [ite_eq_left ht0, add_smul, ← Finset.add_sum_erase T (fun t => α t • γ t) ht0]
        abel
      · rw [ite_eq_right ht0, add_zero, Finset.erase_eq_of_notMem ht0]
    have hT'_card : T'.card ≤ k := by
      have hi0 : (if (0 : ℝ) ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hi1 : (if (1 : ℝ) ∈ T then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hcard_le : T'.card ≤ A.card / 2 := by
        cases dir with
        | decreasing =>
          -- `T' ⊆ (T.filter (0 < · ∧ · < 1)) ∪ (if 0 ∈ T then {0} else ∅)`:
          have hsub : T' ⊆ T.filter (fun t => 0 < t ∧ t < 1) ∪
              (if (0 : ℝ) ∈ T then {0} else ∅) := by
            intro t ht
            have htT : t ∈ T := Finset.mem_of_mem_erase ht
            have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
            by_cases ht0 : t = 0
            · subst ht0; exact Finset.mem_union_right _ (by simp [htT])
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨htT, lt_of_le_of_ne (hT_Icc htT).1 (Ne.symm ht0),
                  lt_of_le_of_ne (hT_Icc htT).2 ht1⟩)
          have h1 : T'.card ≤ (T.filter (fun t => 0 < t ∧ t < 1)).card +
              (if (0 : ℝ) ∈ T then 1 else 0) := by
            calc T'.card ≤ (T.filter (fun t => 0 < t ∧ t < 1) ∪
                  (if (0 : ℝ) ∈ T then {0} else ∅)).card := Finset.card_le_card hsub
              _ ≤ (T.filter (fun t => 0 < t ∧ t < 1)).card +
                  (if (0 : ℝ) ∈ T then ({0} : Finset ℝ) else ∅).card := Finset.card_union_le _ _
              _ = _ := by congr 1; split_ifs <;> simp
          omega
        | increasing =>
          have hsub : T' ⊆ T.filter (fun t => 0 < t ∧ t < 1) ∪
              (if (1 : ℝ) ∈ T then {1} else ∅) := by
            intro t ht
            have htT : t ∈ T := Finset.mem_of_mem_erase ht
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
            by_cases ht1 : t = 1
            · subst ht1; exact Finset.mem_union_right _ (by simp [htT])
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨htT, lt_of_le_of_ne (hT_Icc htT).1 (Ne.symm ht0),
                  lt_of_le_of_ne (hT_Icc htT).2 ht1⟩)
          have h1 : T'.card ≤ (T.filter (fun t => 0 < t ∧ t < 1)).card +
              (if (1 : ℝ) ∈ T then 1 else 0) := by
            calc T'.card ≤ (T.filter (fun t => 0 < t ∧ t < 1) ∪
                  (if (1 : ℝ) ∈ T then {1} else ∅)).card := Finset.card_le_card hsub
              _ ≤ (T.filter (fun t => 0 < t ∧ t < 1)).card +
                  (if (1 : ℝ) ∈ T then ({1} : Finset ℝ) else ∅).card := Finset.card_union_le _ _
              _ = _ := by congr 1; split_ifs <;> simp
          omega
      omega
    -- Approximate by monotone step densities with `≤ T'.card ≤ k` cuts:
    -- For `ε ∈ (0, 1)`, shift the endpoint (`0 ↦ ε` for decreasing, `1 ↦ 1 - ε` for increasing):
    rw [hv_split]
    let shift (ε t : ℝ) : ℝ := match dir with
      | .decreasing => if t = 0 then ε else t
      | .increasing => if t = 1 then 1 - ε else t
    have hshift_Ioo : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t ∈ T', shift ε t ∈ Ioo (0 : ℝ) 1 := by
      intro ε hε0 hε1 t ht
      have htT : t ∈ T := Finset.mem_of_mem_erase ht
      have htne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
      cases dir with
      | decreasing =>
        dsimp only [shift]; split_ifs with h0
        · exact ⟨hε0, hε1⟩
        · exact ⟨lt_of_le_of_ne (hT_Icc htT).1 (Ne.symm h0), lt_of_le_of_ne (hT_Icc htT).2 htne⟩
      | increasing =>
        dsimp only [shift]; split_ifs with h1
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨lt_of_le_of_ne (hT_Icc htT).1 (Ne.symm htne), lt_of_le_of_ne (hT_Icc htT).2 h1⟩
    -- For each `ε ∈ (0, 1)`, `lam' • γ t₀ + ∑ t ∈ T', α t • γ (shift ε t)` is realized EXACTLY
    -- by a monotone step density with cuts `T'.image (shift ε)` (card `≤ T'.card ≤ k`):
    have hreal : ∀ ε : ℝ, 0 < ε → ε < 1 →
        lam' • γ t₀ + ∑ t ∈ T', α t • γ (shift ε t) ∈ monotoneStepMoments A k dir := by
      intro ε hε0 hε1
      apply subset_closure
      cases dir with
      | decreasing =>
        let g (t x : ℝ) : ℝ :=
          if x ≤ shift ε t then α t * ((shift ε t) ^ (b + 1))⁻¹ else 0
        let f (x : ℝ) : ℝ := lam' + ∑ t ∈ T', g t x
        refine ⟨f, ⟨⟨fun x _ => add_nonneg hlam'_nn (Finset.sum_nonneg fun t ht => ?_),
          T'.image (shift ε), ?_, ?_, ?_⟩,
          ⟨fun x _ => add_nonneg hlam'_nn (Finset.sum_nonneg fun t ht => ?_), ?_⟩⟩, ?_⟩
        · dsimp only [g]; split_ifs
          · exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
              (inv_nonneg.mpr (pow_nonneg (hshift_Ioo ε hε0 hε1 t ht).1.le _))
          · exact le_rfl
        · intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          exact hshift_Ioo ε hε0 hε1 t ht
        · exact Finset.card_image_le.trans hT'_card
        · intro x _ y _ hxy
          dsimp only [f]; congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only [g]
          have hmem : shift ε t ∈ T'.image (shift ε) := Finset.mem_image_of_mem _ ht
          simp [hxy _ hmem]
        · dsimp only [g]; split_ifs
          · exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
              (inv_nonneg.mpr (pow_nonneg (hshift_Ioo ε hε0 hε1 t ht).1.le _))
          · exact le_rfl
        · intro x _ y _ hxy
          dsimp only [f]
          refine add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_)
          dsimp only [g]
          by_cases hy : y ≤ shift ε t
          · simp [hy, hxy.trans hy]
          · by_cases hx : x ≤ shift ε t
            · simp only [hy, hx, ↓reduceIte]
              exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
                (inv_nonneg.mpr (pow_nonneg (hshift_Ioo ε hε0 hε1 t ht).1.le _))
            · simp [hy, hx]
        · funext a
          have hg_int : ∀ t ∈ T',
              IntervalIntegrable (fun x : ℝ => x ^ a.val * g t x) volume 0 1 := by
            intro t ht
            have hst := hshift_Ioo ε hε0 hε1 t ht
            have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                (if x ≤ shift ε t then (1 : ℝ) else 0)) volume 0 1 := by
              refine IntervalIntegrable.trans (b := shift ε t) ?_ ?_
              · exact ((continuous_pow a.val).intervalIntegrable 0 _).congr_ae
                  (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                    rw [Set.uIoc_of_le hst.1.le] at hx; simp [hx.2])
              · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                  (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                    rw [Set.uIoc_of_le hst.2.le] at hx; simp [not_le.mpr hx.1])
            have h2 := h1.const_mul (α t * ((shift ε t) ^ (b + 1))⁻¹)
            convert h2 using 1; ext x; dsimp only [g]
            by_cases hx : x ≤ shift ε t <;> simp [hx]; ring
          unfold densityMoment
          simp only [f, mul_add, Finset.mul_sum]
          have hconst_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * lam') volume 0 1 :=
            Continuous.intervalIntegrable (by fun_prop) 0 1
          have hsum_int : IntervalIntegrable
              (fun x : ℝ => ∑ t ∈ T', x ^ a.val * g t x) volume 0 1 := by
            convert IntervalIntegrable.sum _ hg_int using 1; ext x; simp [Finset.sum_apply]
          rw [intervalIntegral.integral_add hconst_int hsum_int,
            intervalIntegral.integral_finsetSum hg_int]
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, t₀]
          congr 1
          · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
              sub_zero, one_pow]
            simp only [γ, proj, momentProjection, LinearMap.pi_apply, LinearMap.smul_apply,
              LinearMap.proj_apply, smul_eq_mul, shiftedCurve, hmin0, Nat.sub_zero,
              one_pow, mul_one]
            ring
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hst := hshift_Ioo ε hε0 hε1 t ht
            have hstep := congrFun (densityMoment_decreasing_step A hA hst.1 hst.2.le) a
            rw [show γ (shift ε t) a = _ from hstep.symm]
            unfold densityMoment
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ => ?_
            dsimp only [g]; by_cases hx : x ≤ shift ε t <;> simp [hx]; ring
      | increasing =>
        let g (t x : ℝ) : ℝ :=
          if shift ε t < x then α t * (1 - shift ε t)⁻¹ else 0
        let f (x : ℝ) : ℝ := lam' + ∑ t ∈ T', g t x
        refine ⟨f, ⟨⟨fun x _ => add_nonneg hlam'_nn (Finset.sum_nonneg fun t ht => ?_),
          T'.image (shift ε), ?_, ?_, ?_⟩,
          ⟨fun x _ => add_nonneg hlam'_nn (Finset.sum_nonneg fun t ht => ?_), ?_⟩⟩, ?_⟩
        · dsimp only [g]; split_ifs
          · exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
              (inv_nonneg.mpr (by linarith [(hshift_Ioo ε hε0 hε1 t ht).2]))
          · exact le_rfl
        · intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          exact hshift_Ioo ε hε0 hε1 t ht
        · exact Finset.card_image_le.trans hT'_card
        · intro x _ y _ hxy
          dsimp only [f]; congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only [g]
          have hmem : shift ε t ∈ T'.image (shift ε) := Finset.mem_image_of_mem _ ht
          have hlt : shift ε t < x ↔ shift ε t < y := by
            rw [← not_le, ← not_le, hxy _ hmem]
          simp [hlt]
        · dsimp only [g]; split_ifs
          · exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
              (inv_nonneg.mpr (by linarith [(hshift_Ioo ε hε0 hε1 t ht).2]))
          · exact le_rfl
        · intro x _ y _ hxy
          dsimp only [f]
          refine add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_)
          dsimp only [g]
          by_cases hx : shift ε t < x
          · simp [hx, hx.trans_le hxy]
          · by_cases hy : shift ε t < y
            · simp only [hx, hy, ↓reduceIte]
              exact mul_nonneg (hα_nn t (Finset.mem_of_mem_erase ht))
                (inv_nonneg.mpr (by linarith [(hshift_Ioo ε hε0 hε1 t ht).2]))
            · simp [hx, hy]
        · funext a
          have hg_int : ∀ t ∈ T',
              IntervalIntegrable (fun x : ℝ => x ^ a.val * g t x) volume 0 1 := by
            intro t ht
            have hst := hshift_Ioo ε hε0 hε1 t ht
            have h1 : IntervalIntegrable (fun x : ℝ => x ^ a.val *
                (if shift ε t < x then (1 : ℝ) else 0)) volume 0 1 := by
              refine IntervalIntegrable.trans (b := shift ε t) ?_ ?_
              · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
                  (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                    rw [Set.uIoc_of_le hst.1.le] at hx; simp [not_lt.mpr hx.2])
              · exact ((continuous_pow a.val).intervalIntegrable _ 1).congr_ae
                  (ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => by
                    rw [Set.uIoc_of_le hst.2.le] at hx; simp [hx.1])
            have h2 := h1.const_mul (α t * (1 - shift ε t)⁻¹)
            convert h2 using 1; ext x; dsimp only [g]
            by_cases hx : shift ε t < x <;> simp [hx]; ring
          unfold densityMoment
          simp only [f, mul_add, Finset.mul_sum]
          have hconst_int : IntervalIntegrable (fun x : ℝ => x ^ a.val * lam') volume 0 1 :=
            Continuous.intervalIntegrable (by fun_prop) 0 1
          have hsum_int : IntervalIntegrable
              (fun x : ℝ => ∑ t ∈ T', x ^ a.val * g t x) volume 0 1 := by
            convert IntervalIntegrable.sum _ hg_int using 1; ext x; simp [Finset.sum_apply]
          rw [intervalIntegral.integral_add hconst_int hsum_int,
            intervalIntegral.integral_finsetSum hg_int]
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, t₀]
          congr 1
          · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero _),
              sub_zero, one_pow]
            have h0eq : γ 0 a = ((a.val : ℝ) + 1)⁻¹ := by
              have := congrFun (densityMoment_increasing_step A hA le_rfl zero_lt_one) a
              rw [show γ 0 a = _ from this.symm]
              unfold densityMoment
              have hcongr : (∫ x in (0 : ℝ)..1, x ^ a.val *
                  (if (0 : ℝ) < x then (1 - 0)⁻¹ else 0)) =
                  ∫ x in (0 : ℝ)..1, x ^ a.val := by
                refine intervalIntegral.integral_congr_ae
                  (Filter.Eventually.of_forall fun x hx => ?_)
                rw [Set.uIoc_of_le zero_le_one] at hx
                simp [hx.1, sub_zero, inv_one]
              rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow, one_div]
            rw [h0eq]; ring
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hst := hshift_Ioo ε hε0 hε1 t ht
            have hstep := congrFun (densityMoment_increasing_step A hA hst.1.le hst.2) a
            rw [show γ (shift ε t) a = _ from hstep.symm]
            unfold densityMoment
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ => ?_
            dsimp only [g]; by_cases hx : shift ε t < x <;> simp [hx]; ring
    -- Take `ε → 0⁺`: `shift ε t → t` so the moments converge to `v`:
    have hlim : Tendsto (fun ε : ℝ => lam' • γ t₀ + ∑ t ∈ T', α t • γ (shift ε t)) (𝓝[>] 0)
        (𝓝 (lam' • γ t₀ + ∑ t ∈ T', α t • γ t)) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum T' fun t _ => ?_)
      refine (hγ_cont.continuousAt.tendsto.comp ?_).const_smul (α t)
      cases dir with
      | decreasing =>
        dsimp only [shift]; split_ifs with h0
        · subst h0; exact tendsto_id.mono_left nhdsWithin_le_nhds
        · exact tendsto_const_nhds
      | increasing =>
        dsimp only [shift]; split_ifs with h1
        · subst h1
          simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
            Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 (1 - 0)))
        · exact tendsto_const_nhds
    refine isClosed_closure.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with ε (hε0 : 0 < ε) (hε1 : ε < 1)
    exact hreal ε hε0 hε1

end SparseMoment
