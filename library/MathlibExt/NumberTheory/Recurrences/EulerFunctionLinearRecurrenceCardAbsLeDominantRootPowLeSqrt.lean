/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.RoughNumberSieve
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics
import MathlibExt.NumberTheory.Padics.Strassmann

/-!
# Small values of integer linear recurrences

For a minimal nondegenerate integer recurrence with at least two distinct roots, let
`R` be the maximal root modulus. The number of indices `1 ≤ n ≤ x` at which
`|U n| ≤ R ^ (n * (1 - x ^ (-1/4)))` is bounded by a constant times `√x`.

A p-adic zero bound ensures that sufficiently many observations in a short interval
determine the recurrence state. A projection onto a dominant root bounds the size of
that state from below. Combining the estimates on intervals between consecutive squares
gives the count.

Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrence
Sequences*, Fibonacci Quarterly 62 (2024), Article 62-4/luca09162024rev2, Lemma 5.
-/

namespace MetaMathlibExt

open Polynomial

private theorem one_lt_dominant_norm {p : ℤ[X]} (hp : p.Monic) {r a b : ℂ}
    (ha : (p.map (Int.castRingHom ℂ)).IsRoot a)
    (hb : (p.map (Int.castRingHom ℂ)).IsRoot b)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (hab : ∀ m : ℕ, 0 < m → (a / b) ^ m ≠ 1)
    (hmax : ∀ z, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ ‖r‖) : 1 < ‖r‖ := by
  by_contra! hr
  have hpm := hp.map (Int.castRingHom ℂ)
  have hmeasure : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hpm.leadingCoeff, norm_one, one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left ((hmax z ((mem_roots hpm.ne_zero).mp hz)).trans hr)
  obtain ⟨i, hi, hipow⟩ := pow_eq_one_of_mahlerMeasure_eq_one hmeasure ha₀
    ((mem_roots hpm.ne_zero).mpr ha)
  obtain ⟨j, hj, hjpow⟩ := pow_eq_one_of_mahlerMeasure_eq_one hmeasure hb₀
    ((mem_roots hpm.ne_zero).mpr hb)
  apply hab (i * j) (Nat.mul_pos hi hj)
  rw [div_pow, pow_mul, hipow, one_pow, mul_comm i j, pow_mul, hjpow, one_pow, div_one]

private theorem rootMultiplicity_comp_pow {q : ℂ[X]} (hq : q ≠ 0)
    {z : ℂ} (hz : z ≠ 0) {M : ℕ} (hM : 0 < M) :
    (q.comp (X ^ M)).rootMultiplicity z = q.rootMultiplicity (z ^ M) := by
  let g : ℂ[X] := X ^ M - C (z ^ M)
  have hg0 : g ≠ 0 := (monic_X_pow_sub_C _ hM.ne').ne_zero
  have hg : g.IsRoot z := by simp [g, IsRoot.def]
  have hder : ¬ g.derivative.IsRoot z := by
    simp only [g, derivative_sub, derivative_C, sub_zero, derivative_X_pow, IsRoot.def,
      eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (pow_ne_zero _ hz)
  have hgm : g.rootMultiplicity z = 1 := by
    have hpos := (rootMultiplicity_pos hg0).mpr hg
    have hle : g.rootMultiplicity z ≤ 1 :=
      le_of_not_gt fun h => hder ((one_lt_rootMultiplicity_iff_isRoot hg0).mp h).2
    omega
  obtain ⟨q', hq', hq'dvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq (z ^ M)
  have hq'root : ¬ q'.IsRoot (z ^ M) := fun h => hq'dvd (dvd_iff_isRoot.mpr h)
  have hq'comp : ¬ (q'.comp (X ^ M)).IsRoot z := by
    simpa [IsRoot.def, eval_comp] using hq'root
  have hq'comp₀ : q'.comp (X ^ M) ≠ 0 := by
    intro h
    exact hq'comp (by simp [h, IsRoot.def])
  have hgpow (n : ℕ) : (g ^ n).rootMultiplicity z = n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg0) hg0), ih, hgm]
  nth_rw 1 [hq']
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg0) hq'comp₀),
    hgpow, rootMultiplicity_eq_zero hq'comp, add_zero]

private theorem natDegree_le_of_dvd_comp_pow {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    {M : ℕ} (hM : 0 < M)
    (hnz : ∀ z ∈ p.roots, z ≠ 0)
    (hinj : Set.InjOn (fun z : ℂ => z ^ M) {z | z ∈ p.roots})
    (hdvd : p ∣ q.comp (X ^ M)) : p.natDegree ≤ q.natDegree := by
  classical
  have hcomp : q.comp (X ^ M) ≠ 0 := by
    have hdegree : (X ^ M : ℂ[X]).natDegree ≠ 0 := by simpa using hM.ne'
    rw [← leadingCoeff_ne_zero, leadingCoeff_comp hdegree]
    simpa [leadingCoeff_ne_zero] using hq
  have hmult := (IsAlgClosed.splits p).dvd_iff_roots_le_roots hp hcomp |>.mp hdvd
  have hroots : p.roots.map (fun z => z ^ M) ≤ q.roots := by
    apply Multiset.le_iff_count.mpr
    intro w
    by_cases hw : w ∈ p.roots.map (fun z => z ^ M)
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      have hmap :
          (p.roots.map (fun z => z ^ M)).count (z ^ M) = p.roots.count z :=
        Multiset.count_map_eq_count _ _ hinj z hz
      rw [hmap, count_roots, count_roots,
        ← rootMultiplicity_comp_pow hq (hnz z hz) hM, ← count_roots, ← count_roots]
      exact Multiset.le_iff_count.mp hmult z
    · rw [Multiset.count_eq_zero.mpr hw]
      exact Nat.zero_le _
  simpa only [Multiset.card_map, (IsAlgClosed.splits p).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm] using Multiset.card_le_card hroots

private theorem recover_of_nondegenerate_pow {S : Type*} [Ring S] [Algebra ℂ S]
    {p : ℂ[X]} (hp : p.Monic) {a : S} (ha : aeval a p = 0)
    {M : ℕ} (hM : 0 < M) (hnz : ∀ z ∈ p.roots, z ≠ 0)
    (hinj : Set.InjOn (fun z : ℂ => z ^ M) {z | z ∈ p.roots}) :
    ∃ g : ℂ[X], aeval (a ^ M) g = a := by
  let x := AdjoinRoot.root p
  have hx : IsIntegral ℂ x := ⟨p, hp, by
    change aeval (AdjoinRoot.root p) p = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  let b := x ^ M
  have hb : IsIntegral ℂ b := hx.pow M
  let q := minpoly ℂ b
  have hdvd : p ∣ q.comp (X ^ M) := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq, aeval_comp, map_pow, aeval_X]
    exact minpoly.aeval ℂ b
  let instFiniteAdjoinRoot : Module.Finite ℂ (AdjoinRoot p) := hp.finite_adjoinRoot
  let B := Algebra.adjoin ℂ ({b} : Set (AdjoinRoot p))
  have hle : Module.finrank ℂ (AdjoinRoot p) ≤ Module.finrank ℂ B := by
    rw [(AdjoinRoot.powerBasis' hp).finrank, (Algebra.adjoin.powerBasis hb).finrank]
    exact natDegree_le_of_dvd_comp_pow hp.ne_zero (minpoly.ne_zero hb) hM hnz hinj hdvd
  have htop : B.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le B.toSubmodule) hle)
  have hmem : x ∈ B.toSubmodule := by rw [htop]; trivial
  change x ∈ Algebra.adjoin ℂ {b} at hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hdiv : p ∣ g.comp (X ^ M) - X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq, map_sub, aeval_comp, map_pow, aeval_X,
      sub_eq_zero]
    exact hg
  obtain ⟨f, hf⟩ := hdiv
  have hf' := congrArg (aeval a) hf
  rw [map_sub, aeval_comp, map_pow, aeval_X, map_mul, ha, zero_mul, sub_eq_zero] at hf'
  exact ⟨g, hf'⟩

open Filter Finset

private theorem padic_norm_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ_[p]) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans_lt
      (max_lt (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

private theorem padic_norm_descPochhammer_coeff (p : ℕ) [Fact p.Prime] (j i : ℕ) :
    ‖(descPochhammer ℚ_[p] j).coeff i‖ ≤ 1 := by
  rw [← descPochhammer_map (Int.castRingHom ℚ_[p]), coeff_map]
  exact Padic.norm_int_le_one _

private theorem card_zeros_choose_sum (p : ℕ) [Fact p.Prime] (k : ℕ)
    (w : ℕ → ℚ_[p]) (hw : ∀ j, ‖w j‖ ≤ 1) (hunit : ∃ j < k, ‖w j‖ = 1)
    (s : Finset ℕ)
    (hzero : ∀ t ∈ s, ∑ j ∈ range (t + 1),
      (t.choose j : ℚ_[p]) * ((p : ℚ_[p]) ^ (k + 1)) ^ j * w j = 0) :
    s.card ≤ k - 1 := by
  classical
  let L := k + s.sup id
  let δ : ℚ_[p] := (p : ℚ_[p]) ^ (k + 1)
  let r : ℝ := (p : ℝ) ^ (-((k + 1 : ℕ) * (k - 1) : ℤ))
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hr : 0 < r := zpow_pos hp₀ _
  let f : ℚ_[p][X] := ∑ j ∈ range (L + 1),
    C (δ ^ j * w j / (j.factorial : ℚ_[p])) * descPochhammer ℚ_[p] j
  have heval (t : ℕ) (ht : t ≤ L) :
      f.eval (t : ℚ_[p]) = ∑ j ∈ range (t + 1), (t.choose j : ℚ_[p]) * δ ^ j * w j := by
    simp only [f, eval_finsetSum, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
    rw [← sum_subset (range_mono (Nat.succ_le_succ ht))]
    · apply sum_congr rfl
      intro j _
      ring
    · intro j _ hj
      have h : t < j := by simpa [mem_range] using hj
      rw [descPochhammer_eval_natCast_of_lt h, mul_zero]
  have hdegree : f.natDegree ≤ L := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans
      (by simpa [descPochhammer_natDegree] using Nat.le_of_lt_succ (mem_range.mp hj))
  have hcoeff (i : ℕ) (hi : k ≤ i) : ‖f.coeff i‖ < r := by
    rw [show f.coeff i = ∑ j ∈ range (L + 1),
      (δ ^ j * w j / (j.factorial : ℚ_[p])) * (descPochhammer ℚ_[p] j).coeff i by
        simp [f]]
    apply padic_norm_sum_lt _ _ hr
    intro j _
    by_cases hij : i ≤ j
    · have hv : multiplicity p j.factorial ≤ j := by
        have hp' := (Fact.out : p.Prime).one_lt
        have hb := (Fact.out : p.Prime).sub_one_mul_multiplicity_factorial (n := j)
        calc multiplicity p j.factorial ≤ (p - 1) * multiplicity p j.factorial :=
              Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ j := hb.trans_le (Nat.sub_le _ _)
      have hfact := Padic.norm_eq_zpow_neg_valuation
        (p := p) (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j.factorial : ℚ_[p]) ≠ 0)
      rw [Padic.valuation_natCast] at hfact
      calc
        _ ≤ ‖δ ^ j / (j.factorial : ℚ_[p])‖ := by
          rw [mul_div_right_comm]
          calc
            _ ≤ ‖δ ^ j / (j.factorial : ℚ_[p]) * w j‖ := by
              rw [norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _)
                (padic_norm_descPochhammer_coeff p j i)
            _ ≤ _ := by
              rw [norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
        _ < r := by
          dsimp only [δ, r]
          rw [norm_div, ← pow_mul, Padic.norm_p_pow, hfact, ← zpow_sub₀ hp₀.ne',
            zpow_lt_zpow_iff_right₀ hp]
          push_cast
          have hkj : (k : ℤ) ≤ j := by exact_mod_cast hi.trans hij
          have hv' : (multiplicity p j.factorial : ℤ) ≤ j := by exact_mod_cast hv
          have hk : (0 : ℤ) < k := by obtain ⟨j, hj, _⟩ := hunit; exact_mod_cast (by omega : 0 < k)
          nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hkj)]
    · rw [coeff_eq_zero_of_natDegree_lt (by
        simpa [descPochhammer_natDegree] using lt_of_not_ge hij),
        mul_zero, norm_zero]
      exact hr
  obtain ⟨j₀, hj₀, hjunit⟩ := hunit
  have hlarge : ∃ i < k, r ≤ ‖f.coeff i‖ := by
    by_contra! hsmall
    have hall (i : ℕ) : ‖f.coeff i‖ < r := by
      by_cases hi : i < k
      · exact hsmall i hi
      · exact hcoeff i (by omega)
    have hvalue (t : ℕ) : ‖f.eval (t : ℚ_[p])‖ < r := by
      rw [eval_eq_sum_range]
      apply padic_norm_sum_lt _ _ hr
      intro j _
      have ht : ‖(t : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) t
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans_lt
        (hall j)
    have hscaled (j : ℕ) (hj : j < k) : ‖δ ^ j * w j‖ < r := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        have hval := hvalue j
        rw [heval j (by dsimp [L]; omega), sum_range_succ] at hval
        simp only [Nat.choose_self, Nat.cast_one, one_mul] at hval
        let a := ∑ i ∈ range j, (j.choose i : ℚ_[p]) * δ ^ i * w i
        have ha : ‖a‖ < r := by
          apply padic_norm_sum_lt _ _ hr
          intro i hi
          have hnorm : ‖(j.choose i : ℚ_[p])‖ ≤ 1 := by
            simpa using Padic.norm_int_le_one (p := p) (j.choose i)
          rw [mul_assoc, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans_lt
            (ih i (mem_range.mp hi) ((mem_range.mp hi).trans hj))
        have hsub := Padic.nonarchimedean (a + δ ^ j * w j) (-a)
        rw [norm_neg, add_neg_cancel_comm] at hsub
        exact hsub.trans_lt (max_lt hval ha)
    have hh := hscaled j₀ hj₀
    dsimp only [δ, r] at hh
    rw [norm_mul, hjunit, mul_one, ← pow_mul, Padic.norm_p_pow,
      zpow_lt_zpow_iff_right₀ hp] at hh
    push_cast at hh
    have hle : (j₀ : ℤ) ≤ (k : ℤ) - 1 := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k + 1 by positivity) (sub_nonneg.mpr hle)]
  obtain ⟨i, hi, hlarge⟩ := hlarge
  obtain ⟨j₁, hj₁, hmax⟩ := exists_max_image (range k) (fun j => ‖f.coeff j‖)
    ⟨i, mem_range.mpr hi⟩
  let inds := (range k).filter (fun j => ‖f.coeff j‖ = ‖f.coeff j₁‖)
  have hne : inds.Nonempty := ⟨j₁, mem_filter.mpr ⟨hj₁, rfl⟩⟩
  let N := inds.max' hne
  obtain ⟨hN, heq⟩ := mem_filter.mp (inds.max'_mem hne)
  have hN' := mem_range.mp hN
  have hnorm (j : ℕ) (hj : j < k) : ‖f.coeff j‖ ≤ ‖f.coeff N‖ := by
    rw [heq]
    exact hmax j (mem_range.mpr hj)
  have hNr := hlarge.trans (hnorm i hi)
  have hstrict : ∀ j > N, ‖f.coeff j‖ < ‖f.coeff N‖ := by
    intro j hj
    by_cases hjk : j < k
    · apply lt_of_le_of_ne (hnorm j hjk)
      intro he
      have hjmem : j ∈ inds := mem_filter.mpr ⟨mem_range.mpr hjk, he.trans heq⟩
      exact (not_le_of_gt hj) (inds.le_max' j hjmem)
    · exact (hcoeff j (by omega)).trans_le hNr
  have ht : Tendsto f.coeff cofinite (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(range (L + 1)).eventually_cofinite_notMem] with j hj
    exact (coeff_eq_zero_of_natDegree_lt (by
      have : L < j := by simpa [mem_range] using hj
      omega)).symm
  have hbound := Padic.strassmann_zero_bound p N f.coeff ht
    (norm_pos_iff.mp (hr.trans_le hNr))
    (fun j => if hj : j < k then hnorm j hj else (hcoeff j (by omega)).le.trans hNr)
    hstrict
  have hsub : (fun t : ℕ => (t : ℚ_[p])) '' (s : Set ℕ) ⊆
      {y : ℚ_[p] | ‖y‖ ≤ 1 ∧ ∑' m, f.coeff m * y ^ m = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by simpa using Padic.norm_int_le_one (p := p) t, ?_⟩
    have hsup : t ≤ s.sup id := le_sup (f := id) ht
    have hval := heval t (hsup.trans (Nat.le_add_left _ _))
    rw [hzero t ht] at hval
    rw [tsum_eq_sum (s := range (f.natDegree + 1))]
    · simpa [eval_eq_sum_range, mul_comm] using hval
    · intro j hj
      have hj' : f.natDegree < j := by simpa [mem_range] using hj
      rw [coeff_eq_zero_of_natDegree_lt hj', zero_mul]
  have hs := (Set.encard_le_encard hsub).trans hbound
  rw [(Nat.cast_injective (R := ℚ_[p])).encard_image, Set.encard_coe_eq_coe_finsetCard] at hs
  exact (ENat.natCast_le_natCast.mp hs).trans (by omega)

open Matrix

private theorem map_pow_mulVec_apply {ι S T : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring S] [Semiring T] (f : S →+* T) (A : Matrix ι ι S) (v : ι → S)
    (n : ℕ) (i : ι) :
    f ((A ^ n *ᵥ v) i) = ((f.mapMatrix A) ^ n *ᵥ (f ∘ v)) i := by
  rw [RingHom.map_mulVec, ← map_pow]
  rfl

private theorem norm_observation_le_one {p k : ℕ} [Fact p.Prime]
    (B : Matrix (Fin k) (Fin k) ℤ) (v : Fin k → ℚ_[p]) (i : Fin k)
    (hinit : ∀ j < k, ‖((B.map (Int.castRingHom ℚ_[p])) ^ j *ᵥ v) i‖ ≤ 1) :
    ∀ n, ‖((B.map (Int.castRingHom ℚ_[p])) ^ n *ᵥ v) i‖ ≤ 1 := by
  let f := Int.castRingHom ℚ_[p]
  let w : ℕ → ℚ_[p] := fun n => ((B.map f) ^ n *ᵥ v) i
  let E := LinearRecurrence.charpolyRecurrence (B.map f)
  have hk : E.order = k := Fintype.card_fin k
  have hsol : E.IsSolution w := by
    simpa [w, E] using LinearRecurrence.isSolution_charpolyRecurrence_dotProduct_pow_mulVec
      (B.map f) (Pi.single i 1) v
  have hc (j : Fin E.order) : ‖E.coeffs j‖ ≤ 1 := by
    change ‖-(B.map f).charpoly.coeff j.val‖ ≤ 1
    rw [Matrix.charpoly_map, coeff_map, norm_neg]
    exact Padic.norm_int_le_one _
  change ∀ n, ‖w n‖ ≤ 1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · exact hinit n hn
    have hn' : n - E.order + E.order = n := Nat.sub_add_cancel (by omega)
    rw [← hn', hsol (n - E.order)]
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact (padic_norm_sum_lt _ _ (by linarith) fun j _ => by
      rw [norm_mul]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans
        (ih (n - E.order + j) (by have := j.isLt; omega))).trans_lt hr).le

private theorem exists_pow_eq_one_add_smul {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (hA : A.det ≠ 0) :
    ∃ (p M : ℕ) (_ : p.Prime) (_ : 0 < M) (B : Matrix (Fin k) (Fin k) ℤ),
      A ^ M = 1 + (p ^ (k + 1) : ℤ) • B := by
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (A.det.natAbs + 1)
  let q := p ^ (k + 1)
  let instNeZeroPrimePower : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := Int.castRingHom (ZMod q)
  have hpabs : ¬p ∣ A.det.natAbs := fun h =>
    (not_le_of_gt (by omega : A.det.natAbs < p))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hA) h)
  have hcop : A.det.natAbs.Coprime q :=
    ((hp.coprime_iff_not_dvd.mpr hpabs).symm).pow_right _
  have hunit' : IsUnit ((A.det.natAbs : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hunit : IsUnit (A.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit (f.mapMatrix A).det
    rw [← f.map_det]
    change IsUnit ((A.det : ℤ) : ZMod q)
    rcases Int.natAbs_eq A.det with h | h
    · rw [h, Int.cast_natCast]
      exact hunit'
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact hunit'.neg
  obtain ⟨u, hu⟩ := hunit
  let M := orderOf u
  have hM : 0 < M := (isOfFinOrder_of_finite u).orderOf_pos
  have hmap : (A ^ M).map f = 1 := by
    change (f.mapMatrix) (A ^ M) = 1
    rw [map_pow]
    change (A.map f) ^ M = 1
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hdiv (i j : Fin k) : (q : ℤ) ∣ (A ^ M - 1) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change ((A ^ M - 1).map f) i j = 0
    change ((f.mapMatrix) (A ^ M - 1)) i j = 0
    simp [map_sub, hmap]
  choose b hb using hdiv
  refine ⟨p, M, hp, hM, Matrix.of b, ?_⟩
  ext i j
  have h := hb i j
  change (A ^ M) i j - (1 : Matrix (Fin k) (Fin k) ℤ) i j = (q : ℤ) * b i j at h
  exact sub_eq_iff_eq_add'.mp h

private theorem card_zero_observations {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℤ) (i : Fin k) (hA : A.det ≠ 0)
    (hobs : ∀ M > 0, ∀ v : Fin k → ℚ, v ≠ 0 →
      ∃ t : ℕ, (((A.map (Int.castRingHom ℚ)) ^ (M * t)) *ᵥ v) i ≠ 0) :
    ∃ D : ℕ, ∀ (v : Fin k → ℚ), v ≠ 0 → ∀ s : Finset ℕ,
      (∀ n ∈ s, (((A.map (Int.castRingHom ℚ)) ^ n) *ᵥ v) i = 0) → s.card ≤ D := by
  classical
  obtain ⟨p, M, hp, hM, B, hB⟩ := exists_pow_eq_one_add_smul A hA
  let instFactPrime : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom ℚ_[p]
  let g := Rat.castHom ℚ_[p]
  let Aq := A.map (Int.castRingHom ℚ)
  let Ap := A.map f
  let Bp := B.map f
  let δ : ℚ_[p] := (p : ℚ_[p]) ^ (k + 1)
  have hAp : Ap ^ M = 1 + δ • Bp := by
    have h := congrArg f.mapMatrix hB
    rw [map_pow, map_add, map_one] at h
    refine h.trans (congrArg (1 + ·) ?_)
    ext i j
    change f (((p ^ (k + 1) : ℤ) • B) i j) = (δ • Bp) i j
    simp [f, Bp, δ, Matrix.smul_apply, smul_eq_mul]
  refine ⟨(k - 1) * M, fun v hv s hs => ?_⟩
  have hf (n : ℕ) (_ : n ∈ s) : n % M ∈ range M := mem_range.mpr (Nat.mod_lt n hM)
  have hcard := card_le_mul_card_image_of_maps_to (f := (· % M)) hf (k - 1)
  rw [card_range] at hcard
  apply hcard
  intro a ha
  let vq := Aq ^ a *ᵥ v
  have hvq : vq ≠ 0 := by
    apply fun h => hv ?_
    have hunit : IsUnit (Aq ^ a) :=
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (by
          change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
          rw [← RingHom.map_det]
          exact Int.cast_ne_zero.mpr hA))).pow a
    exact Matrix.mulVec_injective_of_isUnit hunit (h.trans (Matrix.mulVec_zero _).symm)
  let vp := g ∘ vq
  have hmap (n : ℕ) : g ((Aq ^ n *ᵥ vq) i) = (Ap ^ n *ᵥ vp) i := by
    have he : g.mapMatrix Aq = Ap := by
      change Aq.map g = Ap
      rw [Matrix.map_map]
      rfl
    rw [map_pow_mulVec_apply, he]
  have hex (t : ℕ) (vp' : Fin k → ℚ_[p]) :
      (Ap ^ (M * t) *ᵥ vp') i =
        ∑ j ∈ range (t + 1), (t.choose j : ℚ_[p]) * δ ^ j * (Bp ^ j *ᵥ vp') i := by
    rw [pow_mul, hAp, add_comm, (Commute.one_right _).add_pow t, sum_mulVec]
    simp [Finset.sum_apply, smul_pow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.natCast_mulVec, Matrix.mulVec_smul, smul_eq_mul, mul_assoc, mul_left_comm]
  let w : ℕ → ℚ_[p] := fun j => (Bp ^ j *ᵥ vp) i
  have hnz : ∃ j < k, w j ≠ 0 := by
    by_contra! hz
    let E := LinearRecurrence.charpolyRecurrence Bp
    have hw : E.IsSolution w := by
      simpa [w, E] using LinearRecurrence.isSolution_charpolyRecurrence_dotProduct_pow_mulVec
        Bp (Pi.single i 1) vp
    have hz' : ∀ j, w j = 0 := by
      have h := E.eq_iff_eqOn_range_order w 0 hw (E.solSpace.zero_mem)
      exact congrFun (h.mpr fun j hj => hz j (by
        simpa [E, LinearRecurrence.charpolyRecurrence] using Finset.mem_range.mp hj))
    obtain ⟨t, ht⟩ := hobs M hM vq hvq
    apply ht
    apply g.injective
    rw [map_zero, hmap, hex]
    apply Finset.sum_eq_zero
    intro j _
    change _ * w j = 0
    rw [hz' j, mul_zero]
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range k) (fun j => ‖w j‖)
    (by obtain ⟨l, hl, _⟩ := hnz; exact ⟨l, mem_range.mpr hl⟩)
  have hj₀ : w j ≠ 0 := by
    obtain ⟨l, hl, hl₀⟩ := hnz
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hl₀).trans_le (hmax l (mem_range.mpr hl)))
  let v' := (w j)⁻¹ • vp
  let w' : ℕ → ℚ_[p] := fun j => (Bp ^ j *ᵥ v') i
  have hscale (l : ℕ) : w' l = (w j)⁻¹ * w l := by
    simp [w', v', w, mulVec_smul, smul_eq_mul]
  have hnorm : ∀ l, ‖w' l‖ ≤ 1 := by
    apply norm_observation_le_one B v' i
    intro l hl
    change ‖w' l‖ ≤ 1
    rw [hscale, norm_mul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_one (norm_pos_iff.mpr hj₀)).mpr (hmax l (mem_range.mpr hl))
  have hj' : ‖w' j‖ = 1 := by rw [hscale, inv_mul_cancel₀ hj₀, norm_one]
  let s' := s.filter (fun n => n % M = a)
  let t' := s'.image (fun n => n / M)
  have htcard : t'.card = s'.card := by
    apply card_image_of_injOn
    intro n hn m hm he
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    change n / M = m / M at he
    exact ((Nat.mod_add_div n M).symm.trans
      (by rw [hn', hm', he])).trans (Nat.mod_add_div m M)
  change s'.card ≤ k - 1
  rw [← htcard]
  apply card_zeros_choose_sum p k w' hnorm ⟨j, mem_range.mp hj, hj'⟩
  intro t ht
  obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
  obtain ⟨hn, hmod⟩ := mem_filter.mp hn
  have hadd : a + M * (n / M) = n := hmod ▸ Nat.mod_add_div n M
  have hzq : (Aq ^ (M * (n / M)) *ᵥ vq) i = 0 := by
    dsimp only [vq]
    rw [mulVec_mulVec, ← pow_add, add_comm, hadd]
    exact hs n hn
  have hzp : (Ap ^ (M * (n / M)) *ᵥ vp) i = 0 := by rw [← hmap, hzq, map_zero]
  change ∑ j ∈ range (n / M + 1), (Nat.choose (n / M) j : ℚ_[p]) *
    δ ^ j * w' j = 0
  rw [← hex]
  simp [v', mulVec_smul, hzp]

private def advance (K : Type*) [CommRing K] : Module.End K (ℕ → K) where
  toFun u n := u (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem advance_pow_apply {K : Type*} [CommRing K] (u : ℕ → K) (j n : ℕ) :
    ((advance K) ^ j) u n = u (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((advance K) ^ j) u (n + 1) = _
    rw [ih]
    congr 1
    omega

private theorem apply_polynomial_advance {K : Type*} [CommRing K] (u : ℕ → K) (p : K[X])
    (n L : ℕ) (hL : p.natDegree < L) :
    aeval (advance K) p u n = ∑ j ∈ range L, p.coeff j * u (n + j) := by
  have h := p.as_sum_range' L hL
  conv_lhs => rw [h]
  simp [map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one,
    advance_pow_apply, Finset.sum_apply, smul_eq_mul]

private theorem charPoly_advance {K : Type*} [CommRing K] (E : _root_.LinearRecurrence K)
    (u : ℕ → K) : aeval (advance K) E.charPoly u = 0 ↔ E.IsSolution u := by
  simp only [_root_.LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, one_smul]
  constructor
  · intro h n
    have hn := congrFun h n
    simpa [advance_pow_apply, Finset.sum_apply, sub_eq_zero, smul_eq_mul] using hn
  · intro h
    funext n
    simpa [advance_pow_apply, Finset.sum_apply, sub_eq_zero, smul_eq_mul] using h n

private def recurrenceOf {K : Type*} [CommRing K] (p : K[X]) : _root_.LinearRecurrence K :=
  ⟨p.natDegree, fun j => -p.coeff j⟩

private theorem recurrenceOf_charPoly {K : Type*} [CommRing K] [Nontrivial K] {p : K[X]}
    (hp : p.Monic) : (recurrenceOf p).charPoly = p := by
  have h := p.as_sum_range
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range, coeff_natDegree, hp.leadingCoeff] at h
  rw [_root_.LinearRecurrence.charPoly]
  simp only [recurrenceOf, monomial_neg, sum_neg_distrib, sub_neg_eq_add]
  exact (add_comm _ _).trans h.symm

private theorem min_order_excludes_rat_annihilator (E : _root_.LinearRecurrence ℤ)
    (u : ℕ → ℤ) (hu : E.IsSolution u)
    (hmin : ∀ E' : _root_.LinearRecurrence ℤ, E'.IsSolution u → E.order ≤ E'.order)
    {q : ℚ[X]} (hq₀ : q ≠ 0) (hq : q.natDegree < E.order)
    (hann : aeval (advance ℚ) q (fun n => (u n : ℚ)) = 0) : False := by
  classical
  let uq : ℕ → ℚ := fun n => u n
  let P := E.charPoly.map (Int.castRingHom ℚ)
  let A := aeval (R := ℚ) (advance ℚ)
  have hP : A P uq = 0 := by
    let E' : _root_.LinearRecurrence ℚ := ⟨E.order, fun j => E.coeffs j⟩
    have hchar : E'.charPoly = P := by
      simp [P, E', _root_.LinearRecurrence.charPoly, Polynomial.map_sub,
        Polynomial.map_sum, map_monomial]
    change aeval (advance _) P _ = 0
    rw [← hchar, charPoly_advance]
    intro n
    dsimp [E', uq]
    exact_mod_cast hu n
  let good (n : ℕ) := ∃ f : ℚ[X], f.Monic ∧ f.natDegree = n ∧ A f uq = 0
  have hq' : good q.natDegree := by
    refine ⟨C q.leadingCoeff⁻¹ * q, ?_, ?_, ?_⟩
    · simpa [mul_comm] using monic_mul_leadingCoeff_inv hq₀
    · rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq₀))]
    · rw [map_mul, mul_apply_eq_comp, show A q uq = 0 from hann, map_zero]
  have hex : ∃ n, good n := ⟨_, hq'⟩
  obtain ⟨g, hgm, hgd, hgz⟩ := Nat.find_spec hex
  have hdiv : g ∣ P := by
    apply (modByMonic_eq_zero_iff_dvd hgm).mp
    by_contra hrem
    let r := P %ₘ g
    have hr : A r uq = 0 := by
      dsimp only [r]
      rw [modByMonic_eq_sub_mul_div, mul_comm g, map_sub, map_mul]
      simp [mul_apply_eq_comp, hgz, hP]
    have hgood : good r.natDegree := by
      refine ⟨C r.leadingCoeff⁻¹ * r, ?_, ?_, ?_⟩
      · simpa [mul_comm] using monic_mul_leadingCoeff_inv hrem
      · rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hrem))]
      · simp [map_mul, mul_apply_eq_comp, hr]
    have hlt : r.natDegree < g.natDegree := by
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by
        rw [← degree_eq_natDegree hgm.ne_zero]
        exact degree_modByMonic_lt _ hgm)
    exact (not_lt_of_ge (Nat.find_min' hex hgood)) (hgd ▸ hlt)
  obtain ⟨gZ, hgZ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ E.charPoly_monic hdiv
  rw [hgm.leadingCoeff, C_1, mul_one] at hgZ
  change gZ.map (Int.castRingHom ℚ) = g at hgZ
  have hZm : gZ.Monic := (Int.castRingHom ℚ).injective_int.monic_map_iff.mpr (hgZ ▸ hgm)
  have hd : gZ.natDegree = g.natDegree := by rw [← hgZ, hZm.natDegree_map]
  have hsol : (recurrenceOf gZ).IsSolution u := by
    rw [← charPoly_advance, recurrenceOf_charPoly hZm]
    funext n
    have h := congrFun hgz n
    rw [← hgZ] at h
    rw [apply_polynomial_advance _ _ _ _ (Nat.lt_succ_self gZ.natDegree)]
    rw [apply_polynomial_advance _ _ _ (gZ.natDegree + 1)
      (by rw [hZm.natDegree_map]; omega)] at h
    simp only [coeff_map] at h
    change ∑ j ∈ range (gZ.natDegree + 1), (gZ.coeff j : ℚ) * (u (n + j) : ℚ) = 0 at h
    change ∑ j ∈ range (gZ.natDegree + 1), gZ.coeff j * u (n + j) = 0
    exact_mod_cast h
  have hbad := hmin (recurrenceOf gZ) hsol
  change E.order ≤ gZ.natDegree at hbad
  rw [hd, hgd] at hbad
  exact (not_lt_of_ge hbad) ((Nat.find_min' hex hq').trans_lt hq)

private theorem minimal_hankel_det_ne_zero (E : _root_.LinearRecurrence ℤ)
    (hk : 0 < E.order) (u : ℕ → ℤ) (hu : E.IsSolution u)
    (hmin : ∀ E' : _root_.LinearRecurrence ℤ, E'.IsSolution u → E.order ≤ E'.order) :
    (Matrix.of fun i j : Fin E.order => u (i + j)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let q := ofFn E.order (fun j => (v j : ℚ))
  have hcoeff (j : Fin E.order) : q.coeff j = (v j : ℚ) :=
    ofFn_coeff_eq_val_of_lt _ j.isLt
  have hq₀ : q ≠ 0 := by
    intro h
    apply hv
    funext j
    have h' := hcoeff j
    rw [h, coeff_zero] at h'
    exact_mod_cast h'.symm
  have hdeg : q.natDegree < E.order := ofFn_natDegree_lt hk _
  let V : ℕ → ℚ := fun n => ∑ j : Fin E.order, (v j : ℚ) * (u (n + j) : ℚ)
  let Eq : _root_.LinearRecurrence ℚ := ⟨E.order, fun j => E.coeffs j⟩
  have huq : Eq.IsSolution (fun n => (u n : ℚ)) := fun n => by
    dsimp [Eq]
    exact_mod_cast hu n
  have hV' : (∑ j : Fin E.order, (v j : ℚ) • fun n => (u (n + j) : ℚ)) ∈ Eq.solSpace := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact (Eq.is_sol_iff_mem_solSpace _).mp (fun n => by
      simpa [add_right_comm n _ j.val] using huq (n + j))
  have hV : V ∈ Eq.solSpace := by
    convert hV' using 1
    funext n
    simp [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hVz : V = 0 := by
    apply (Eq.eq_iff_eqOn_range_order V 0 hV (Eq.solSpace.zero_mem)).mpr
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hz := congrFun hv0 ⟨n, hn'⟩
    change (∑ j : Fin E.order, u (n + j) * v j) = 0 at hz
    dsimp [V]
    simp_rw [mul_comm (↑(v _) : ℚ)]
    exact_mod_cast hz
  apply min_order_excludes_rat_annihilator E u hu hmin hq₀ hdeg
  funext n
  rw [apply_polynomial_advance _ _ _ _ hdeg, ← Fin.sum_univ_eq_sum_range]
  simpa [hcoeff, V] using congrFun hVz n

private theorem charPoly_companion_aeval {K : Type*} [CommRing K]
    (E : _root_.LinearRecurrence K) :
    aeval (LinearRecurrence.companionMatrix E) E.charPoly = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let u := E.mkSol v
  have he (n : ℕ) : LinearRecurrence.companionMatrix E ^ n *ᵥ v =
      fun i : Fin E.order => u (n + i) := by
    rw [← LinearRecurrence.companionMatrix_pow_mulVec_of_isSolution E (E.is_sol_mkSol v)]
    congr 1
    exact (funext (E.mkSol_eq_init v)).symm
  ext i
  simp only [_root_.LinearRecurrence.charPoly, map_sub, map_sum, aeval_monomial,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_smul, one_mul, sub_mulVec,
    sum_mulVec, smul_mulVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, he,
    smul_eq_mul]
  rw [zero_mulVec, Pi.zero_apply, sub_eq_zero]
  simpa [u, add_comm, add_left_comm] using E.is_sol_mkSol v i.val

private theorem companion_det_ne_zero (E : _root_.LinearRecurrence ℤ) (hk : 0 < E.order)
    (h₀ : ¬ (E.charPoly.map (Int.castRingHom ℂ)).IsRoot 0) :
    (LinearRecurrence.companionMatrix E).det ≠ 0 := by
  let A := LinearRecurrence.companionMatrix E
  let i₀ : Fin E.order := ⟨0, hk⟩
  have hc : E.coeffs i₀ ≠ 0 := by
    intro h
    apply h₀
    simp only [IsRoot.def, eval_map, _root_.LinearRecurrence.charPoly, eval₂_sub,
      eval₂_monomial, eval₂_finsetSum, map_one, zero_pow hk.ne', one_mul, zero_sub, neg_eq_zero]
    apply sum_eq_zero
    intro i _
    by_cases hi : i = i₀
    · simp [hi, h]
    · rw [zero_pow (fun hz => hi (Fin.ext hz)), mul_zero]
  intro h
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h := LinearRecurrence.companionMatrix_mulVec E v
  rw [hAv] at h
  have hn : ∀ j : Fin E.order, 0 < j.val → v j = 0 := by
    intro j hj
    let i : Fin E.order := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 < E.order := by dsimp [i]; omega
    have he : (⟨i.val + 1, hi⟩ : Fin E.order) = j := Fin.ext (by dsimp [i]; omega)
    have h' := congrFun h i
    change (0 : ℤ) = (if h' : i.val + 1 < E.order then v ⟨i.val + 1, h'⟩
      else ∑ a, E.coeffs a * v a) at h'
    rwa [dite_eq_left hi, he, eq_comm] at h'
  have hl : ∑ j : Fin E.order, E.coeffs j * v j = 0 := by
    let i : Fin E.order := ⟨E.order - 1, by omega⟩
    have h' := congrFun h i
    change (0 : ℤ) = (if h' : i.val + 1 < E.order then v ⟨i.val + 1, h'⟩
      else ∑ a, E.coeffs a * v a) at h'
    rwa [dite_eq_right (by dsimp [i]; omega), eq_comm] at h'
  have hv₀ : v i₀ = 0 := by
    rw [sum_eq_single i₀] at hl
    · exact (mul_eq_zero.mp hl).resolve_left hc
    · intro j _ hj
      rw [hn j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))), mul_zero]
    · simp
  apply hv
  funext j
  by_cases hj : j.val = 0
  · have he : j = i₀ := Fin.ext hj
    simpa [he] using hv₀
  · exact hn j (Nat.pos_of_ne_zero hj)

private theorem map_companionMatrix {K : Type*} [CommRing K] (f : ℤ →+* K)
    (E : _root_.LinearRecurrence ℤ) :
    (LinearRecurrence.companionMatrix E).map f =
      LinearRecurrence.companionMatrix (⟨E.order, f ∘ E.coeffs⟩ : _root_.LinearRecurrence K) := by
  ext i j
  simp only [Matrix.map_apply, LinearRecurrence.companionMatrix_apply, Function.comp_apply]
  split_ifs <;> simp

private theorem companion_detects_on_progression (E : _root_.LinearRecurrence ℤ)
    (hk : 0 < E.order)
    (hnd : ∀ α β : ℂ, (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α →
      (E.charPoly.map (Int.castRingHom ℂ)).IsRoot β →
      α ≠ 0 ∧ (α ≠ β → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1))
    (M : ℕ) (hM : 0 < M) (v : Fin E.order → ℚ) (hv : v ≠ 0) :
    ∃ t : ℕ, (((LinearRecurrence.companionMatrix E).map (Int.castRingHom ℚ)) ^
      (M * t) *ᵥ v) ⟨0, hk⟩ ≠ 0 := by
  by_contra! hzero
  let E' : _root_.LinearRecurrence ℂ := ⟨E.order, fun j => E.coeffs j⟩
  let A := LinearRecurrence.companionMatrix E'
  let P := E.charPoly.map (Int.castRingHom ℂ)
  let w : Fin E.order → ℂ := fun j => (v j : ℂ)
  let i : Fin E.order := ⟨0, hk⟩
  have hP : E'.charPoly = P := by
    simp [P, E', _root_.LinearRecurrence.charPoly, Polynomial.map_sub,
      Polynomial.map_sum, map_monomial]
  have hAz : aeval A P = 0 := by rw [← hP]; exact charPoly_companion_aeval E'
  have hp := E.charPoly_monic.map (Int.castRingHom ℂ)
  have hnz (z : ℂ) (hz : z ∈ P.roots) : z ≠ 0 :=
    (hnd z z ((mem_roots hp.ne_zero).mp hz) ((mem_roots hp.ne_zero).mp hz)).1
  have hinj : Set.InjOn (fun z : ℂ => z ^ M) {z | z ∈ P.roots} := by
    intro a ha b hb h
    by_contra hn
    apply (hnd a b ((mem_roots hp.ne_zero).mp ha) ((mem_roots hp.ne_zero).mp hb)).2 hn M hM
    change a ^ M = b ^ M at h
    rw [div_pow, h, div_self (pow_ne_zero _ (hnz b hb))]
  obtain ⟨g, hg⟩ := recover_of_nondegenerate_pow hp hAz hM hnz hinj
  have hwz (t : ℕ) : ((A ^ M) ^ t *ᵥ w) i = 0 := by
    rw [← pow_mul]
    let f := Rat.castHom ℂ
    let A' := (Int.castRingHom ℚ).mapMatrix (LinearRecurrence.companionMatrix E)
    have he : f.mapMatrix A' = A := by
      change (((LinearRecurrence.companionMatrix E).map (Int.castRingHom ℚ)).map f) = A
      rw [Matrix.map_map]
      exact map_companionMatrix (Int.castRingHom ℂ) E
    change (A ^ (M * t) *ᵥ (f ∘ v)) i = 0
    rw [← he, ← map_pow_mulVec_apply]
    exact (congrArg f (hzero t)).trans (map_zero f)
  have ho (q : ℂ[X]) : (aeval (A ^ M) q *ᵥ w) i = 0 := by
    conv_lhs => rw [q.as_sum_range]
    simp [map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      sum_mulVec, smul_mulVec, Finset.sum_apply, hwz]
  have ho' (n : ℕ) : (A ^ n *ᵥ w) i = 0 := by simpa [map_pow, hg] using ho (g ^ n)
  apply hv
  funext j
  have hj := (LinearRecurrence.isSolution_iff_forall_eq_companionMatrix_pow_mulVec E' hk
    (E'.mkSol w)).mp (E'.is_sol_mkSol w) j.val
  rw [show (fun l : Fin E'.order => E'.mkSol w l) = w from funext (E'.mkSol_eq_init w),
    E'.mkSol_eq_init w j] at hj
  change v j = 0
  have h : (v j : ℂ) = 0 := hj.trans (ho' j)
  exact_mod_cast h

private theorem dominant_controls_window (E : _root_.LinearRecurrence ℤ)
    (hk : 0 < E.order) (u : ℕ → ℤ) (hu : E.IsSolution u)
    (hmin : ∀ E' : _root_.LinearRecurrence ℤ, E'.IsSolution u → E.order ≤ E'.order)
    {α : ℂ} (hα : (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, ∀ b : ℝ, 0 ≤ b →
      (∀ i : Fin E.order, ‖u (m + i)‖ ≤ b) → ‖α‖ ^ m ≤ L * b := by
  let P := E.charPoly.map (Int.castRingHom ℂ)
  have hP : P.Monic := E.charPoly_monic.map (Int.castRingHom ℂ)
  have hdP : P.natDegree = E.order := by
    rw [E.charPoly_monic.natDegree_map, ← Nat.cast_inj (R := WithBot ℕ),
      ← degree_eq_natDegree E.charPoly_monic.ne_zero, E.charPoly_degree_eq_order]
  have hα' : P.IsRoot α := hα
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hα'
  have hQ₀ : Q ≠ 0 := fun h => hP.ne_zero (by rw [hQ, h, mul_zero])
  have hdQ : Q.natDegree < E.order := by
    rw [← hdP, hQ, natDegree_mul (monic_X_sub_C α).ne_zero hQ₀, natDegree_X_sub_C]
    omega
  let uc : ℕ → ℂ := fun n => u n
  let W := aeval (advance ℂ) Q uc
  have hu' : aeval (advance ℂ) P uc = 0 := by
    let E' : _root_.LinearRecurrence ℂ := ⟨E.order, fun j => E.coeffs j⟩
    have hchar : E'.charPoly = P := by
      simp [P, E', _root_.LinearRecurrence.charPoly, Polynomial.map_sub,
        Polynomial.map_sum, map_monomial]
    rw [← hchar, charPoly_advance]
    intro n
    dsimp [E', uc]
    exact_mod_cast hu n
  have hW (n : ℕ) : W (n + 1) = α * W n := by
    rw [hQ, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C] at hu'
    have h := congrFun hu' n
    simpa [W, advance, Algebra.algebraMap_eq_smul_one, sub_eq_zero, smul_eq_mul] using h
  have hpow (n : ℕ) : W n = α ^ n * W 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hW, ih, pow_succ', mul_assoc]
  have hW₀ : W 0 ≠ 0 := by
    intro hzero
    let H : Matrix (Fin E.order) (Fin E.order) ℤ := of fun i j => u (i + j)
    let v : Fin E.order → ℂ := fun j => Q.coeff j
    have hv : v ≠ 0 := by
      intro h
      exact leadingCoeff_ne_zero.mpr hQ₀ (congrFun h ⟨Q.natDegree, hdQ⟩)
    have hHv : H.map (Int.castRingHom ℂ) *ᵥ v = 0 := by
      funext i
      have h := hpow i.val
      rw [hzero, mul_zero] at h
      change aeval (advance ℂ) Q uc i.val = 0 at h
      rw [apply_polynomial_advance _ _ _ _ hdQ, ← Fin.sum_univ_eq_sum_range] at h
      simpa [H, v, uc, mulVec, dotProduct, mul_comm] using h
    have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hHv⟩
    change ((Int.castRingHom ℂ).mapMatrix H).det = 0 at hdet
    rw [← (Int.castRingHom ℂ).map_det] at hdet
    exact minimal_hankel_det_ne_zero E hk u hu hmin (Int.cast_eq_zero.mp hdet)
  let S : ℝ := ∑ i : Fin E.order, ‖Q.coeff i‖
  have hS : 0 ≤ S := sum_nonneg fun i _ => norm_nonneg _
  refine ⟨(S + 1) / ‖W 0‖, div_pos (by linarith) (norm_pos_iff.mpr hW₀), ?_⟩
  intro m b hb h
  have hbound : ‖W m‖ ≤ S * b := by
    dsimp only [W]
    rw [apply_polynomial_advance _ _ _ _ hdQ, ← Fin.sum_univ_eq_sum_range]
    apply (norm_sum_le _ _).trans
    dsimp only [S]
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [uc, Int.norm_eq_abs] using h i) (norm_nonneg _)
  rw [hpow m, norm_mul, norm_pow] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hW₀)]
  exact hbound.trans (by nlinarith)

open scoped Matrix.Norms.Operator

private theorem norm_det_le_of_entries {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    {D : ℝ} (h : ∀ i j, ‖A i j‖ ≤ D) : ‖A.det‖ ≤ k.factorial * D ^ k := by
  classical
  rw [det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), D ^ k := by
      apply sum_le_sum
      intro σ _
      have hprod : ‖∏ i, A (σ i) i‖ ≤ D ^ k := by
        apply (Finset.norm_prod_le _ _).trans
        simpa using Finset.prod_le_prod₀ (s := (univ : Finset (Fin k)))
          (fun i _ => norm_nonneg (A (σ i) i)) (fun i _ => h (σ i) i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
        simpa only [he, Units.neg_smul, one_smul, norm_neg] using hprod
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem norm_mulVec_of_entries {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℤ) (v : κ → ℤ) {D T : ℝ} (hD : 0 ≤ D)
    (hM : ∀ i j, ‖M i j‖ ≤ D) (hv : ∀ i, ‖v i‖ ≤ T) (i : ι) :
    ‖(M *ᵥ v) i‖ ≤ Fintype.card κ * (D * T) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : κ, D * T := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hM i j) (hv j) (norm_nonneg _) hD
    _ = _ := by simp [nsmul_eq_mul]

private theorem bound_state_from_observations {k : ℕ} (i₀ : Fin k)
    (A : Matrix (Fin k) (Fin k) ℤ) (D : ℕ)
    (hzero : ∀ (v : Fin k → ℚ), v ≠ 0 → ∀ s : Finset ℕ,
      (∀ n ∈ s, (((A.map (Int.castRingHom ℚ)) ^ n) *ᵥ v) i₀ = 0) → s.card ≤ D) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (s : Finset ℕ) (d : ℕ), D < s.card →
      (∀ n ∈ s, n ≤ d) → ∀ (v : Fin k → ℤ) (b : ℝ), 0 ≤ b →
      (∀ n ∈ s, ‖(A ^ n *ᵥ v) i₀‖ ≤ b) → ∀ i, ‖v i‖ ≤
        (k : ℝ) * k.factorial * H ^ ((d + 1) * (k + 1)) * b := by
  classical
  let instNonemptyFin : Nonempty (Fin k) := ⟨i₀⟩
  let K := max 1 ‖A‖
  have hK : 1 ≤ K := le_max_left _ _
  let H := (D + 1 : ℝ) * K ^ 2
  have hD₁ : 1 ≤ (D : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg D)
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hD₁ (one_le_pow₀ hK)
  refine ⟨H, hH, fun s d hs hd v b hb hv i => ?_⟩
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hs)
  let M : Matrix t (Fin k) ℤ := of fun n j => (A ^ (n : ℕ)) i₀ j
  let G := Mᵀ * M
  have hM_apply (w : Fin k → ℤ) (n : t) : (M *ᵥ w) n = (A ^ (n : ℕ) *ᵥ w) i₀ := rfl
  have hdet : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw, hGw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hMw : M *ᵥ w = 0 := by
      have h' := congrArg (dotProduct w) hGw
      rwa [dotProduct_zero, ← mulVec_mulVec, dotProduct_transpose_mulVec,
        dotProduct_self_eq_zero] at h'
    let wq : Fin k → ℚ := fun i => w i
    have hwq : wq ≠ 0 := by
      intro h
      apply hw
      funext j
      have h' := congrFun h j
      change (w j : ℚ) = 0 at h'
      exact_mod_cast h'
    have hzeros n (hn : n ∈ t) :
        (((A.map (Int.castRingHom ℚ)) ^ n) *ᵥ wq) i₀ = 0 := by
      have h := congrFun hMw ⟨n, hn⟩
      rw [hM_apply] at h
      change (((Int.castRingHom ℚ).mapMatrix A) ^ n *ᵥ
        (Int.castRingHom ℚ ∘ w)) i₀ = 0
      rw [← map_pow_mulVec_apply, h, Pi.zero_apply, map_zero]
    have hle := hzero wq hwq t hzeros
    omega
  let m := H ^ (d + 1)
  have hm : 1 ≤ m := one_le_pow₀ hH
  have hM (n : t) (j : Fin k) : ‖M n j‖ ≤ K ^ d := by
    have hentry (S : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) : ‖S i j‖ ≤ ‖S‖ := by
      rw [linfty_opNorm_def]
      have hsum : ‖S i j‖₊ ≤ ∑ l, ‖S i l‖₊ :=
        single_le_sum (f := fun l => ‖S i l‖₊) (fun _ _ => zero_le) (mem_univ j)
      exact_mod_cast hsum.trans (Finset.le_sup (f := fun i => ∑ l, ‖S i l‖₊) (mem_univ i))
    exact (hentry _ _ _).trans ((norm_pow_le _ _).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ hK (hd _ (ht n.property)))))
  have hn : (Fintype.card t : ℝ) * (K ^ d * K ^ d) ≤ m := by
    rw [Fintype.card_coe, htc, ← mul_pow, ← sq K]
    change (↑(D + 1) : ℝ) * (K ^ 2) ^ d ≤ H ^ (d + 1)
    push_cast
    calc
      _ ≤ H * H ^ d := by
        gcongr
        · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)
        · exact le_mul_of_one_le_left (by positivity) hD₁
      _ = _ := by rw [pow_succ']
  have hG (i j : Fin k) : ‖G i j‖ ≤ m := by
    apply ((norm_sum_le _ _).trans ?_).trans hn
    calc
      _ ≤ ∑ _ : t, K ^ d * K ^ d := by
        apply sum_le_sum
        intro a _
        rw [norm_mul]
        exact mul_le_mul (hM _ _) (hM _ _) (norm_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  have hrhs (j : Fin k) : ‖(G *ᵥ v) j‖ ≤ m * b := by
    rw [← mulVec_mulVec]
    refine (norm_mulVec_of_entries Mᵀ (M *ᵥ v) (by positivity)
      (fun j n => hM n j) (fun n => by rw [hM_apply]; exact hv n (ht n.property)) j).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb
    refine le_trans ?_ hn
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)
  have hAdj (i j : Fin k) : ‖G.adjugate i j‖ ≤ k.factorial * m ^ k := by
    rw [adjugate_apply]
    apply norm_det_le_of_entries
    intro a b
    by_cases ha : a = j
    · subst a
      rw [updateRow_self]
      by_cases hbi : b = i
      · simpa [Pi.single_apply, hbi] using hm
      · simp [hbi, zero_le_one.trans hm]
    · simpa [updateRow_ne ha] using hG a b
  have hmul : G.adjugate *ᵥ (G *ᵥ v) = G.det • v := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hnorm : 1 ≤ ‖G.det‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hdet
  calc
    ‖v i‖ ≤ ‖G.det • v i‖ := by
      rw [zsmul_eq_mul, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hnorm
    _ = ‖(G.adjugate *ᵥ (G *ᵥ v)) i‖ := by rw [hmul, Pi.smul_apply]
    _ ≤ (k : ℝ) * (k.factorial * m ^ k * (m * b)) := by
      simpa using norm_mulVec_of_entries G.adjugate (G *ᵥ v)
        (by positivity) hAdj hrhs i
    _ = _ := by rw [pow_mul, pow_succ]; ring

private theorem card_small_of_interval_bound (V : ℕ → ℝ) {R A : ℝ}
    (hR : 1 < R) (hA : 0 ≤ A) (B : ℕ)
    (hwindow : ∀ m d : ℕ, 0 < m →
      ((Finset.Icc m (m + d)).filter (fun n => V n < R ^ ((m : ℝ) - A * (d + 1)))).card
        ≤ B) :
    ∃ C : ℝ, ∀ x ≥ 1,
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => V n ≤ R ^ ((n : ℝ) * (1 - x ^ (-(1 / 4) : ℝ))))).card
        ≤ C * Real.sqrt x := by
  classical
  let T : ℝ := 3 * A + 3
  refine ⟨(T + 1) ^ 2 + 2 * B, fun x hx => ?_⟩
  have hx₀ : 0 ≤ x := by linarith
  let q : ℝ := x ^ (1 / 4 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hx (by norm_num)
  have hq₀ : 0 < q := by linarith
  have hq2 : q ^ 2 = Real.sqrt x := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀, Real.sqrt_eq_rpow]
    norm_num
  have hqinv : x ^ (-(1 / 4) : ℝ) = q⁻¹ := Real.rpow_neg hx₀ _
  have hT : 1 ≤ T := by dsimp [T]; linarith
  let s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => V n ≤ R ^ ((n : ℝ) * (1 - q⁻¹)))
  let low := s.filter (fun n => (n.sqrt : ℝ) < T * q)
  let high := s.filter (fun n => ¬ (n.sqrt : ℝ) < T * q)
  have hsplit : low.card + high.card = s.card := Finset.card_filter_add_card_filter_not _
  have hlow : (low.card : ℝ) ≤ (T + 1) ^ 2 * Real.sqrt x := by
    have hsub : low ⊆ Finset.Icc 1 ⌊(T + 1) ^ 2 * Real.sqrt x⌋₊ := by
      intro n hn
      obtain ⟨hn, ht⟩ := Finset.mem_filter.mp hn
      have hn₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hsqrt : (n : ℝ) < ((n.sqrt : ℝ) + 1) ^ 2 := by
        exact_mod_cast Nat.lt_succ_sqrt' n
      have hupper : (n.sqrt : ℝ) + 1 ≤ (T + 1) * q := by
        linarith
      have hsq : ((n.sqrt : ℝ) + 1) ^ 2 ≤ ((T + 1) * q) ^ 2 := by
        gcongr
      refine Finset.mem_Icc.mpr ⟨hn₁, (Nat.le_floor_iff' (by omega)).mpr ?_⟩
      rw [← hq2, ← mul_pow]
      exact hsqrt.le.trans hsq
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
  have hhigh : high.card ≤ B * (⌊x⌋₊.sqrt + 1) := by
    have hf (n : ℕ) (hn : n ∈ high) : n.sqrt ∈ range (⌊x⌋₊.sqrt + 1) := by
      have hnₓ := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hnₓ))
    have hc := Finset.card_le_mul_card_image_of_maps_to hf B
    rw [Finset.card_range] at hc
    apply hc
    intro t _
    by_cases ht₀ : t = 0
    · have hnone : high.filter (fun n => n.sqrt = t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
        have he := (Finset.mem_filter.mp hn).2
        rw [he, ht₀, Nat.cast_zero] at h
        exact h (by positivity)
      simp [hnone]
    refine (Finset.card_le_card ?_).trans (hwindow (t ^ 2) (2 * t) (by positivity))
    intro n hn
    obtain ⟨hn, hnt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn, ht⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hV⟩ := Finset.mem_filter.mp hn
    have ht' : T * q ≤ (t : ℝ) := by simpa only [hnt, not_lt] using ht
    have ht₁ : 1 ≤ (t : ℝ) := (one_le_mul_of_one_le_of_one_le hT hq).trans ht'
    have hmin : t ^ 2 ≤ n := by simpa only [hnt] using Nat.sqrt_le' n
    have hmax : n ≤ t ^ 2 + 2 * t := by
      have h := Nat.lt_succ_sqrt' n
      rw [hnt, Nat.succ_eq_add_one, add_sq] at h
      omega
    have hmin' : (t : ℝ) ^ 2 ≤ n := by exact_mod_cast hmin
    have hmax' : (n : ℝ) ≤ (t : ℝ) ^ 2 + 2 * t := by exact_mod_cast hmax
    have hprod : T * t ≤ (t : ℝ) ^ 2 * q⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hq₀]
      calc T * t * q = T * q * t := by ring
        _ ≤ (t : ℝ) ^ 2 := by rw [sq]; gcongr
    have hdrop := mul_le_mul_of_nonneg_right hmin' (inv_nonneg.mpr hq₀.le)
    have hmargin := mul_nonneg hA (sub_nonneg.mpr ht₁)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin, hmax⟩, ?_⟩
    refine hV.trans_lt ((Real.rpow_lt_rpow_left_iff hR).mpr ?_)
    push_cast
    dsimp [T] at hprod
    nlinarith only [hmax', hdrop, hprod, hmargin, ht₁]
  have hsqrt : (⌊x⌋₊.sqrt : ℝ) ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) hx₀).mpr
    exact (by exact_mod_cast Nat.sqrt_le' ⌊x⌋₊ :
      (⌊x⌋₊.sqrt : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx₀)
  have hs₁ : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hhigh' : (high.card : ℝ) ≤ 2 * B * Real.sqrt x := by
    calc (high.card : ℝ) ≤ (B : ℝ) * ((⌊x⌋₊.sqrt : ℝ) + 1) := by exact_mod_cast hhigh
      _ ≤ (B : ℝ) * (2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)
      _ = 2 * B * Real.sqrt x := by ring
  rw [hqinv]
  change (s.card : ℝ) ≤ _
  rw [← hsplit, Nat.cast_add, add_mul]
  exact add_le_add hlow hhigh'

@[expose] public section

/-- **Few small values of a nondegenerate integer linear recurrence.** Let $(U_n)_{n \ge 1}$ be a
sequence of integers satisfying $U_{m+k} = c_0 U_m + c_1 U_{m+1} + \dots + c_{k-1} U_{m+k-1}$ for
all $m \ge 1$, with integer coefficients $c_i$, where the order $k$ of this recurrence is minimal
among all linear recurrences with integer coefficients satisfied by $(U_n)_{n \ge 1}$. Suppose the
recurrence is nondegenerate: no complex root of its characteristic polynomial
$X^k - c_{k-1} X^{k-1} - \dots - c_0$ is $0$, and no quotient of two distinct complex roots is a
root of unity. Suppose also that the characteristic polynomial has at least two distinct complex
roots, and let $\alpha_1$ be a complex root of maximal modulus. Then there are a real $c$ with
$0 < c < 1/3$ and real constants $x_0$ and $C$ such that for every real $x \ge x_0$, the number of
integers $1 \le n \le x$ with $|U_n| \le |\alpha_1|^{n(1 - x^{-c})}$ is at most $C \sqrt{x}$.

Source: Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrence
Sequences*, Fibonacci Quarterly 62 (2024), Article 62-4/luca09162024rev2,
Lemma 5 (`fq-2024-luca09162024rev2-lem-5`). -/
public theorem card_abs_le_dominant_root_pow_le_sqrt (E : LinearRecurrence ℤ)
    (U : ℕ → ℤ) (hU : E.IsSolution (fun n => U (n + 1)))
    (hmin : ∀ E' : LinearRecurrence ℤ, E'.IsSolution (fun n => U (n + 1)) → E.order ≤ E'.order)
    (hnd : ∀ α β : ℂ, (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α →
      (E.charPoly.map (Int.castRingHom ℂ)).IsRoot β →
      α ≠ 0 ∧ (α ≠ β → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1))
    (hs : ∃ α β : ℂ, (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α ∧
      (E.charPoly.map (Int.castRingHom ℂ)).IsRoot β ∧ α ≠ β)
    (α₁ : ℂ) (hα₁ : (E.charPoly.map (Int.castRingHom ℂ)).IsRoot α₁)
    (hmax : ∀ β : ℂ, (E.charPoly.map (Int.castRingHom ℂ)).IsRoot β → ‖β‖ ≤ ‖α₁‖) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 3 ∧ ∃ x₀ C : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n =>
          (|U n| : ℝ) ≤ ‖α₁‖ ^ ((n : ℝ) * (1 - x ^ (-c))))).card ≤ C * Real.sqrt x
    := by
  classical
  let P := E.charPoly.map (Int.castRingHom ℂ)
  let R := ‖α₁‖
  obtain ⟨a, b, ha, hb, hab⟩ := hs
  have hR : 1 < R :=
    one_lt_dominant_norm E.charPoly_monic ha hb (hnd a a ha ha).1 (hnd b b hb hb).1
      ((hnd a b ha hb).2 hab) hmax
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hk : 0 < E.order := by
    by_contra! hk
    have h := Nat.eq_zero_of_le_zero hk
    have hP : P = 1 := by
      obtain ⟨k, c⟩ := E
      change k = 0 at h
      subst k
      simp [P, _root_.LinearRecurrence.charPoly]
    have hh : P.IsRoot α₁ := hα₁
    simp [hP, IsRoot.def] at hh
  let i₀ : Fin E.order := ⟨0, hk⟩
  let A := LinearRecurrence.companionMatrix E
  have hAz : A.det ≠ 0 := companion_det_ne_zero E hk
    (fun hz => (hnd 0 α₁ hz hα₁).1 rfl)
  obtain ⟨D, hD⟩ := card_zero_observations A i₀ hAz
    (companion_detects_on_progression E hk hnd)
  obtain ⟨H, hH, hcontrols⟩ := bound_state_from_observations i₀ A D hD
  obtain ⟨L, hL, hdominant⟩ :=
    dominant_controls_window E hk (fun n => U (n + 1)) hU hmin hα₁
  let J : ℝ := R * L * E.order * E.order.factorial
  let F : ℝ := max 1 J * H ^ (E.order + 1)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt F hR
  have hsufficient (m d : ℕ) (hm : 0 < m) :
      ((Finset.Icc m (m + d)).filter (fun n =>
        ‖U n‖ < R ^ ((m : ℝ) - (K : ℝ) * (d + 1)))).card ≤ D := by
    let t := (Finset.Icc m (m + d)).filter (fun n =>
      ‖U n‖ < R ^ ((m : ℝ) - (K : ℝ) * (d + 1)))
    let s := t.image (fun n => n - m)
    have hmemb n (hn : n ∈ t) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hsct : s.card = t.card := by
      apply Finset.card_image_of_injOn
      intro n hn j hj h
      have := hmemb n hn
      have := hmemb j hj
      change n - m = j - m at h
      omega
    by_contra! hlt
    have hsc : D < s.card := hsct.symm ▸ hlt
    have hle (n : ℕ) (hn : n ∈ s) : n ≤ d := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      omega
    have hsmall (n : ℕ) (hn : n ∈ s) :
        ‖U (m + n)‖ < R ^ ((m : ℝ) - (K : ℝ) * (d + 1)) := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      rw [Nat.add_sub_of_le (hmemb j hj)]
      exact (Finset.mem_filter.mp hj).2
    obtain ⟨n, hn, hmax'⟩ := Finset.exists_max_image s (fun n => ‖U (m + n)‖)
      (Finset.card_pos.mp (Nat.zero_lt_of_lt hsc))
    let b := ‖U (m + n)‖
    have hb₀ : 0 ≤ b := norm_nonneg _
    let v : Fin E.order → ℤ := fun j => U (m + j)
    have hsol : E.IsSolution (fun j => U (m + j)) := by
      have h (j : ℕ) : m - 1 + j + 1 = m + j := by omega
      intro j
      simpa only [Nat.add_assoc (m - 1) j, h] using hU (m - 1 + j)
    have hob (j : ℕ) : (A ^ j *ᵥ v) i₀ = U (m + j) :=
      ((LinearRecurrence.isSolution_iff_forall_eq_companionMatrix_pow_mulVec E hk
        (fun j => U (m + j))).mp hsol j).symm
    let W := (E.order : ℝ) * E.order.factorial * H ^ ((d + 1) * (E.order + 1)) * b
    have hbound (j : Fin E.order) : ‖v j‖ ≤ W := by
      apply hcontrols s d hsc hle v b hb₀ _ j
      intro a ha
      rw [hob]
      exact hmax' a ha
    have hdomin := hdominant (m - 1) W (by positivity) (fun j => by
      have h : m - 1 + j.val + 1 = m + j.val := by omega
      simpa only [h] using hbound j)
    have hmul : R ^ m ≤ J * H ^ ((d + 1) * (E.order + 1)) * b := by
      calc R ^ m = R * R ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        _ ≤ R * (L * W) := mul_le_mul_of_nonneg_left hdomin hR₀.le
        _ = _ := by dsimp [J, W]; ring
    have hJ : J * H ^ ((d + 1) * (E.order + 1)) ≤ (R ^ K) ^ (d + 1) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hK.le _)
      dsimp [F]
      rw [mul_pow, ← pow_mul, Nat.mul_comm (E.order + 1) (d + 1)]
      gcongr
      exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
    have hlt' := mul_lt_mul_of_pos_left (hsmall n hn) (pow_pos (pow_pos hR₀ K) (d + 1))
    have hc : (R ^ K) ^ (d + 1) * R ^ ((m : ℝ) - (K : ℝ) * (d + 1)) = R ^ m := by
      rw [← Real.rpow_natCast R K, ← Real.rpow_natCast, ← Real.rpow_mul hR₀.le,
        ← Real.rpow_add hR₀, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hc] at hlt'
    exact (lt_irrefl (R ^ m))
      ((hmul.trans (mul_le_mul_of_nonneg_right hJ hb₀)).trans_lt hlt')
  obtain ⟨C, hC⟩ := card_small_of_interval_bound (fun n => ‖U n‖) hR
    (Nat.cast_nonneg K) D hsufficient
  refine ⟨1 / 4, by norm_num, by norm_num, 1, C, ?_⟩
  intro x hx
  simpa [Int.norm_eq_abs, Int.cast_abs, R] using hC x hx

end

end MetaMathlibExt
