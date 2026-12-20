/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Nonnegative realizations of a spectrum with prescribed diagonal

Let `Λ = (Λ₀, …, Λ_{n-1})`, `n ≥ 3`, be the spectrum of an entrywise nonnegative real matrix with Perron
eigenvalue `Λ₀ = ρ ≥ |Λ i|`, and assume every other `Λ i` lies in the sector
`Re Λ i ≤ 0`, `|Im Λ i| ≤ √3 |Re Λ i|`. Then for any nonnegative `γ` with `∑ γ i = ∑ Λ i` there is an
entrywise nonnegative real matrix with spectrum `Λ` and diagonal `γ`.

## Main declarations

* `Matrix.exists_nonneg_charpoly_eq_diag_eq_of_sector`
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators ComplexConjugate

noncomputable section

private def spectralPolynomial (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun z => X - C z).prod

private lemma spectralPolynomial_zero : spectralPolynomial 0 = 1 := by
  simp [spectralPolynomial]

private lemma spectralPolynomial_cons (z : ℂ) (s : Multiset ℂ) :
    spectralPolynomial (z ::ₘ s) = (X - C z) * spectralPolynomial s := by
  simp [spectralPolynomial]

private lemma spectralPolynomial_add (s t : Multiset ℂ) :
    spectralPolynomial (s + t) = spectralPolynomial s * spectralPolynomial t := by
  simp [spectralPolynomial]

private lemma spectralPolynomial_conj (s : Multiset ℂ) :
    (spectralPolynomial s).map (starRingEnd ℂ) = spectralPolynomial (s.map conj) := by
  induction s using Multiset.induction_on with
  | empty => simp [spectralPolynomial_zero]
  | cons z s ih =>
    simp [spectralPolynomial_cons, ih]

private lemma conjugate_closed_of_real (s : Multiset ℂ) (p : ℝ[X])
    (h : p.map Complex.ofRealHom = spectralPolynomial s) : s.map conj = s := by
  have hp : (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  rw [h, spectralPolynomial_conj] at hp
  have := congrArg Polynomial.roots hp
  change (spectralPolynomial (s.map conj)).roots = (spectralPolynomial s).roots at this
  exact (Polynomial.roots_multiset_prod_X_sub_C (s.map conj)).symm.trans
    (this.trans (Polynomial.roots_multiset_prod_X_sub_C s))

private def Reduced {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (s : Multiset ℂ) : Prop :=
  (∀ i, K i i ≤ 0) ∧
  (∀ i j, i ≠ j → K j j ≤ K i j) ∧
  (∀ i, ∑ j, K i j ≤ 0) ∧
  K.trace = (s.map Complex.re).sum ∧
  (K.map Complex.ofRealHom).charpoly = spectralPolynomial s

private lemma reduced_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K : Matrix ι ι ℝ} {s : Multiset ℂ}
    (h : Reduced K s) (e : ι ≃ κ) : Reduced (K.reindex e e) s := by
  rcases h with ⟨hd, ho, hr, ht, hp⟩
  refine ⟨fun i => hd (e.symm i), fun i j hij => ho _ _ (e.symm.injective.ne hij),
    ?_, ?_, ?_⟩
  · intro i
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sum_comp] using hr (e.symm i)
  · change (∑ i : κ, K (e.symm i) (e.symm i)) = _
    rw [e.symm.sum_comp (fun i => K i i)]
    exact ht
  · rw [show (K.reindex e e).map Complex.ofRealHom =
        (K.map Complex.ofRealHom).reindex e e by rfl, Matrix.charpoly_reindex]
    exact hp

private lemma reduced_blocks {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {K : Matrix ι ι ℝ} {L : Matrix κ κ ℝ}
    {s t : Multiset ℂ} (hK : Reduced K s) (hL : Reduced L t) :
    Reduced (Matrix.fromBlocks K 0 0 L) (s + t) := by
  rcases hK with ⟨hdK, hoK, hrK, htK, hpK⟩
  rcases hL with ⟨hdL, hoL, hrL, htL, hpL⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact hdK i
    | inr i => exact hdL i
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hoK i j (fun h => hij (congrArg Sum.inl h))
      | inr j => exact hdL j
    | inr i =>
      cases j with
      | inl j => exact hdK j
      | inr j => exact hoL i j (fun h => hij (congrArg Sum.inr h))
  · intro i
    cases i with
    | inl i => simpa [Fintype.sum_sum_type] using hrK i
    | inr i => simpa [Fintype.sum_sum_type] using hrL i
  · simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂] at htK htL ⊢
    rw [htK, htL]
    simp
  · rw [Matrix.fromBlocks_map]
    simp only [Matrix.map_zero _ (map_zero Complex.ofRealHom), Matrix.charpoly_fromBlocks_zero₂₁,
      hpK, hpL, spectralPolynomial_add]

private lemma reduced_empty : Reduced (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
  · simp [Matrix.trace]
  · simp [spectralPolynomial_zero]

private lemma reduced_real (x : ℝ) (hx : x ≤ 0) :
    Reduced (fun _ _ : Fin 1 => x) {(x : ℂ)} := by
  refine ⟨fun _ => hx, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  · intro i
    simpa using hx
  · simp [Matrix.trace, Matrix.diag]
  · simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique, spectralPolynomial,
      Matrix.map_apply, Complex.ofRealHom]
    rfl

private lemma conjugate_quadratic (z : ℂ) :
    (X - C z) * (X - C (conj z)) =
      X ^ 2 - C ((2 * z.re : ℝ) : ℂ) * X +
        C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  have hs : ((2 * z.re : ℝ) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp
    ring
  have hp : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = z * conj z := by
    apply Complex.ext <;> simp [pow_two]
    ring
  rw [hs, hp, map_add, map_mul]
  ring

private lemma sector_square (z : ℂ)
    (hz : |z.im| ≤ |Real.sqrt 3 * z.re|) : z.im ^ 2 ≤ 3 * z.re ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg z.im) (abs_nonneg (Real.sqrt 3 * z.re))).mpr hz
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h

private lemma reduced_pair (z : ℂ) (hx : z.re ≤ 0)
    (hz : |z.im| ≤ |Real.sqrt 3 * z.re|) (hi : z.im ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, Reduced K (z ::ₘ conj z ::ₘ 0) := by
  have hs := sector_square z hz
  have hx' : z.re < 0 := by
    have hne : z.re ≠ 0 := by
      intro h
      rw [h] at hs
      have : z.im = 0 := by nlinarith only [hs, sq_nonneg z.im]
      exact hi this
    exact lt_of_le_of_ne hx hne
  let q := (z.re ^ 2 + z.im ^ 2) / (-2 * z.re)
  have hden : 0 < -2 * z.re := by linarith only [hx']
  have hq : 0 ≤ q := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
  have hq' : q ≤ -2 * z.re := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hs]
  have hmul : (2 * z.re) * q = -(z.re ^ 2 + z.im ^ 2) := by
    have h := div_mul_cancel₀ (z.re ^ 2 + z.im ^ 2) (ne_of_gt hden)
    change q * (-2 * z.re) = z.re ^ 2 + z.im ^ 2 at h
    nlinarith only [h]
  refine ⟨!![0, 2 * z.re; q, 2 * z.re], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
    linarith only [hx]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two] <;> linarith only [hx, hq']
  · simp [Matrix.trace, Fin.sum_univ_two]
    ring
  · rw [spectralPolynomial_cons, spectralPolynomial_cons, spectralPolynomial_zero, mul_one,
      conjugate_quadratic]
    simp [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne, Matrix.map_apply, Complex.ofRealHom]
    have he := congrArg (fun a : ℝ => C (a : ℂ)) hmul
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_pow, map_mul, map_neg, map_add, map_pow] at he
    linear_combination -he

private lemma reduced_exists (s : Multiset ℂ) (hc : s.map conj = s)
    (hs : ∀ z ∈ s, z.re ≤ 0 ∧ |z.im| ≤ |Real.sqrt 3 * z.re|) :
    ∃ K : Matrix (Fin s.card) (Fin s.card) ℝ, Reduced K s := by
  classical
  induction s using Multiset.case_strongInductionOn with
  | h₀ => exact ⟨0, reduced_empty⟩
  | h₁ z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    by_cases him : z.im = 0
    · have hreal : (z.re : ℂ) = z := by
        apply Complex.ext <;> simp [him]
      have hconj : conj z = z := Complex.conj_eq_iff_im.mpr him
      have hcs : s.map conj = s := by
        simpa only [Multiset.map_cons, hconj, Multiset.cons_inj_right] using hc
      obtain ⟨K, hK⟩ := ih s le_rfl hcs (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
      have hR := reduced_real z.re hz.1
      rw [hreal] at hR
      have hB := reduced_blocks hR hK
      have hcard : Fintype.card (Fin 1 ⊕ Fin s.card) = Fintype.card (Fin (z ::ₘ s).card) := by
        simp [Nat.add_comm]
      obtain ⟨e⟩ := Fintype.card_eq.mp hcard
      refine ⟨(Matrix.fromBlocks (fun _ _ : Fin 1 => z.re) 0 0 K).reindex e e, ?_⟩
      simpa using reduced_reindex hB e
    · have hcz : conj z ∈ z ::ₘ s := by
        rw [← hc]
        exact Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)
      have hne : conj z ≠ z := fun h => him (Complex.conj_eq_iff_im.mp h)
      have hczs : conj z ∈ s := (Multiset.mem_cons.mp hcz).resolve_left hne
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hczs
      have hct : t.map conj = t := by
        simp only [Multiset.map_cons, Complex.conj_conj] at hc
        rw [Multiset.cons_swap (conj z) z] at hc
        exact (Multiset.cons_inj_right (conj z)).mp
          ((Multiset.cons_inj_right z).mp hc)
      obtain ⟨K, hK⟩ := ih t (Multiset.le_cons_self _ _) hct
        (fun w hw => hs w (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hw)))
      obtain ⟨L, hL⟩ := reduced_pair z hz.1 hz.2 him
      have hB := reduced_blocks hL hK
      have hcard : Fintype.card (Fin 2 ⊕ Fin t.card) =
          Fintype.card (Fin (z ::ₘ conj z ::ₘ t).card) := by
        simp [Nat.add_comm, Nat.add_left_comm]
      obtain ⟨e⟩ := Fintype.card_eq.mp hcard
      refine ⟨(Matrix.fromBlocks L 0 0 K).reindex e e, ?_⟩
      simpa using reduced_reindex hB e

private def rowCompletion {ι : Type} [Fintype ι] {R : Type*} [CommRing R]
    (K : Matrix ι ι R) (a : R) (r : ι → R) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => r j)
    (Matrix.of fun i _ => a - ∑ j, K i j) (Matrix.of fun i j => K i j + r j)

private lemma rowCompletion_charpoly {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (K : Matrix ι ι R) (a : R) (r : ι → R) :
    (rowCompletion K a r).charpoly = (X - C (a + ∑ j, r j)) * K.charpoly := by
  let J : Matrix ι Unit R := Matrix.of fun _ _ => 1
  let S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := Matrix.fromBlocks 1 0 J 1
  let T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R := Matrix.fromBlocks 1 0 (-J) 1
  have hST : S * T = 1 := by
    simp [S, T, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
    Matrix.fromBlocks (Matrix.of fun _ _ => a + ∑ j, r j) (Matrix.of fun _ j => r j) 0 K
  have hBU : T * rowCompletion K a r * S = U := by
    dsimp only [T, S, rowCompletion, U]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, J]
    · ext i j
      simp [Matrix.mul_apply, J]
      ring
    · ext i j
      simp [Matrix.mul_apply, J]
  have hpoly : U.charpoly = (rowCompletion K a r).charpoly := by
    rw [← hBU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hST, Matrix.one_mul]
  rw [← hpoly]
  change (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a + ∑ j, r j)
    (Matrix.of fun _ j => r j) 0 K).charpoly = _
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique, Matrix.map_apply]

private lemma rowCompletion_map {ι : Type} [Fintype ι]
    {R S : Type*} [CommRing R] [CommRing S]
    (K : Matrix ι ι R) (a : R) (r : ι → R) (f : R →+* S) :
    (rowCompletion K a r).map f = rowCompletion (K.map f) (f a) (fun j => f (r j)) := by
  ext (i | i) (j | j) <;> simp [rowCompletion, Matrix.map_apply, map_sum]

private lemma reduced_completion {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {s : Multiset ℂ} (hK : Reduced K s)
    (γ : Unit ⊕ ι → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    ∃ B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ,
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, B i i = γ i) ∧
      (B.map Complex.ofRealHom).charpoly =
        (X - C (((∑ i, γ i) - (s.map Complex.re).sum : ℝ) : ℂ)) * spectralPolynomial s := by
  rcases hK with ⟨hd, ho, hr, ht, hp⟩
  let a := γ (Sum.inl ())
  let r : ι → ℝ := fun j => γ (Sum.inr j) - K j j
  refine ⟨rowCompletion K a r, ?_, ?_, ?_⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hγ (Sum.inl ())
      | inr j =>
        change 0 ≤ γ (Sum.inr j) - K j j
        exact sub_nonneg.mpr ((hd j).trans (hγ (Sum.inr j)))
    | inr i =>
      cases j with
      | inl j =>
        change 0 ≤ γ (Sum.inl ()) - ∑ j, K i j
        exact sub_nonneg.mpr ((hr i).trans (hγ (Sum.inl ())))
      | inr j =>
        change 0 ≤ K i j + (γ (Sum.inr j) - K j j)
        by_cases hij : i = j
        · subst i
          simpa using hγ (Sum.inr j)
        · linarith only [ho i j hij, hγ (Sum.inr j)]
  · intro i
    cases i with
    | inl i => rfl
    | inr i =>
      change K i i + (γ (Sum.inr i) - K i i) = γ (Sum.inr i)
      ring
  · rw [rowCompletion_map, rowCompletion_charpoly, hp]
    have hroot : a + ∑ j, r j = (∑ i, γ i) - (s.map Complex.re).sum := by
      simp only [a, r, Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_unique]
      rw [← ht]
      change γ (Sum.inl ()) + ((∑ j, γ (Sum.inr j)) - ∑ j, K j j) =
        γ (Sum.inl ()) + (∑ j, γ (Sum.inr j)) - ∑ j, K j j
      ring
    congr 2
    rw [← map_sum, ← map_add, hroot]
    rfl

private lemma spectralPolynomial_fintype {ι : Type} [Fintype ι] (f : ι → ℂ) :
    spectralPolynomial (Finset.univ.val.map f) = ∏ i, (X - C (f i)) := by
  simp only [spectralPolynomial, Multiset.map_map, Function.comp_def, Finset.prod]

private lemma multiset_sum_re_fintype {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ((Finset.univ.val.map f).map Complex.re).sum = ∑ i, (f i).re := by
  simp only [Multiset.map_map, Function.comp_def, Finset.sum]

namespace Matrix

/-- A spectrum `Λ` (`n ≥ 3`) realized by a nonnegative matrix, with Perron root `Λ₀` and the other
eigenvalues in the sector `Re ≤ 0`, `|Im| ≤ √3 |Re|`, is realized by a nonnegative matrix with any
prescribed nonnegative diagonal `γ` of the right trace. -/
theorem exists_nonneg_charpoly_eq_diag_eq_of_sector
    (n : ℕ) (hn : 3 ≤ n) (Λ : Fin n → ℂ) (γ : Fin n → ℝ)
    (hrealizable : ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧
      (A.map Complex.ofRealHom).charpoly = ∏ i, (X - C (Λ i)))
    (hperron : ∃ ρ : ℝ, 0 ≤ ρ ∧
      Λ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ = (ρ : ℂ) ∧
      ∀ i, ‖Λ i‖ ≤ ρ)
    (hsector : ∀ i : Fin n, i.val ≠ 0 →
      (Λ i).re ≤ 0 ∧ |(Λ i).im| ≤ |Real.sqrt 3 * (Λ i).re|)
    (hγ : ∀ i, 0 ≤ γ i)
    (htrace : (∑ i, (γ i : ℂ)) = ∑ i, Λ i) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ B i j) ∧
      (B.map Complex.ofRealHom).charpoly = ∏ i, (X - C (Λ i)) ∧
      ∀ i, B i i = γ i := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨ρ, hρ, hΛ, hmax⟩ := hperron
    have hΛ0 : Λ 0 = (ρ : ℂ) := by
      convert hΛ using 1
      congr 1
    obtain ⟨A, hA, hspec⟩ := hrealizable
    let s : Multiset ℂ := Finset.univ.val.map (fun i : Fin m => Λ i.succ)
    have hfull : Finset.univ.val.map Λ = Λ 0 ::ₘ s := by
      simp [s, Fin.univ_val_map, List.ofFn_succ]
    have hc := conjugate_closed_of_real (Finset.univ.val.map Λ) A.charpoly
      (by rw [← Matrix.charpoly_map, hspec, spectralPolynomial_fintype])
    have hcs : s.map conj = s := by
      rw [hfull, Multiset.map_cons, hΛ0] at hc
      simpa only [Complex.conj_ofReal, Multiset.cons_inj_right] using hc
    have hs : ∀ z ∈ s, z.re ≤ 0 ∧ |z.im| ≤ |Real.sqrt 3 * z.re| := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
      exact hsector i.succ (Nat.succ_ne_zero _)
    obtain ⟨K, hK⟩ := reduced_exists s hcs hs
    have hcard : Fintype.card (Unit ⊕ Fin s.card) = Fintype.card (Fin (m + 1)) := by
      simp [s, Nat.add_comm]
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard
    obtain ⟨B, hB, hdiag, hpoly⟩ := reduced_completion hK (fun i => γ (e i)) (fun i => hγ (e i))
    have hsum : (∑ i, γ i) = ρ + (s.map Complex.re).sum := by
      have h := congrArg Complex.re htrace
      simp only [Complex.re_sum, Complex.ofReal_re] at h
      rw [Fin.sum_univ_succ (fun i => (Λ i).re), hΛ0] at h
      simpa only [Complex.ofReal_re, s, multiset_sum_re_fintype] using h
    have hroot : (∑ i, γ (e i)) - (s.map Complex.re).sum = ρ := by
      rw [e.sum_comp γ, hsum]
      ring
    refine ⟨B.reindex e e, fun i j => hB (e.symm i) (e.symm j), ?_, ?_⟩
    · rw [show (B.reindex e e).map Complex.ofRealHom =
          (B.map Complex.ofRealHom).reindex e e by rfl, Matrix.charpoly_reindex, hpoly, hroot]
      rw [Fin.prod_univ_succ, hΛ0]
      exact congrArg ((X - C (ρ : ℂ)) * ·) (spectralPolynomial_fintype _)
    · intro i
      change B (e.symm i) (e.symm i) = γ i
      simpa using hdiag (e.symm i)

end Matrix
