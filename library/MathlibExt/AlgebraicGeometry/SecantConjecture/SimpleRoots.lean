/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Separable
public import MathlibExt.Algebra.Polynomial.Wronskian
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.Cardinality
import MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian

/-!
# Tuples of polynomials whose Wronskian has simple roots

Let `f` be a tuple of nonzero complex polynomials whose degrees are strictly increasing. Arbitrarily
close to `f`, coefficientwise, there is a tuple of polynomials of the same degrees and with the same
leading coefficients whose Wronskian is separable, that is, has only simple roots
(`exists_near_separable`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- A complex polynomial is separable if and only if its derivative is nonzero at each root. -/
lemma separable_iff_eval (W : ℂ[X]) :
    W.Separable ↔ ∀ r, W.eval r = 0 → (derivative W).eval r ≠ 0 := by
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  simp only [coe_aeval_eq_eval, imp_iff_not_or, ne_eq]

lemma wronskian_snoc (f : Fin p → ℂ[X]) (g : ℂ[X]) :
    Wr (Fin.snoc f g : Fin (p + 1) → ℂ[X]) =
      ((Matrix.of fun a c : Fin (p + 1) =>
        derivative^[(c : ℕ)] ((Fin.snoc f 0 : Fin (p + 1) → ℂ[X]) a)).updateRow (Fin.last p)
          fun c => derivative^[(c : ℕ)] g).det := by
  rw [wronskian_eq_det]
  congr 1
  ext1 a c
  refine Fin.lastCases ?_ (fun a => ?_) a
  · rw [Matrix.updateRow_self]; simp
  · rw [Matrix.updateRow_ne (Fin.castSucc_lt_last a).ne]; simp

/-- The Wronskian of the tuple `(f, g)` as a linear function of `g`. -/
def snocWronskian (f : Fin p → ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun g := Wr (Fin.snoc f g : Fin (p + 1) → ℂ[X])
  map_add' g h := by
    rw [wronskian_snoc, wronskian_snoc, wronskian_snoc, ← Matrix.det_updateRow_add]
    congr 2
    ext1 c
    exact iterate_map_add derivative _ g h
  map_smul' t g := by
    rw [wronskian_snoc, wronskian_snoc, RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul,
      ← Matrix.det_updateRow_smul]
    congr 2
    ext1 c
    exact iterate_derivative_C_mul _ _ _

lemma snocWronskian_apply (f : Fin p → ℂ[X]) (g : ℂ[X]) :
    snocWronskian f g = Wr (Fin.snoc f g : Fin (p + 1) → ℂ[X]) := rfl

/-- The `c`-th derivative of `(X - r) ^ k` at `r` is `k!` if `c = k` and `0` otherwise. -/
public lemma jets_sub_pow (r : ℂ) (k c : ℕ) :
    (derivative^[c] ((X - C r) ^ k)).eval r = if c = k then (k.factorial : ℂ) else 0 := by
  rw [iterate_derivative_X_sub_pow, eval_smul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
  rcases lt_trichotomy c k with h | h | h
  · rw [zero_pow (by omega), smul_zero, ite_eq_right h.ne]
  · subst h; simp [Nat.descFactorial_self]
  · rw [Nat.descFactorial_of_lt h, zero_smul, ite_eq_right h.ne']

lemma snocWronskian_pow_eval (f : Fin p → ℂ[X]) (r : ℂ) (k : Fin (p + 1)) :
    (snocWronskian f ((X - C r) ^ (k : ℕ))).eval r =
      (-1) ^ (p + (k : ℕ)) * ((k : ℕ).factorial : ℂ) *
        (Matrix.of fun a c : Fin p => jets r f a (k.succAbove c)).det := by
  rw [snocWronskian_apply, wronskian_eval, jetDet, Matrix.det_succ_row _ (Fin.last p),
    Finset.sum_eq_single k]
  · simp only [of_apply, jets, Fin.snoc_last, jets_sub_pow, ite_true, Fin.val_last]
    congr 1
    congr 1
    ext a c
    simp [Fin.succAbove_last]
  · intro b _ hb
    simp only [of_apply, jets, Fin.snoc_last, jets_sub_pow]
    rw [ite_eq_right (fun h => hb (Fin.ext h))]; simp
  · simp

/-- If `r` is not a multiple root of `Wr f`, the Wronskian of `(f, g)` does not vanish at `r` for
some `g`. -/
lemma exists_snocWronskian_eval_ne_zero (f : Fin p → ℂ[X]) (r : ℂ)
    (hr : (Wr f).eval r = 0 → (derivative (Wr f)).eval r ≠ 0) :
    ∃ k ≤ p, (snocWronskian f ((X - C r) ^ k)).eval r ≠ 0 := by
  by_cases h0 : (Wr f).eval r = 0
  · have h1 := hr h0
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [wronskian_eq_det] at h0
      · exact hp
    refine ⟨p - 1, by omega, ?_⟩
    have h2 := snocWronskian_pow_eval f r ⟨p - 1, by omega⟩
    simp only at h2
    rw [h2]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast Nat.factorial_ne_zero _)) ?_
    rw [derivative_wronskian_eval hp, jetDetDeriv] at h1
    convert h1 using 3
    ext a c
    congr 1
    split_ifs with hc
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      simp; omega
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; have := c.isLt; omega)]
      simp
  · refine ⟨p, le_rfl, ?_⟩
    have h2 := snocWronskian_pow_eval f r (Fin.last p)
    simp only [Fin.val_last, Fin.succAbove_last] at h2
    rw [h2]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by exact_mod_cast Nat.factorial_ne_zero _)) ?_
    rw [wronskian_eval, jetDet] at h0
    exact h0

/-- If `A ≠ 0` and `B` have no common root, `A + t B` has simple roots for all `t` outside a finite
set. -/
lemma exists_separable_add (A B : ℂ[X]) (hA : A ≠ 0) (h : ∀ r, A.eval r = 0 → B.eval r ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ t, t ∉ S → (A + C t * B).Separable := by
  simp only [separable_iff_eval]
  set w := A * derivative B - derivative A * B with hw
  by_cases hw0 : w = 0
  · -- then `A` is constant
    have hcop : IsCoprime A B := by
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
      intro r
      by_cases hr : A.eval r = 0
      · right; simpa using h r hr
      · left; simpa using hr
    have hA' : derivative A = 0 := by
      have h1 : A ∣ derivative A * B := ⟨derivative B, by linear_combination -hw0⟩
      have h2 : A ∣ derivative A := hcop.dvd_of_dvd_mul_right h1
      by_contra hne
      have h3 := natDegree_le_of_dvd h2 hne
      have h4 : A.natDegree ≠ 0 := by
        intro h0
        rw [eq_C_of_natDegree_eq_zero h0] at hne
        simp at hne
      have := natDegree_derivative_lt h4
      omega
    have hB' : derivative B = 0 := by
      have : A * derivative B = 0 := by rw [hw, hA', zero_mul, sub_zero] at hw0; exact hw0
      exact (mul_eq_zero.mp this).resolve_left hA
    obtain ⟨a, rfl⟩ : ∃ a, A = C a := ⟨_, eq_C_of_derivative_eq_zero hA'⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = C b := ⟨_, eq_C_of_derivative_eq_zero hB'⟩
    have ha : a ≠ 0 := by simpa using hA
    refine ⟨{-a / b}, Set.finite_singleton _, fun t ht r hr => ?_⟩
    exfalso
    simp only [eval_add, eval_mul, eval_C] at hr
    have hb : b ≠ 0 := by rintro rfl; rw [mul_zero, add_zero] at hr; exact ha hr
    apply ht
    rw [Set.mem_singleton_iff]
    field_simp; linear_combination hr
  · refine ⟨(w.roots.toFinset.image fun r => -A.eval r / B.eval r : Finset ℂ),
      Finset.finite_toSet _, fun t ht r hr hr' => ht ?_⟩
    simp only [eval_add, eval_mul, eval_C, derivative_add, derivative_C_mul] at hr hr'
    have hB : B.eval r ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hr
      exact h r hr h0
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨r, ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hw0, IsRoot, hw]
      simp only [eval_sub, eval_mul]
      linear_combination (derivative B).eval r * hr - B.eval r * hr'
    · field_simp; linear_combination -hr

/-- Nonzero polynomials `f a` of pairwise distinct degrees `e a` have a nonzero Wronskian. -/
public lemma wronskian_ne_zero_of_coeff {f : Fin p → ℂ[X]} {e : Fin p → ℕ}
    (he : Function.Injective e) (h1 : ∀ a, (f a).natDegree ≤ e a)
    (h2 : ∀ a, (f a).coeff (e a) ≠ 0) : Wr f ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_add_sum_eq_sum e he
  obtain ⟨-, h3⟩ := wronskian_coeff_top f e h1 N hN
  intro h0
  rw [h0, coeff_zero, det_descFactorial] at h3
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => h2 a) (vandermonde_natCast_ne_zero he)
    h3.symm

lemma exists_norm_lt_notMem (S : Set ℂ) (hS : S.Finite) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℂ, t ∉ S ∧ ‖t‖ < δ := by
  have h := Set.Countable.dense_compl ℂ hS.countable
  obtain ⟨t, ht, ht'⟩ := h.exists_dist_lt 0 hδ
  exact ⟨t, ht, by simpa [dist_eq_norm] using ht'⟩

/-- The approximation of the module docstring, for nonzero polynomials `f a` of strictly increasing
degrees `e a`. -/
public theorem exists_near_separable (e : Fin p → ℕ) (he : StrictMono e) (f : Fin p → ℂ[X])
    (hdeg : ∀ a, (f a).natDegree ≤ e a) (hlc : ∀ a, (f a).coeff (e a) ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ f' : Fin p → ℂ[X], (∀ a, (f' a).natDegree ≤ e a) ∧
      (∀ a, (f' a).coeff (e a) = (f a).coeff (e a)) ∧
      (∀ a k, ‖(f' a).coeff k - (f a).coeff k‖ < ε) ∧ (Wr f').Separable := by
  induction p with
  | zero =>
    refine ⟨f, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    simp [wronskian_eq_det]
  | succ p ih =>
    obtain ⟨f₁, h1, h2, h3, h4⟩ := ih (fun a => e a.castSucc)
      (fun a b hab => he (Fin.castSucc_lt_castSucc_iff.mpr hab)) (fun a => f a.castSucc)
      (fun a => hdeg _) (fun a => hlc _)
    set g₀ := f (Fin.last p) with hg₀
    set E := e (Fin.last p) with hE
    have hpE : p ≤ E := by
      have : ∀ m (hm : m < p + 1), m ≤ e ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ihm =>
          intro hm
          have h5 := ihm (by omega)
          have h6 : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := he (by rw [Fin.lt_def]; simp)
          omega
      exact this p (Nat.lt_succ_self p)
    -- the original last function
    have hsn : ∀ g : ℂ[X], g.natDegree ≤ E → g.coeff E ≠ 0 → snocWronskian f₁ g ≠ 0 := by
      intro g hg hg'
      rw [snocWronskian_apply]
      apply wronskian_ne_zero_of_coeff he.injective
      · intro a
        refine Fin.lastCases ?_ (fun a => ?_) a
        · simpa using hg
        · simpa using h1 a
      · intro a
        refine Fin.lastCases ?_ (fun a => ?_) a
        · simpa using hg'
        · simp only [Fin.snoc_castSucc]; rw [h2]; exact hlc _
    have hL₀ := hsn g₀ (hdeg _) (hlc _)
    -- a perturbation without common roots
    obtain ⟨h, hhP, hh⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (ι := {r // r ∈ (snocWronskian f₁ g₀).roots.toFinset}) (Polynomial.degreeLT ℂ E)
      (fun r => (Polynomial.leval r.1).comp (snocWronskian f₁)) (by
        rintro ⟨r, hr⟩
        rw [Multiset.mem_toFinset, mem_roots hL₀, IsRoot] at hr
        obtain ⟨k, hk, hk'⟩ := exists_snocWronskian_eval_ne_zero f₁ r
          ((separable_iff_eval _).mp h4 r)
        refine ⟨(X - C r) ^ k - C (((X - C r) ^ k).coeff E / g₀.coeff E) * g₀, ?_, ?_⟩
        · rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero]
          intro m hm
          rcases hm.eq_or_lt with rfl | hlt
          · rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ (hlc _), sub_self]
          · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := g₀)
              ((hdeg _).trans_lt hlt), coeff_eq_zero_of_natDegree_lt]
            · simp
            · rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega
        · simp only [LinearMap.comp_apply, map_sub, Polynomial.leval_apply]
          rw [← smul_eq_C_mul, map_smul, eval_smul, hr, smul_zero, sub_zero]
          exact hk')
    obtain ⟨S, hS, hS'⟩ :=
      exists_separable_add (snocWronskian f₁ g₀) (snocWronskian f₁ h) hL₀ (by
        intro r hr
        have := hh ⟨r, by rw [Multiset.mem_toFinset, mem_roots hL₀]; exact hr⟩
        simpa [Polynomial.leval_apply] using this)
    set B : ℝ := ∑ k ∈ h.support, ‖h.coeff k‖ with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hBk : ∀ k, ‖h.coeff k‖ ≤ B := by
      intro k
      by_cases hk : k ∈ h.support
      · exact Finset.single_le_sum (f := fun k => ‖h.coeff k‖) (fun _ _ => norm_nonneg _) hk
      · rw [notMem_support_iff.mp hk, norm_zero]; exact hB0
    obtain ⟨t, htS, ht⟩ := exists_norm_lt_notMem S hS (ε / (B + 1)) (by positivity)
    have hhE : ∀ m, E ≤ m → h.coeff m = 0 := by
      intro m hm
      rw [Polynomial.mem_degreeLT, degree_lt_iff_coeff_zero] at hhP
      exact hhP m hm
    refine ⟨Fin.snoc f₁ (g₀ + C t * h), ?_, ?_, ?_, ?_⟩
    · intro a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last, natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [coeff_add, coeff_C_mul, hhE m hm.le,
          coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt hm)]
        simp
      · simpa using h1 a
    · intro a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last, coeff_add, coeff_C_mul, hhE _ le_rfl, mul_zero, add_zero]
      · simpa using h2 a
    · intro a k
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.snoc_last, coeff_add, coeff_C_mul, add_sub_cancel_left, norm_mul]
        calc ‖t‖ * ‖h.coeff k‖ ≤ ‖t‖ * B := by gcongr; exact hBk k
          _ ≤ ‖t‖ * (B + 1) := by gcongr; linarith
          _ < ε / (B + 1) * (B + 1) := by gcongr
          _ = ε := by field_simp
      · simpa using h3 a k
    · rw [← snocWronskian_apply, map_add, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      exact hS' t htS

end SecantConjecture
