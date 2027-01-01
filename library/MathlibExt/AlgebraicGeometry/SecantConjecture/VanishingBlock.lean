/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import MathlibExt.Algebra.Polynomial.Wronskian
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.FoldedWronskian
import MathlibExt.AlgebraicGeometry.SecantConjecture.ConeExpansion
import MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian
import MathlibExt.Analysis.Calculus.Wronskian

/-!
# Evaluation determinants vanishing at points of an arc

Let `f` be a tuple of `p > 0` complex polynomials of degree less than `m + p`, with Wronskian
`c ∏ j, (X - ζ j)`, `c ≠ 0`, of degree `n`. Let `l` and `r` be real numbers which are not roots of
the Wronskian, and consider the arc of the real projective line from `l` to `r`: the interval
between them if `l < r` (put `ε = 1`), the complement of the closed interval if `r < l` (put
`ε = -1`). If `det (f a (x b)) = 0` for some `p` distinct points `x b` of this arc, then
`n ≤ m * p` and the angles `|arg (ε (l - ζ j) / (r - ζ j))|`, together with `m * p - n` times
`|arg ε|`, add up to at least `π` (`pi_le_sum_abs_arg`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- If all the `z j` are nonzero and a combination with nonnegative coefficients `q S`, `q ∅ > 0`,
of the products `∏ j ∉ S, z j` vanishes, the absolute values of the arguments of the `z j` add up
to at least `π`. -/
lemma pi_le_sum_abs_arg_of_cone (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) (q : Finset (Fin n) → ℝ)
    (hq0 : ∀ S, 0 ≤ q S) (hq1 : 0 < q ∅) (h : ∑ S, (q S : ℂ) * ∏ j ∈ Sᶜ, z j = 0) :
    Real.pi ≤ ∑ j, |(z j).arg| := by
  by_contra hlt
  push Not at hlt
  set Ap : ℝ := ∑ j, max (z j).arg 0 with hAp
  set Am : ℝ := ∑ j, max (-(z j).arg) 0 with hAm
  have hsum : Ap + Am = ∑ j, |(z j).arg| := by
    rw [hAp, hAm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total 0 (z j).arg with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  set θ : ℝ := (Ap - Am) / 2 with hθ
  have hkey : ∀ S : Finset (Fin n), 0 <
      ((∏ j ∈ Sᶜ, z j) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re := by
    intro S
    have h1 : ∏ j ∈ Sᶜ, z j = ((∏ j ∈ Sᶜ, ‖z j‖ : ℝ) : ℂ) *
        Complex.exp (((∑ j ∈ Sᶜ, (z j).arg : ℝ) : ℂ) * Complex.I) := by
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (Complex.norm_mul_exp_arg_mul_I _).symm
    have h2 : ∑ j ∈ Sᶜ, (z j).arg ≤ Ap := by
      calc ∑ j ∈ Sᶜ, (z j).arg ≤ ∑ j ∈ Sᶜ, max (z j).arg 0 :=
            Finset.sum_le_sum fun j _ => le_max_left _ _
        _ ≤ Ap := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => le_max_right _ _
    have h3 : -Am ≤ ∑ j ∈ Sᶜ, (z j).arg := by
      rw [neg_le, ← Finset.sum_neg_distrib]
      calc ∑ j ∈ Sᶜ, -(z j).arg ≤ ∑ j ∈ Sᶜ, max (-(z j).arg) 0 :=
            Finset.sum_le_sum fun j _ => le_max_left _ _
        _ ≤ Am := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => le_max_right _ _
    rw [h1, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    refine mul_pos (Finset.prod_pos fun j _ => norm_pos_iff.mpr (hz j))
        (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · rw [hθ]; linarith
    · rw [hθ]; linarith
  have h4 := congrArg (fun x : ℂ => (x * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re) h
  simp only [zero_mul, Complex.zero_re, Finset.sum_mul, Complex.re_sum, mul_assoc,
    Complex.re_ofReal_mul] at h4
  have h5 : 0 < ∑ S, q S * ((∏ j ∈ Sᶜ, z j) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re :=
    Finset.sum_pos' (fun S _ => mul_nonneg (hq0 S) (hkey S).le)
      ⟨∅, Finset.mem_univ _, mul_pos hq1 (hkey ∅)⟩
  exact h5.ne' h4

/-! ### Möbius transformation of a tuple -/

/-- The polynomial `(1 + e X) ^ N * f ((l + e r X) / (1 + e X))`, for `f` of degree at most `N`. -/
def mobiusTransform (N : ℕ) (l r e : ℂ) (f : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (N + 1), C (f.coeff k) * (C l + C (e * r) * X) ^ k * (1 + C e * X) ^ (N - k)

lemma mobiusTransform_eval {N : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ N) (l r e s : ℂ)
    (hs : 1 + e * s ≠ 0) :
    (mobiusTransform N l r e f).eval s =
      (1 + e * s) ^ N * f.eval ((l + e * r * s) / (1 + e * s)) := by
  rw [mobiusTransform, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by simpa [Nat.lt_succ_iff] using hk
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one]
  rw [div_pow, show N = (N - k) + k by omega, pow_add]
  have : (1 + e * s) ^ k ≠ 0 := pow_ne_zero _ hs
  rw [Nat.add_sub_cancel]
  field_simp

lemma iteratedDeriv_eval (P : ℂ[X]) (c : ℕ) :
    iteratedDeriv c (fun t => P.eval t) = fun t => (derivative^[c] P).eval t := by
  have h : Function.Semiconj (fun (P : ℂ[X]) t => P.eval t) derivative deriv := fun P =>
    funext fun t => (Polynomial.deriv P).symm
  rw [iteratedDeriv_eq_iterate]
  exact (h.iterate_right c P).symm

lemma wronskian_eval_eq (f : Fin p → ℂ[X]) (s : ℂ) :
    MetaMathlibExt.wronskian (fun a t => (f a).eval t) s = (Wr f).eval s := by
  rw [MetaMathlibExt.wronskian, wronskian_eval, jetDet]
  congr 1
  ext a c
  simp only [of_apply, jets]
  rw [iteratedDeriv_eval]

lemma wronskian_mobiusTransform_eval {N : ℕ} (f : Fin p → ℂ[X]) (hf : ∀ a, (f a).natDegree ≤ N)
    (l r e s : ℂ) (hs : 1 + e * s ≠ 0) :
    (Wr fun a => mobiusTransform N l r e (f a)).eval s = ((1 + e * s) ^ N) ^ p *
      ((e * (r - l) / (1 + e * s) ^ 2) ^ (p * (p - 1) / 2) *
        (Wr f).eval ((l + e * r * s) / (1 + e * s))) := by
  set T : ℂ → ℂ := fun t => (l + e * r * t) / (1 + e * t) with hT
  have hnhds : ∀ᶠ t in nhds s, 1 + e * t ≠ 0 := by
    have hc : Continuous fun t : ℂ => 1 + e * t := by fun_prop
    exact hc.continuousAt.eventually_ne hs
  rw [← wronskian_eval_eq, MetaMathlibExt.wronskian_congr_of_eventuallyEq
    (g := fun a t => (1 + e * t) ^ N * ((fun u => (f a).eval u) ∘ T) t)]
  · have hTd : ContDiffAt ℂ ((p - 1 : ℕ) : WithTop ℕ∞) T s := by
      apply ContDiffAt.div
      · fun_prop
      · fun_prop
      · exact hs
    have hfd : ∀ a, ContDiff ℂ ((p - 1 : ℕ) : WithTop ℕ∞) (fun u => (f a).eval u) := fun a => by
      simpa using Polynomial.contDiff_aeval (𝕜 := ℂ) (f a) _
    rw [MetaMathlibExt.wronskian_mul_left (fun t => (1 + e * t) ^ N)
      (fun a => (fun u => (f a).eval u) ∘ T) (by fun_prop)
      (fun a => (hfd a).contDiffAt.comp s hTd),
      MetaMathlibExt.wronskian_comp (fun a u => (f a).eval u) T hTd (fun a => (hfd a).contDiffAt),
      wronskian_eval_eq]
    have hder : deriv T s = e * (r - l) / (1 + e * s) ^ 2 := by
      have h1 : HasDerivAt (fun t : ℂ => l + e * r * t) (e * r) s := by
        simpa using ((hasDerivAt_id s).const_mul (e * r)).const_add l
      have h2 : HasDerivAt (fun t : ℂ => 1 + e * t) e s := by
        simpa using ((hasDerivAt_id s).const_mul e).const_add 1
      have h3 : HasDerivAt T _ s := h1.div h2 hs
      rw [h3.deriv]
      congr 1; ring
    rw [hder]
  · intro a
    filter_upwards [hnhds] with t ht
    exact mobiusTransform_eval (hf a) l r e t ht

/-- The Wronskian of the Möbius transform of a tuple. -/
lemma wronskian_mobiusTransform {m : ℕ} (f : Fin p → ℂ[X]) (hp : 0 < p)
    (hf : ∀ a, (f a).natDegree < m + p) (ζ : Fin n → ℂ) (c : ℂ)
    (hW : Wr f = C c * ∏ j, (X - C (ζ j))) (hn : n ≤ m * p) (l r e : ℂ) :
    (Wr fun a => mobiusTransform (m + p - 1) l r e (f a)) =
      C ((e * (r - l)) ^ (p * (p - 1) / 2) * c) * (1 + C e * X) ^ (m * p - n) *
        ∏ j, (C (l - ζ j) + C (e * (r - ζ j)) * X) := by
  have hfin : {s : ℂ | 1 + e * s = 0}.Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    rw [Set.mem_ofPred_eq] at hs ht
    have he : e ≠ 0 := by rintro rfl; simp at hs
    apply mul_left_cancel₀ he
    linear_combination hs - ht
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ hfin.infinite_compl
  intro s hs
  have hs' : 1 + e * s ≠ 0 := hs
  rw [Set.mem_ofPred_eq,
    wronskian_mobiusTransform_eval f (fun a => by have := hf a; omega) l r e s hs', hW]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_pow, eval_add, eval_one]
  set u := 1 + e * s with hu
  have h1 : ∀ j, (l + e * r * s) / u - ζ j = (l - ζ j + e * (r - ζ j) * s) * u⁻¹ := by
    intro j; field_simp; rw [hu]; ring
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : (m + p - 1) * p = (m * p - n) + 2 * (p * (p - 1) / 2) + n := by
    have h3 : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
    rw [h3]
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have : (m + (p + 1) - 1) * (p + 1) = m * (p + 1) + (p + 1) * (p + 1 - 1) := by
      simp only [Nat.add_sub_cancel]
      rw [show m + (p + 1) - 1 = m + p by omega]; ring
    omega
  rw [← pow_mul, h2, pow_add, pow_add, div_pow, pow_mul, inv_pow]
  field_simp
  congr 1
  exact Finset.prod_congr rfl fun j _ => by ring

lemma natDegree_wronskian_le {m : ℕ} (f : Fin p → ℂ[X]) (hf : ∀ a, (f a).natDegree < m + p)
    (hW : Wr f ≠ 0) : (Wr f).natDegree ≤ m * p := by
  obtain ⟨P, hP, hinj⟩ := exists_basisChange_natDegree_injective f
      (linearIndependent_of_polynomialWronskian_ne_zero f hW)
  set g := basisChange P f with hg
  have hwg : Wr g = Wr f := by rw [hg, wronskian_basisChange, hP]; simp
  have hdeg : ∀ a, (g a).natDegree < m + p := by
    intro a
    have h1 : 0 < m + p := lt_of_le_of_lt (Nat.zero_le _) (hf a)
    have h2 : (g a).natDegree ≤ m + p - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
      exact (natDegree_C_mul_le _ _).trans (by have := hf d; omega)
    omega
  obtain ⟨N, hN⟩ := exists_add_sum_eq_sum _ hinj
  obtain ⟨h1, -⟩ := wronskian_coeff_top g _ (fun a => le_rfl) N hN
  rw [← hwg]
  refine h1.trans ?_
  -- reflect the degrees
  have hinj' : Function.Injective fun a => m + p - 1 - (g a).natDegree := by
    intro a b hab
    apply hinj
    have := hdeg a; have := hdeg b
    simp only at hab ⊢
    omega
  obtain ⟨N', hN'⟩ := exists_add_sum_eq_sum _ hinj'
  have h2 : ∑ a, (m + p - 1 - (g a).natDegree) + ∑ a, (g a).natDegree = p * (m + p - 1) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (by have := hdeg a; omega)]
    simp
  have h3 : (∑ c : Fin p, (c : ℕ)) * 2 = p * (p - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) p]; exact Finset.sum_range_id_mul_two p
  have h4 : p * (m + p - 1) = m * p + p * (p - 1) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [show m + (p + 1) - 1 = m + p by omega, Nat.add_sub_cancel]; ring
  omega

lemma roots_sum_abs_arg (z : Fin n → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ((C c * ∏ j, (X + C (z j))).roots.map fun t => |(-t).arg|).sum = ∑ j, |(z j).arg| := by
  rw [roots_C_mul _ hc, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ => X_add_C_ne_zero _)]
  simp only [roots_X_add_C]
  rw [Multiset.map_bind]
  simp only [Multiset.map_singleton, neg_neg, Multiset.bind_singleton]
  rfl

/-- The bounds `n ≤ m * p` and `π` of the module docstring, for a vanishing determinant. -/
public theorem pi_le_sum_abs_arg {m : ℕ} (hp : 0 < p) (f : Fin p → ℂ[X])
    (hf : ∀ a, (f a).natDegree < m + p) (ζ : Fin n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hW : Wr f = C c * ∏ j, (X - C (ζ j))) (l r ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlr : 0 < ε * (r - l)) (hl : ∀ j, ζ j ≠ l) (hr : ∀ j, ζ j ≠ r) (x : Fin p → ℝ)
    (hx : Function.Injective x) (hxl : ∀ b, 0 < ε * (x b - l) / (r - x b))
    (h0 : (Matrix.of fun a b => (f a).eval (x b : ℂ)).det = 0) :
    n ≤ m * p ∧ Real.pi ≤ ∑ j, |((ε : ℂ) * (l - ζ j) / (r - ζ j)).arg| +
      (m * p - n : ℕ) * |(ε : ℂ).arg| := by
  have hW0 : Wr f ≠ 0 := by
    rw [hW]
    exact mul_ne_zero (by simpa using hc) (Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _)
  have hn : n ≤ m * p := by
    have h1 := natDegree_wronskian_le f hf hW0
    rw [hW, natDegree_C_mul hc, natDegree_prod _ _ fun j _ => X_sub_C_ne_zero _] at h1
    simpa using h1
  refine ⟨hn, ?_⟩
  have hε2 : (ε : ℂ) * ε = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hε0 : (ε : ℂ) ≠ 0 := fun h => by rw [h, zero_mul] at hε2; exact zero_ne_one hε2
  set g : Fin p → ℂ[X] := fun a => mobiusTransform (m + p - 1) l r ε (f a) with hg
  set w : Fin n → ℂ := fun j => (ε : ℂ) * (l - ζ j) / (r - ζ j) with hw
  -- the Wronskian of the transform
  set κ : ℂ := ((ε : ℂ) * (r - l)) ^ (p * (p - 1) / 2) * c * ε ^ (m * p - n) *
    ∏ j, ((ε : ℂ) * (r - ζ j)) with hκ
  have hrζ : ∀ j, (r : ℂ) - ζ j ≠ 0 := fun j => sub_ne_zero.mpr (hr j).symm
  have hlζ : ∀ j, (l : ℂ) - ζ j ≠ 0 := fun j => sub_ne_zero.mpr (hl j).symm
  have hκ0 : κ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) hc) (pow_ne_zero _ hε0))
      (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero hε0 (hrζ j))
    have : ((ε * (r - l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlr.ne'
    simpa using this
  have hWg : Wr g = C κ * ((X + C (ε : ℂ)) ^ (m * p - n) * ∏ j, (X + C (w j))) := by
    rw [hg, wronskian_mobiusTransform f hp hf ζ c hW hn]
    have e1 : (1 + C (ε : ℂ) * X : ℂ[X]) = C (ε : ℂ) * (X + C (ε : ℂ)) := by
      rw [mul_add, ← C_mul, hε2, C_1]; ring
    have e2 : ∀ j, (C ((l : ℂ) - ζ j) + C ((ε : ℂ) * (r - ζ j)) * X : ℂ[X]) =
        C ((ε : ℂ) * (r - ζ j)) * (X + C (w j)) := by
      intro j
      rw [mul_add, ← C_mul]
      have : (ε : ℂ) * (r - ζ j) * w j = l - ζ j := by
        rw [hw]; simp only
        have := hrζ j
        field_simp
        linear_combination (l - ζ j) * hε2
      rw [this]; ring
    simp only [e1, e2, Finset.prod_mul_distrib, mul_pow]
    rw [hκ]
    simp only [map_mul, map_pow, map_prod]
    ring
  have hWg0 : Wr g ≠ 0 := by
    rw [hWg]
    exact mul_ne_zero (by simpa using hκ0) (mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun j _ => X_add_C_ne_zero _))
  obtain ⟨n', z, hz, hcone⟩ := exists_cone_expansion hp g hWg0
  have hlcg : (Wr g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hWg0
  -- the sum over the roots
  have hsum : ∑ j, |(z j).arg| = ∑ j, |(w j).arg| + (m * p - n : ℕ) * |(ε : ℂ).arg| := by
    rw [← roots_sum_abs_arg z _ hlcg, ← hz, hWg, roots_C_mul _ hκ0, roots_mul, roots_pow,
      Multiset.map_add, Multiset.sum_add, add_comm]
    · congr 1
      · have := roots_sum_abs_arg w 1 one_ne_zero
        rwa [C_1, one_mul] at this
      · rw [roots_X_add_C, Multiset.map_nsmul, Multiset.sum_nsmul]
        simp
    · exact mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun j _ => X_add_C_ne_zero _)
  rw [← hsum]
  have hz0 : ∀ j, z j ≠ 0 := by
    intro j hj
    have h1 : (Wr g).eval 0 = 0 := by
      rw [hz, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
    rw [hWg] at h1
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, zero_add, eval_prod] at h1
    refine mul_ne_zero hκ0 (mul_ne_zero (pow_ne_zero _ hε0)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)) h1
    rw [hw]
    exact div_ne_zero (mul_ne_zero hε0 (hlζ j)) (hrζ j)
  -- the transformed points
  set y : Fin p → ℝ := fun b => ε * (x b - l) / (r - x b) with hy
  have hrx : ∀ b, r - x b ≠ 0 := fun b h => by
    have := hxl b; rw [h, div_zero] at this; exact lt_irrefl _ this
  have hε2' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1y : ∀ b, 1 + ε * y b = (r - l) / (r - x b) := by
    intro b
    have := hrx b
    rw [hy]; field_simp
    linear_combination (x b - l) * hε2'
  have hrl : r - l ≠ 0 := fun h => by rw [h, mul_zero] at hlr; exact lt_irrefl _ hlr
  have h1y0 : ∀ b, 1 + ε * y b ≠ 0 := fun b => by rw [h1y]; exact div_ne_zero hrl (hrx b)
  have hyx : ∀ b, (l + ε * r * y b) / (1 + ε * y b) = x b := by
    intro b
    have h2 := hrx b
    rw [h1y, hy]
    field_simp
    linear_combination (r * (x b - l)) * hε2'
  have hyi : Function.Injective y := by
    intro b b' hbb
    apply hx
    rw [← hyx b, ← hyx b', hbb]
  set σ := Tuple.sort y with hσ
  have hmono : StrictMono (y ∘ σ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hyi.comp σ.injective)
  obtain ⟨q, hq0, hq1, hq2⟩ := hcone (y ∘ σ) (fun j => hxl _) hmono
  have hdet : (Matrix.of fun i j => (g i).eval ((y ∘ σ) j : ℂ)).det = 0 := by
    have h2 : (Matrix.of fun i j => (g i).eval (((y ∘ σ) j : ℝ) : ℂ)) =
        Matrix.of fun i j => ((1 + ε * y (σ j) : ℝ) : ℂ) ^ (m + p - 1) *
          ((Matrix.of fun a b => (f a).eval (x b : ℂ)).submatrix id σ) i j := by
      ext i j
      have h3 : (1 : ℂ) + (ε : ℂ) * ((y (σ j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1y0 (σ j)
      simp only [of_apply, hg, Function.comp, Matrix.submatrix_apply, id]
      rw [mobiusTransform_eval (by have := hf i; omega) _ _ _ _ h3]
      congr 1
      · push_cast; rfl
      · congr 1
        rw [← hyx (σ j)]; push_cast; rfl
    rw [h2, Matrix.det_mul_row, Matrix.det_permute', h0, mul_zero, mul_zero]
  rw [hdet] at hq2
  exact pi_le_sum_abs_arg_of_cone z hz0 q hq0 hq1 ((mul_eq_zero.mp hq2.symm).resolve_left hlcg)

end SecantConjecture
