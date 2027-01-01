/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Cubic additive L-polynomials in characteristic five -/

namespace MetaMathlibExt
open Finset Polynomial
private abbrev F :=
  ZMod 5

private instance primeFiveBirch : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private def phase (a u v w : F) :=
  -u ^ 3 + 3 * u * v - 3 * w - a * u

private noncomputable def weight (a : F) (p : F[X]) :=
  ZMod.stdAddChar (phase a (p.reverse.coeff 1) (p.reverse.coeff 2) (p.reverse.coeff 3))

private theorem productW (a : F) (p q : F[X]) (hp : p.Monic) (hq : q.Monic) :
    weight a (p * q) = weight a p * weight a q := by
  unfold weight;
  rw [← AddChar.map_add_eq_mul,
    reverse_mul (by rw [hp.leadingCoeff, hq.leadingCoeff]; decide)]
  apply congrArg ZMod.stdAddChar
  have cv (k : ℕ) :
    (p.reverse * q.reverse).coeff k =
      ∑ i ∈ range (k + 1), p.reverse.coeff i * q.reverse.coeff (k - i) := by
    rw [coeff_mul]
    exact
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ p.reverse.coeff i * q.reverse.coeff j) k
  simp only [phase, cv, Finset.sum_range_succ, Finset.sum_range_zero];
  norm_num [hp.leadingCoeff, hq.leadingCoeff]; ring

private def c {n : ℕ} (v : Fin n → F) (j : ℕ) :=
  if h : j < n then v ⟨j, h⟩ else 0

private noncomputable def coeffSum (a : F) (n : ℕ) :=
  ∑ v : Fin n → F, ZMod.stdAddChar (phase a (c v 0) (c v 1) (c v 2))

private theorem c0 {n : ℕ} (u : F) (v : Fin n → F) : c (Fin.cons u v) 0 = u := by simp [c]

private theorem cs {n : ℕ} (u : F) (v : Fin n → F) (k : ℕ) :
    c (Fin.cons u v) (k + 1) = c v k := by
  by_cases h : k < n
  · simp only [c, dite_eq_left h, dite_eq_left (Nat.succ_lt_succ h)];
    exact @Fin.cons_succ n (fun _ ↦ F) u v ⟨k, h⟩
  · simp [c, h]

private theorem splitSum {n : ℕ} (f : (Fin (n + 1) → F) → ℂ) :
    ∑ v, f v = ∑ u, ∑ v, f (Fin.cons u v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ F)).sum_comp f, Fintype.sum_prod_type]; rfl

private theorem ortho (t : F) :
    (∑ x : F, ZMod.stdAddChar (t * x)) = if t = 0 then (5 : ℂ) else 0 := by
  simp_rw [mul_comm t];
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat] using
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar 5)

private noncomputable def B (a : F) :=
  ∑ x : F, ZMod.stdAddChar (x ^ 3 + a * x)

private theorem coeffs (a : F) :
    ∀ n, coeffSum a n = if n = 0 then 1 else if n = 1 then B a else if n = 2 then 5 else 0 := by
  intro n; rcases n with _ | n; · simp [coeffSum, c, phase]
  rcases n with _ | n
  · simp only [coeffSum, splitSum, c0, cs]
    simp only [univ_unique, phase, c, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
      not_lt_zero, sub_zero,
    sum_const, card_singleton, one_smul, zero_add, one_ne_zero, ↓reduceIte, B]
    apply Fintype.sum_equiv (Equiv.neg F); intro x; apply congrArg ZMod.stdAddChar
    change -x ^ 3 - a * x = (-x) ^ 3 + a * (-x); ring
  rcases n with _ | n
  · change coeffSum a 2 = 5; unfold coeffSum
    rw [splitSum]; simp only [c0, cs]; simp_rw [splitSum (n := 0)]
    simp only [univ_unique, phase, c, Order.lt_one_iff, ↓reduceDIte, Nat.reduceAdd,
      Fin.zero_eta, Fin.isValue,
    Fin.cons_zero, lt_self_iff_false, mul_zero, sub_zero, sum_const, card_singleton, one_smul]
    have e (u v : F) : -u ^ 3 + 3 * u * v - a * u = (-u ^ 3 - a * u) + (3 * u) * v := by ring
    simp_rw [e, AddChar.map_add_eq_mul, ← Finset.mul_sum, ortho]
    have nz : (3 : F) ≠ 0 := by decide
    simp [mul_eq_zero, nz, mul_ite]
  · change coeffSum a (n + 3) = 0
    unfold coeffSum; rw [splitSum]; simp_rw [splitSum (n := n + 1), splitSum (n := n), c0, cs]
    have zero (u v : F) : (∑ w : F, ZMod.stdAddChar (phase a u v w)) = 0 := by
      have e (w : F) : phase a u v w = (-u ^ 3 + 3 * u * v - a * u) + (-3) * w := by
        unfold phase; ring
      simp_rw [e, AddChar.map_add_eq_mul];
      rw [← Finset.mul_sum, ortho, ite_eq_right (by decide : (-3 : F) ≠ 0), mul_zero]
    simp only [c0, Finset.sum_const, nsmul_eq_mul];
    simp only [← Finset.mul_sum, zero, mul_zero, Finset.sum_const_zero]

private abbrev Mon (n : ℕ) :=
  { q : F[X] // q.Monic ∧ q.natDegree = n }

private noncomputable def coords (n : ℕ) : Mon n ≃ (Fin n → F) :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).trans
    (Fin.revPerm.arrowCongr (Equiv.refl F))

private theorem coord (n : ℕ) (p : Mon n) (k : ℕ) :
    c (coords n p) k = p.val.reverse.coeff (k + 1) := by
  rw [coeff_reverse, p.property.2]; by_cases h : k < n
  · rw [revAt_le (by omega), c, dite_eq_left h];
    change p.val.eraseLead.coeff (n - (k + 1)) = p.val.coeff (n - (k + 1))
    apply eraseLead_coeff_of_ne; rw [p.property.2]; omega
  · rw [revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [p.property.2]; omega)];
    simp [c, h]

private noncomputable def monicSum (a : F) (n : ℕ) [Fintype (Mon n)] : ℂ :=
  ∑ p : Mon n, weight a p.val

private theorem sums (a : F) (n : ℕ) [Fintype (Mon n)] : monicSum a n = coeffSum a n := by
  unfold monicSum coeffSum; apply Fintype.sum_equiv (coords n); intro p; simp only [coord];
  rfl

private noncomputable abbrev ψ :=
  (ZMod.stdAddChar : AddChar F ℂ)

private theorem pair2 : ψ 2 + ψ (-2) = -((1 + (Real.sqrt 5 : ℂ)) / 2) := by
  have neg (x : F) : ψ (-x) = (starRingEnd ℂ) (ψ x) := by
    rw [ψ.map_neg_eq_inv]
    exact Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))
  rw [neg, Complex.add_conj]
  have eq : ψ 2 = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := 5) (2 : ℤ); convert h using 1 <;> norm_num; ring
  rw [eq, Complex.exp_mul_I]; norm_cast
  have e : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five];
    ring
  have s0 : (Complex.sin (4 * (Real.pi : ℂ) / 5)).im = 0 := by
    exact_mod_cast Complex.sin_ofReal_im (4 * Real.pi / 5)
  simpa [e, s0] using
    (show 2 * Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 2) by rw [e]; ring)

private theorem bothPairs : ψ 1 + ψ (-1) = ((Real.sqrt 5 : ℂ) - 1) / 2 := by
  have h := ortho 1; rw [ite_eq_right (by decide : (1 : F) ≠ 0)] at h
  have v := (ZMod.finEquiv 5).toEquiv.sum_comp (fun x : F ↦ ZMod.stdAddChar ((1 : F) * x))
  rw [← v] at h;
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, one_mul] at h
  change ψ 0 + (ψ 1 + (ψ 2 + (ψ (-2) + (ψ (-1) + 0)))) = 0 at h
  rw [AddChar.map_zero_eq_one] at h; linear_combination h - pair2

private theorem birches :
    ∀ a : F,
      B a =
        ![0, (5 - (Real.sqrt 5 : ℂ)) / 2, -(Real.sqrt 5 : ℂ), (Real.sqrt 5 : ℂ),
            (5 + (Real.sqrt 5 : ℂ)) / 2]
          ⟨a.val, a.val_lt⟩ := by
  intro a; unfold B; rw [← (ZMod.finEquiv 5).toEquiv.sum_comp];
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  fin_cases a
  · change ψ 0 + (ψ 1 + (ψ (-2) + (ψ 2 + (ψ (-1) + 0)))) = 0
    rw [AddChar.map_zero_eq_one]; linear_combination bothPairs + pair2
  · change ψ 0 + (ψ 2 + (ψ 0 + (ψ 0 + (ψ (-2) + 0)))) = (5 - (Real.sqrt 5 : ℂ)) / 2
    rw [AddChar.map_zero_eq_one]; linear_combination pair2
  · change ψ 0 + (ψ (-2) + (ψ 2 + (ψ (-2) + (ψ 2 + 0)))) = -(Real.sqrt 5 : ℂ)
    rw [AddChar.map_zero_eq_one]; linear_combination 2 * pair2
  · change ψ 0 + (ψ (-1) + (ψ (-1) + (ψ 1 + (ψ 1 + 0)))) = (Real.sqrt 5 : ℂ)
    rw [AddChar.map_zero_eq_one]; linear_combination 2 * bothPairs
  · change ψ 0 + (ψ 0 + (ψ 1 + (ψ (-1) + (ψ 0 + 0)))) = (5 + (Real.sqrt 5 : ℂ)) / 2
    rw [AddChar.map_zero_eq_one]; linear_combination bothPairs

private noncomputable def btab : Fin 5 → ℝ :=
  ![0, (5 - Real.sqrt 5) / 2, -Real.sqrt 5, Real.sqrt 5, (5 + Real.sqrt 5) / 2]

private theorem realB (a : F) : B a = (btab ⟨a.val, a.val_lt⟩ : ℂ) := by
  rw [birches]
  generalize (⟨a.val, a.val_lt⟩ : Fin 5) = j; fin_cases j <;> norm_num [btab]

private theorem small (a : F) : ‖B a‖ < 2 * Real.sqrt 5 := by
  rw [realB, Complex.norm_real, Real.norm_eq_abs]; generalize (⟨a.val, a.val_lt⟩ : Fin 5) = j
  have s := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); have n := Real.sqrt_nonneg (5 : ℝ)
  have lo : 2 < Real.sqrt 5 := by nlinarith
  fin_cases j <;> rw [abs_lt] <;> constructor <;> norm_num [btab] <;> linarith

private theorem reciprocal (a : F) (u : ℂ) (eq : u ^ 2 + B a * u + 5 = 0) :
    ‖u‖ = Real.sqrt 5 := by
  let b := btab ⟨a.val, a.val_lt⟩; have hb : B a = (b : ℂ) := realB a
  rw [hb] at eq; have r := congrArg Complex.re eq; have i := congrArg Complex.im eq
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero,
    Complex.re_ofNat, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.im_ofNat,
    Complex.zero_im] at r i
  have bound := small a; rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_lt] at bound
  have pos := mul_pos (sub_pos.mpr bound.2) (by linarith [bound.1] : 0 < 2 * Real.sqrt 5 + b)
  have d : b ^ 2 < 20 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have ne : u.im ≠ 0 := by intro e; rw [e] at r; nlinarith [sq_nonneg (2 * u.re + b)]
  have h : u.im * (2 * u.re + b) = 0 := by linear_combination i
  have x : 2 * u.re + b = 0 := (mul_eq_zero.mp h).resolve_left ne
  have norm : ‖u‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination -r + u.re * x
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), norm_nonneg u,
    Real.sqrt_nonneg (5 : ℝ)]

/-- **The five cubic additive L-polynomials over the field with five elements**

For $a\in\mathbb F_5$ put $e(t)=\exp(2\pi it/5)$ and $B(a)=\sum_x e(x^3+ax)$.
A monic polynomial with leading coefficients $1,u,v,w$ has character
$e(-u^3+3uv-3w-au)$, using zero for missing coefficients. Multiplying monic polynomials
multiplies their characters. Their degree sums give the polynomial $1+B(a)T+5T^2$;
all coefficients of degree at least three vanish. For $a=0,1,2,3,4$ the linear
coefficients are $0,(5-\sqrt5)/2,-\sqrt5,\sqrt5,(5+\sqrt5)/2$. All are smaller than
$2\sqrt5$ in absolute value. The reciprocal roots of every polynomial have modulus $\sqrt5$.

Source: Emmanuel Kowalski, [Exponential sums over finite fields: elementary methods](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=77),
§5.3, Examples 5.12–5.13, pp. 75–76. Summing the three freely varying leading coefficients
gives the cancellations; the five linear coefficients are evaluated in the stated field. -/
public theorem five_cubic_additive_l_polynomials_at_five :
    let W (a : ZMod 5) (p : (ZMod 5)[X]) :=
      let r := p.reverse
      ZMod.stdAddChar
        (-(r.coeff 1) ^ 3 + 3 * r.coeff 1 * r.coeff 2 - 3 * r.coeff 3 - a * r.coeff 1)
    let V (a : ZMod 5) := ∑ x : ZMod 5, ZMod.stdAddChar (x ^ 3 + a * x)
    (∀ (a : ZMod 5) (p q : (ZMod 5)[X]), p.Monic → q.Monic → W a (p * q) = W a p * W a q) ∧
      (∀ (a : ZMod 5) (n : ℕ) [Fintype { p : (ZMod 5)[X] // p.Monic ∧ p.natDegree = n }],
          (∑ p : { p : (ZMod 5)[X] // p.Monic ∧ p.natDegree = n }, W a p.val) =
            if n = 0 then 1 else if n = 1 then V a else if n = 2 then 5 else 0) ∧
        (∀ a : ZMod 5,
            V a =
              ![0, (5 - (Real.sqrt 5 : ℂ)) / 2, -(Real.sqrt 5 : ℂ), (Real.sqrt 5 : ℂ),
                  (5 + (Real.sqrt 5 : ℂ)) / 2]
                ⟨a.val, a.val_lt⟩) ∧
          (∀ a : ZMod 5, ‖V a‖ < 2 * Real.sqrt 5) ∧
            (∀ (a : ZMod 5) (u : ℂ), u ^ 2 + V a * u + 5 = 0 → ‖u‖ = Real.sqrt 5) := by
  intro W V; refine ⟨productW, ?_, birches, ?_, ?_⟩
  · intro a n ft; have h : monicSum a n = _ := (sums a n).trans (coeffs a n)
    exact h
  · exact small
  · exact reciprocal

end MetaMathlibExt
