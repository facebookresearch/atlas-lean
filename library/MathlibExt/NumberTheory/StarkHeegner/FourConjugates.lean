/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.TraceSeparation
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A four-evaluation Liouville bound

Integer traces of powers give integral power sums for the four polynomial evaluations obtained
by inverting either unit. Newton's identities suffice even if some of the evaluations vanish.
-/

namespace MetaMathlibExt.StarkHeegner

open MvPolynomial

/-- **Evaluation at a pair of real numbers.** An integer polynomial $P$ in two variables is
sent to $P(u,v)$ by ordinary substitution.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§4, (6.7))][openmaths2026twologsi]. -/
@[expose] public noncomputable def evalPair (u v : ℝ) : MvPolynomial (Fin 2) ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) ![u, v]

private lemma four_trace {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {t s : ℤ}
    (hT : u + u⁻¹ = t) (hS : v + v⁻¹ = s) (p : MvPolynomial (Fin 2) ℤ) :
    ∃ z : ℤ, evalPair u v p + evalPair u v⁻¹ p + evalPair u⁻¹ v p + evalPair u⁻¹ v⁻¹ p = z := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    obtain ⟨x, hx⟩ := trace_powers hu hT (d 0)
    obtain ⟨y, hy⟩ := trace_powers hv hS (d 1)
    refine ⟨a * x * y, ?_⟩
    delta evalPair
    simp only [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show (Int.castRingHom ℝ) a = (a : ℝ) from rfl, Int.cast_mul,
      ← hx, ← hy, inv_pow]
    ring
  | add p q hp hq =>
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by simp only [map_add, Int.cast_add, ← hx, ← hy]; ring⟩

private lemma int_gap {x : ℝ} (hn : x ≠ 0) (h : ∃ z : ℤ, x = z) : 1 ≤ |x| := by
  obtain ⟨z, rfl⟩ := h
  have hz : z ≠ 0 := by exact_mod_cast hn
  exact_mod_cast (abs_pos.mpr hz : (1 : ℤ) ≤ |z|)

private lemma four_product {a b c d M : ℝ} (ha : a ≠ 0) (hm : 1 ≤ M)
    (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (ht : ∀ n : ℕ, ∃ z : ℤ, a ^ n + b ^ n + c ^ n + d ^ n = z) :
    1 ≤ 24 * |a| * M ^ 3 := by
  obtain ⟨t, ht₁⟩ := ht 1
  obtain ⟨v, ht₂⟩ := ht 2
  obtain ⟨w, ht₃⟩ := ht 3
  obtain ⟨z, ht₄⟩ := ht 4
  simp only [pow_one] at ht₁
  let f (x : ℝ) := if x = 0 then 1 else x
  have hn (x : ℝ) : f x ≠ 0 := by
    dsimp [f]; split <;> simp_all only [one_ne_zero, not_false_eq_true]
  have hfm (x : ℝ) (hx : |x| ≤ M) : |f x| ≤ M := by dsimp [f]; split <;> simp_all only [abs_one]
  have h2 : 2 * (a*b + a*c + a*d + b*c + b*d + c*d) = (t : ℝ)^2 - v := by
    rw [← ht₁, ← ht₂]; ring
  have h3 : 6 * (a*b*c + a*b*d + a*c*d + b*c*d) = (t : ℝ)^3 - 3*t*v + 2*w := by
    rw [← ht₁, ← ht₂, ← ht₃]; ring
  have h4 : 24 * a * b * c * d = (t : ℝ)^4 - 6*t^2*v + 3*v^2 + 8*t*w - 6*z := by
    rw [← ht₁, ← ht₂, ← ht₃, ← ht₄]; ring
  have hZ : ∃ j : ℤ, 24 * a * f b * f c * f d = j := by
    by_cases hB : b = 0 <;> by_cases hC : c = 0 <;> by_cases hD : d = 0
    all_goals simp only [f, hB, hC, hD, ite_true, ite_false, mul_one] at *
    · exact ⟨24*t, by push_cast; linarith only [ht₁]⟩
    · exact ⟨12*(t^2-v), by push_cast; linarith only [h2]⟩
    · exact ⟨12*(t^2-v), by push_cast; linarith only [h2]⟩
    · exact ⟨4*(t^3-3*t*v+2*w), by push_cast; linarith only [h3]⟩
    · exact ⟨12*(t^2-v), by push_cast; linarith only [h2]⟩
    · exact ⟨4*(t^3-3*t*v+2*w), by push_cast; linarith only [h3]⟩
    · exact ⟨4*(t^3-3*t*v+2*w), by push_cast; linarith only [h3]⟩
    · exact ⟨t^4-6*t^2*v+3*v^2+8*t*w-6*z, by exact_mod_cast h4⟩
  have hnon : 24 * a * f b * f c * f d ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) (hn b)) (hn c))
      (hn d)
  have h := int_gap hnon hZ
  simp only [abs_mul, Nat.abs_ofNat] at h
  apply h.trans
  rw [pow_succ, pow_two]
  calc
    _ ≤ 24 * |a| * M * M * M := by
      gcongr <;> first | exact hfm _ hb | exact hfm _ hc | exact hfm _ hd
    _ = _ := by ring

/-- **Four-conjugate lower bound.** Let $u,v>0$ have integral traces $u+u^{-1},v+v^{-1}$,
and $P$ be an integer polynomial in two variables. Suppose $P(u,v)\ne0$ and the three values
obtained by inverting one or both arguments have absolute value at most $M\ge1$. Then
$1\le24|P(u,v)|M^3$. This also holds if some of the other three evaluations vanish.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§§4, 7, (6.7) and (6.16))][openmaths2026twologsi]. The trace proof is specific to two units. -/
public theorem polynomial_four_conjugate_bound {u v M : ℝ} (hu : 0 < u) (hv : 0 < v) {t s : ℤ}
    (hT : u + u⁻¹ = t) (hS : v + v⁻¹ = s) (p : MvPolynomial (Fin 2) ℤ)
    (hp : evalPair u v p ≠ 0) (hM : 1 ≤ M) (hb : |evalPair u v⁻¹ p| ≤ M)
    (hc : |evalPair u⁻¹ v p| ≤ M) (hd : |evalPair u⁻¹ v⁻¹ p| ≤ M) :
    1 ≤ 24 * |evalPair u v p| * M ^ 3 := by
  apply four_product hp hM hb hc hd
  intro n
  simpa only [map_pow] using four_trace hu hv hT hS (p ^ n)

end MetaMathlibExt.StarkHeegner
