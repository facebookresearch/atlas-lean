/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SuperFibocatalan
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real factors of the bivariate Lucas polynomials

Pairing each nonreal primitive root of unity $z$ with its conjugate gives the factor
$s^2 + |1+z|^2 t$. We form the product over the roots in the upper half-plane. To check
that the atoms multiply to the Lucas polynomial, it suffices to evaluate for $s,t>0$;
there the characteristic roots are distinct and nonzero.

## References

* B. E. Sagan and J. Tirrell, *Lucas atoms*, Advances in Mathematics 374 (2020), 107387,
  Proposition 2.2, pp. 6–7 (the factorization used in Theorem 1.1, p. 3).
* K. Killpatrick, *Super FiboCatalan Numbers and Their Lucas Analogues*, Journal of Integer
  Sequences 28 (2025), Article 25.5.8, Theorem 1.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.SuperFibocatalanWanted MvPolynomial
open scoped ComplexConjugate NNReal

private noncomputable def upperRoots (d : ℕ) : Finset ℂ :=
  (primitiveRoots d ℂ).filter fun z => 0 < z.im

private noncomputable def nnAtom (d : ℕ) : MvPolynomial (Fin 2) ℝ≥0 :=
  if d = 2 then X 0 else ∏ z ∈ upperRoots d, (X 0 ^ 2 + C (‖1 + z‖₊ ^ 2) * X 1)

private theorem root_mul_conj {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ∈ primitiveRoots d ℂ) :
    z * conj z = 1 := by
  have h := (mem_primitiveRoots hd).mp hz
  rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one hd.ne']
  norm_num

private theorem prod_pair_conj {d : ℕ} (hd : 2 < d) (f : ℂ → ℂ) :
    ∏ z ∈ primitiveRoots d ℂ, f z = ∏ z ∈ upperRoots d, (f z * f (conj z)) := by
  classical
  have hp : 0 < d := by omega
  have hc {z : ℂ} (hz : z ∈ primitiveRoots d ℂ) : conj z ∈ primitiveRoots d ℂ :=
    (mem_primitiveRoots hp).mpr (((mem_primitiveRoots hp).mp hz).map_of_injective
      (f := conj) (starRingEnd ℂ).injective)
  have hi {z : ℂ} (hz : z ∈ primitiveRoots d ℂ) : z.im ≠ 0 := by
    intro h
    have hconj : conj z = z := Complex.ext (by simp) (by simp [h])
    apply ((mem_primitiveRoots hp).mp hz).pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) hd
    simpa [pow_two, hconj] using root_mul_conj hp hz
  have hset : ((primitiveRoots d ℂ).filter fun z => ¬ 0 < z.im) =
      (upperRoots d).image (conj : ℂ → ℂ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨conj z, Finset.mem_filter.mpr ⟨hc hz, ?_⟩, by simp⟩
      simpa using lt_of_le_of_ne (le_of_not_gt hz') (hi hz)
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hc hw, by simpa using hw'.le⟩
  rw [← Finset.prod_filter_mul_prod_filter_not (primitiveRoots d ℂ) (fun z => 0 < z.im) f,
    hset, Finset.prod_image (starRingEnd ℂ).injective.injOn, Finset.prod_mul_distrib]
  rfl

private theorem eval_atom {d : ℕ} (hd : 2 ≤ d) (x : Fin 2 → ℝ) (a b : ℂ)
    (hs : (x 0 : ℂ) = a + b) (ht : (x 1 : ℂ) = -(a * b)) :
    (eval x (MvPolynomial.map NNReal.toRealHom (nnAtom d)) : ℂ) =
      ∏ z ∈ primitiveRoots d ℂ, (a - z * b) := by
  classical
  rcases eq_or_lt_of_le hd with rfl | hd
  · have htwo : primitiveRoots 2 ℂ = {-1} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      simp only [mem_primitiveRoots two_pos]
      exact ⟨IsPrimitiveRoot.neg_one 0 (by decide),
        fun _ => IsPrimitiveRoot.eq_neg_one_of_two_right⟩
    simp [nnAtom, htwo, hs]
  rw [prod_pair_conj hd]
  simp only [nnAtom, ite_eq_right hd.ne', map_prod, MvPolynomial.map_X, MvPolynomial.map_C,
    map_add, map_pow, map_mul, eval_X, eval_C, Complex.ofReal_prod, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, hs, ht]
  apply Finset.prod_congr rfl
  intro z hz
  have h := root_mul_conj (by omega : 0 < d) (Finset.mem_filter.mp hz).1
  change (a + b) ^ 2 + (‖1 + z‖ : ℂ) ^ 2 * -(a * b) = _
  rw [← Complex.mul_conj', map_add, map_one]
  linear_combination -(b * (a + b)) * h

private theorem prod_linear_factors {n : ℕ} (hn : 0 < n) (a b : ℂ) (hb : b ≠ 0) :
    ∏ d ∈ n.divisors, ∏ z ∈ primitiveRoots d ℂ, (a - z * b) = a ^ n - b ^ n := by
  classical
  have hfactor (d : ℕ) (hd : d ∈ n.divisors) :
      ∏ z ∈ primitiveRoots d ℂ, (a - z * b) =
        b ^ d.totient * (Polynomial.cyclotomic d ℂ).eval (a / b) := by
    have hprim := Complex.isPrimitiveRoot_exp d (Nat.pos_of_mem_divisors hd).ne'
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod,
      ← hprim.card_primitiveRoots, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro z _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Nat.sum_totient, ← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero n hb)]

private theorem eval_lucas_binet (E : MvPolynomial (Fin 2) ℤ →+* ℂ) (a b : ℂ)
    (hs : E (X 0) = a + b) (ht : E (X 1) = -(a * b)) (n : ℕ) :
    (a - b) * E (lucasPoly n) = a ^ n - b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasPoly]
  | one => simp [lucasPoly]
  | more n ih₀ ih₁ =>
    rw [lucasPoly, map_add, map_mul, map_mul, hs, ht]
    linear_combination (a + b) * ih₁ - a * b * ih₀

private theorem exists_characteristic_roots (s t : ℝ) (ht : 0 < t) :
    ∃ a b : ℂ, (s : ℂ) = a + b ∧ (t : ℂ) = -(a * b) ∧ a ≠ b ∧ b ≠ 0 := by
  let r := Real.sqrt (s ^ 2 + 4 * t)
  have hpos : 0 < s ^ 2 + 4 * t := by positivity
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hsq : r ^ 2 = s ^ 2 + 4 * t := Real.sq_sqrt hpos.le
  let a := (s + r) / 2
  let b := (s - r) / 2
  have hab : t = -(a * b) := by dsimp [a, b]; nlinarith
  refine ⟨a, b, ?_, by exact_mod_cast hab, ?_, ?_⟩
  · exact_mod_cast (show s = a + b by dsimp [a, b]; ring)
  · exact_mod_cast (show a ≠ b by dsimp [a, b]; linarith)
  · exact_mod_cast (show b ≠ 0 by rintro h; simp [h] at hab; linarith)

/-- **Real Lucas atom factorization.** There are polynomials $A_d \in \mathbb{R}[s,t]$ whose
coefficients are nonnegative for $d\ge2$, such that for every $n\ge1$ the Lucas polynomial
$\{n\}$ is the product of $A_d$ over the divisors $d\ge2$ of $n$. Here $\{0\}=0$, $\{1\}=1$,
and $\{n+2\}=s\{n+1\}+t\{n\}$.

Source: Sagan and Tirrell, *Lucas atoms*, Proposition 2.2, pp. 6–7, with coefficients viewed
in $\mathbb{R}$. -/
public theorem exists_lucasRealAtoms :
    ∃ A : ℕ → MvPolynomial (Fin 2) ℝ, (∀ n, 2 ≤ n → ∀ σ, 0 ≤ (A n).coeff σ) ∧
      (∀ n, 0 < n → MvPolynomial.map (Int.castRingHom ℝ) (lucasPoly n) =
        ∏ d ∈ n.divisors.filter (2 ≤ ·), A d) := by
  classical
  refine ⟨fun d => MvPolynomial.map NNReal.toRealHom (nnAtom d), ?_, ?_⟩
  · intro n _ σ
    rw [coeff_map]
    exact NNReal.coe_nonneg _
  intro n hn
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  obtain ⟨a, b, hs, ht, hab, hb⟩ :=
    exists_characteristic_roots (x 0) (x 1) (hx 1 (Set.mem_univ _))
  let E := Complex.ofRealHom.comp ((eval x).comp (MvPolynomial.map (Int.castRingHom ℝ)))
  have hL := eval_lucas_binet E a b (by simpa [E] using hs) (by simpa [E] using ht) n
  let F := fun d => ∏ z ∈ primitiveRoots d ℂ, (a - z * b)
  have hF : F 1 = a - b := by simp [F, IsPrimitiveRoot.primitiveRoots_one]
  have hset : n.divisors.filter (2 ≤ ·) = n.divisors.erase 1 := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hd, h2⟩
      exact ⟨by omega, hd⟩
    · rintro ⟨h1, hd⟩
      have hp := Nat.pos_of_mem_divisors hd
      exact ⟨hd, by omega⟩
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  change (a - b) * E (lucasPoly n) = _
  rw [hL, ← prod_linear_factors hn a b hb]
  simp only [map_prod, Complex.ofReal_prod]
  rw [Finset.prod_congr rfl (fun d hd => eval_atom (Finset.mem_filter.mp hd).2 x a b hs ht),
    hset, ← hF]
  exact (Finset.mul_prod_erase n.divisors F (Nat.one_mem_divisors.mpr hn.ne')).symm

end MetaMathlibExt
