/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.ZigZagExpanderFamily

/-!
# Explicit computable expander family via the RVW zig-zag product

This file constructs `explicitExpanderFamily : ExpanderFamily`, a completely computable family of
`(37^(8*(level+1)), 37^4, 2/5)`-expanders obtained by plugging the Reingold-Vadhan-Wigderson
abelian Cayley base graph `H` on `(Fin 8 → ZMod 37)` into `RotationMap.zigzagFamily`.

## Main definitions and results

* `baseExpanderRot`: elementary `ℕ`-arithmetic rotation map for the base `(37^8, 37^2, 1/5)`
  Cayley expander on `Fin 8 → ZMod 37` with labels `ZMod 37 × ZMod 37`.
* `zigzagNatRot`: elementary `ℕ`-arithmetic rotation map for the recursive zig-zag family
  (`level = 0` is `H²`; `level + 1` is `(G_level²)^{relabel} ⓩ H`).
* `explicitExpanderFamily`: the resulting `ExpanderFamily` with `base = 37^8`, `deg = 37^4`,
  `rot = zigzagNatRot`, and spectral parameter `≤ 2 / 5`.

## References

* [O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders* (§1.2, Fact 1.2, Theorems 1.3–1.4; §3.1, Theorem 3.2; §5.2, Proposition
  5.3)][reingold2002entropy]: the base Cayley graph, the zig-zag eigenvalue bound and the recursive
  family.
* [I. Dinur, *The PCP theorem by gap amplification* (Lemma 2.2)][dinur2005pcp]: the need for an
  explicit expander family.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open Finset Matrix MathlibExt.Combinatorics

/-- **Base rotation map on `ℕ` for the RVW Cayley expander.**
Encodes vertices `v < 37^8` as 8 base-37 digits `(x₀, …, x₇) ∈ (ZMod 37)^8` (least-significant
digit first) and edge labels `p < 37^2` as `(a, b) = (p / 37, p % 37) ∈ (ZMod 37)^2`. Computes the
involution `(x, (a, b)) ↦ (fun j => x j + b * a^j, (a, -b))` using elementary `ℕ` arithmetic. -/
def baseExpanderRot (v p : ℕ) : ℕ × ℕ :=
  let a := p / 37
  let b := p % 37
  let a2 := a * a % 37
  let a3 := a2 * a % 37
  let a4 := a3 * a % 37
  let a5 := a4 * a % 37
  let a6 := a5 * a % 37
  let a7 := a6 * a % 37
  let v1 := v / 37
  let v2 := v1 / 37
  let v3 := v2 / 37
  let v4 := v3 / 37
  let v5 := v4 / 37
  let v6 := v5 / 37
  let v7 := v6 / 37
  let d0 := (v % 37 + b) % 37
  let d1 := (v1 % 37 + b * a) % 37
  let d2 := (v2 % 37 + b * a2) % 37
  let d3 := (v3 % 37 + b * a3) % 37
  let d4 := (v4 % 37 + b * a4) % 37
  let d5 := (v5 % 37 + b * a5) % 37
  let d6 := (v6 % 37 + b * a6) % 37
  let d7 := (v7 % 37 + b * a7) % 37
  let v' :=
    d0 + 37 * (d1 + 37 * (d2 + 37 * (d3 + 37 * (d4 + 37 * (d5 + 37 * (d6 + 37 * d7))))))
  let p' := a * 37 + (37 - b) % 37
  (v', p')

/-- **Range preservation of `baseExpanderRot`.** -/
theorem baseExpanderRot_lt (v p : ℕ) (hp : p < 37 ^ 2) :
    (baseExpanderRot v p).1 < 37 ^ 8 ∧ (baseExpanderRot v p).2 < 37 ^ 2 := by
  dsimp only [baseExpanderRot]
  constructor <;> omega

/-- **Concrete `ℕ`-indexed rotation map of the zig-zag expander family.**
At `level = 0` this implements `H²` on `37^8` vertices of degree `37^4`. At `level + 1` it
implements `(G_level²)^{relabel} ⓩ H` on `(37^8)^(level + 2)` vertices of degree `37^4`,
unpacking and packing vertices in base `37^8` and labels in bases `37^2` and `37^4`. -/
def zigzagNatRot : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, v, p =>
      let q := baseExpanderRot v (p / 37 ^ 2)
      let r := baseExpanderRot q.1 (p % 37 ^ 2)
      (r.1, r.2 * 37 ^ 2 + q.2)
  | level + 1, v, p =>
      let a := baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)
      let s1 := zigzagNatRot level (v / 37 ^ 8) (a.1 / 37 ^ 4)
      let s2 := zigzagNatRot level s1.1 (a.1 % 37 ^ 4)
      let c := baseExpanderRot (s2.2 * 37 ^ 4 + s1.2) (p % 37 ^ 2)
      (s2.1 * 37 ^ 8 + c.1, c.2 * 37 ^ 2 + a.2)

/-- **Base-case definitional equation for `zigzagNatRot`.** -/
theorem zigzagNatRot_zero (v p : ℕ) :
    zigzagNatRot 0 v p =
      let q := baseExpanderRot v (p / 37 ^ 2)
      let r := baseExpanderRot q.1 (p % 37 ^ 2)
      (r.1, r.2 * 37 ^ 2 + q.2) :=
  rfl

/-- **Recursive-step definitional equation for `zigzagNatRot`.** -/
theorem zigzagNatRot_succ (level v p : ℕ) :
    zigzagNatRot (level + 1) v p =
      let a := baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)
      let s1 := zigzagNatRot level (v / 37 ^ 8) (a.1 / 37 ^ 4)
      let s2 := zigzagNatRot level s1.1 (a.1 % 37 ^ 4)
      let c := baseExpanderRot (s2.2 * 37 ^ 4 + s1.2) (p % 37 ^ 2)
      (s2.1 * 37 ^ 8 + c.1, c.2 * 37 ^ 2 + a.2) :=
  rfl

/-- **Range preservation of `zigzagNatRot`.** -/
theorem zigzagNatRot_lt (level v p : ℕ) (hv : v < (37 ^ 8) ^ (level + 1)) (hp : p < 37 ^ 4) :
    (zigzagNatRot level v p).1 < (37 ^ 8) ^ (level + 1) ∧
    (zigzagNatRot level v p).2 < 37 ^ 4 := by
  induction level generalizing v p with
  | zero =>
    rw [pow_one] at hv ⊢
    dsimp only [zigzagNatRot]
    have hq := baseExpanderRot_lt v (p / 37 ^ 2) (by omega)
    have hr := baseExpanderRot_lt (baseExpanderRot v (p / 37 ^ 2)).1 (p % 37 ^ 2) (by omega)
    exact ⟨hr.1, by omega⟩
  | succ level ih =>
    dsimp only [zigzagNatRot]
    have hpow : (37 ^ 8) ^ (level + 2) = (37 ^ 8) ^ (level + 1) * 37 ^ 8 := by
      rw [pow_succ]
    have hdiv : v / 37 ^ 8 < (37 ^ 8) ^ (level + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact hpow ▸ hv
    have ha := baseExpanderRot_lt (v % 37 ^ 8) (p / 37 ^ 2) (by omega)
    have hs1 := ih (v / 37 ^ 8)
      ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4) hdiv (by omega)
    have hs2 := ih
      (zigzagNatRot level (v / 37 ^ 8)
        ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4)).1
      ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 % 37 ^ 4) hs1.1 (by omega)
    have hc := baseExpanderRot_lt
      ((zigzagNatRot level
        (zigzagNatRot level (v / 37 ^ 8)
          ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4)).1
        ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 % 37 ^ 4)).2 * 37 ^ 4 +
        (zigzagNatRot level (v / 37 ^ 8)
          ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4)).2)
      (p % 37 ^ 2) (by omega)
    refine ⟨?_, by omega⟩
    rw [hpow]
    have hmul :
        ((zigzagNatRot level
          (zigzagNatRot level (v / 37 ^ 8)
            ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4)).1
          ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 % 37 ^ 4)).1 + 1) * 37 ^ 8 ≤
        (37 ^ 8) ^ (level + 1) * 37 ^ 8 :=
      Nat.mul_le_mul_right (37 ^ 8) hs2.1
    linarith [hc.1]

/-! ### RVW abelian Cayley base expander and spectral bound -/

private abbrev BaseV := Fin 8 → ZMod 37

private abbrev BaseL := ZMod 37 × ZMod 37

private def baseGen (p : BaseL) : BaseV :=
  fun j => p.2 * p.1 ^ (j : ℕ)

private def baseH : RotationMap BaseV BaseL where
  rot p := (p.1 + baseGen p.2, (p.2.1, -p.2.2))
  rot_rot p := by
    rcases p with ⟨x, a, b⟩
    refine Prod.ext ?_ ?_
    · funext j
      simp only [Pi.add_apply, baseGen]
      ring
    · simp

private noncomputable def omega37 : ℂ :=
  Complex.exp (((2 * Real.pi / 37 : ℝ) : ℂ) * Complex.I)

private lemma omega37_pow_37 : omega37 ^ 37 = 1 := by
  rw [omega37, ← Complex.exp_nat_mul]
  have h : ((37 : ℕ) : ℂ) * (((2 * Real.pi / 37 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega37_ne_one : omega37 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega37, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 37) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma omega37_mul_star : omega37 * star omega37 = 1 := by
  rw [omega37, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  have h : ((2 * Real.pi / 37 : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi / 37 : ℝ) : ℂ) * (-Complex.I) = 0 := by
    ring
  rw [h, Complex.exp_zero]

private noncomputable def psi (t : ZMod 37) : ℂ :=
  omega37 ^ t.val

private lemma psi_zero : psi 0 = 1 := by
  simp [psi]

private lemma psi_one : psi 1 = omega37 := by
  have h1 : (1 : ZMod 37).val = 1 := rfl
  simp [psi, h1]

private lemma psi_add (t₁ t₂ : ZMod 37) : psi (t₁ + t₂) = psi t₁ * psi t₂ := by
  simp only [psi, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (t₁.val + t₂.val) 37]
  rw [pow_add, pow_mul, omega37_pow_37, one_pow, one_mul]

private lemma psi_mul_star (t : ZMod 37) : psi t * star (psi t) = 1 := by
  simp only [psi, star_pow, ← mul_pow, omega37_mul_star, one_pow]

private lemma star_psi (t : ZMod 37) : star (psi t) = psi (-t) := by
  have hne : psi t ≠ 0 := by
    intro h0
    have h := psi_mul_star t
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ hne
  rw [psi_mul_star, ← psi_add, add_neg_cancel, psi_zero]

private lemma psi_sum_mul (a : ZMod 37) :
    ∑ b : ZMod 37, psi (a * b) = if a = 0 then (37 : ℂ) else 0 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  by_cases ha : a = 0
  · subst ha
    simp [psi_zero]
  · simp only [ha, ↓reduceIte]
    set S : ℂ := ∑ b : ZMod 37, psi (a * b)
    have hshift : S = omega37 * S := by
      calc S = ∑ b : ZMod 37, psi (a * (b + a⁻¹)) :=
            (Equiv.sum_comp (Equiv.addRight a⁻¹) (fun b => psi (a * b))).symm
        _ = ∑ b : ZMod 37, omega37 * psi (a * b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_add, mul_inv_cancel₀ ha, psi_add, psi_one, mul_comm]
        _ = omega37 * S := by rw [← Finset.mul_sum]
    have hsub : (1 - omega37) * S = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hsub with h1 | hS
    · exfalso
      exact omega37_ne_one (sub_eq_zero.mp h1).symm
    · exact hS

private noncomputable def chi (c x : BaseV) : ℂ :=
  psi (∑ j : Fin 8, c j * x j)

private lemma chi_zero_left (x : BaseV) : chi 0 x = 1 := by
  simp [chi, psi_zero]

private lemma chi_comm (c x : BaseV) : chi c x = chi x c := by
  simp only [chi]
  congr 1
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma chi_add_right (c x y : BaseV) : chi c (x + y) = chi c x * chi c y := by
  simp only [chi, Pi.add_apply, mul_add, Finset.sum_add_distrib, psi_add]

private lemma chi_neg_right (c x : BaseV) : chi c (-x) = star (chi c x) := by
  simp only [chi, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, star_psi]

private lemma chi_sub_right (c x y : BaseV) : chi c (x - y) = chi c x * star (chi c y) := by
  rw [sub_eq_add_neg, chi_add_right, chi_neg_right]

private lemma sum_chi (c : BaseV) :
    ∑ x : BaseV, chi c x = if c = 0 then (37 ^ 8 : ℂ) else 0 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  by_cases hc : c = 0
  · subst hc
    simp [chi_zero_left, ZMod.card]
    norm_num
  · simp only [hc, ↓reduceIte]
    have hex : ∃ j : Fin 8, c j ≠ 0 := by
      by_contra hall
      apply hc
      funext j
      by_contra hj
      exact hall ⟨j, hj⟩
    obtain ⟨j₀, hj₀⟩ := hex
    let y₀ : BaseV := fun j => if j = j₀ then (c j₀)⁻¹ else 0
    have hy₀ : chi c y₀ = omega37 := by
      simp only [chi, y₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mul_inv_cancel₀ hj₀, psi_one]
    set S : ℂ := ∑ x : BaseV, chi c x
    have hshift : S = omega37 * S := by
      calc S = ∑ x : BaseV, chi c (x + y₀) :=
            (Equiv.sum_comp (Equiv.addRight y₀) (fun x => chi c x)).symm
        _ = ∑ x : BaseV, omega37 * chi c x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [chi_add_right, hy₀, mul_comm]
        _ = omega37 * S := by rw [← Finset.mul_sum]
    have hsub : (1 - omega37) * S = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hsub with h1 | hS
    · exfalso
      exact omega37_ne_one (sub_eq_zero.mp h1).symm
    · exact hS

private noncomputable def fourier (f : BaseV → ℝ) (c : BaseV) : ℂ :=
  ∑ x : BaseV, (f x : ℂ) * star (chi c x)

private lemma parseval (f : BaseV → ℝ) :
    ∑ c : BaseV, Complex.normSq (fourier f c) = (37 ^ 8 : ℝ) * (f ⬝ᵥ f) := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ c : BaseV,
      (Complex.normSq (fourier f c) : ℂ) = fourier f c * star (fourier f c) := fun c => by
    rw [Complex.star_def, Complex.mul_conj]
  have hstar : ∀ c : BaseV,
      star (fourier f c) = ∑ y : BaseV, (f y : ℂ) * chi c y := fun c => by
    simp only [fourier, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
  simp_rw [hnorm, hstar]
  calc ∑ c : BaseV, fourier f c * ∑ y : BaseV, (f y : ℂ) * chi c y
      = ∑ c : BaseV, ∑ x : BaseV, ∑ y : BaseV,
          ((f x : ℂ) * (f y : ℂ)) * chi (y - x) c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [fourier]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [chi_comm (y - x) c, chi_sub_right]
          ring
    _ = ∑ x : BaseV, ∑ y : BaseV, ((f x : ℂ) * (f y : ℂ)) * ∑ c : BaseV, chi (y - x) c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ x : BaseV, ((f x : ℂ) * (f x : ℂ)) * (37 ^ 8 : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [sum_chi, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
    _ = (37 ^ 8 : ℂ) * ((f ⬝ᵥ f : ℝ) : ℂ) := by
          simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring

private noncomputable def baseEig (c : BaseV) : ℂ :=
  ∑ p : BaseL, chi c (baseGen p)

private lemma fourier_adjMatrix_mulVec (f : BaseV → ℝ) (c : BaseV) :
    fourier (baseH.adjMatrix *ᵥ f) c = baseEig c * fourier f c := by
  simp only [fourier, RotationMap.adjMatrix_mulVec_apply, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [baseEig, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hshift :
      ∑ x : BaseV, (f (x + baseGen p) : ℂ) * star (chi c x) =
      ∑ x : BaseV, (f x : ℂ) * star (chi c (x - baseGen p)) := by
    calc ∑ x : BaseV, (f (x + baseGen p) : ℂ) * star (chi c x)
        = ∑ x : BaseV, (f (x + -baseGen p + baseGen p) : ℂ) * star (chi c (x + -baseGen p)) :=
            (Equiv.sum_comp (Equiv.addRight (-baseGen p))
              (fun x => (f (x + baseGen p) : ℂ) * star (chi c x))).symm
      _ = ∑ x : BaseV, (f x : ℂ) * star (chi c (x - baseGen p)) := by
            refine Finset.sum_congr rfl fun x _ => by simp [sub_eq_add_neg]
  change ∑ x : BaseV, (f (x + baseGen p) : ℂ) * star (chi c x) =
    chi c (baseGen p) * ∑ x : BaseV, (f x : ℂ) * star (chi c x)
  rw [hshift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chi_sub_right, star_mul', star_star]
  ring

private lemma baseEig_eq_card_roots (c : BaseV) :
    baseEig c =
      ((37 * (Finset.univ.filter fun a : ZMod 37 =>
        ∑ j : Fin 8, c j * a ^ (j : ℕ) = 0).card : ℕ) : ℂ) := by
  simp only [baseEig, Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod 37,
      ∑ b : ZMod 37, chi c (baseGen (a, b)) =
      if (∑ j : Fin 8, c j * a ^ (j : ℕ)) = 0 then (37 : ℂ) else 0 := fun a => by
    have hmul : ∀ b : ZMod 37,
        chi c (baseGen (a, b)) = psi ((∑ j : Fin 8, c j * a ^ (j : ℕ)) * b) := fun b => by
      simp only [chi, baseGen, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hmul]
    exact psi_sum_mul _
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

private lemma card_roots_le_seven {c : BaseV} (hc : c ≠ 0) :
    (Finset.univ.filter fun a : ZMod 37 => ∑ j : Fin 8, c j * a ^ (j : ℕ) = 0).card ≤ 7 := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  let P : Polynomial (ZMod 37) :=
    ∑ j : Fin 8, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hPeval : ∀ a : ZMod 37, P.eval a = ∑ j : Fin 8, c j * a ^ (j : ℕ) := fun a => by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.coe_evalRingHom]
  have hPcoeff : ∀ j : Fin 8, P.coeff (j : ℕ) = c j := fun j => by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hPne : P ≠ 0 := by
    intro h0
    apply hc
    funext j
    have := congrArg (fun q : Polynomial (ZMod 37) => q.coeff (j : ℕ)) h0
    simpa [hPcoeff j] using this
  have hPdeg : P.natDegree ≤ 7 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : n ≠ (i : ℕ) := by omega
    simp [hne]
  have hsub :
      (Finset.univ.filter fun a : ZMod 37 => ∑ j : Fin 8, c j * a ^ (j : ℕ) = 0) ⊆
      P.roots.toFinset := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, hPeval]
    exact ha
  calc _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 7 := hPdeg

private lemma baseH_isNDLambdaGraph : baseH.IsNDLambdaGraph (1 / 5) := by
  refine ⟨by norm_num, fun f hf => ?_⟩
  have hcardL : (Fintype.card BaseL : ℝ) = 1369 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [hcardL]
  have h0 : fourier f 0 = 0 := by
    simp [fourier, chi_zero_left, ← Complex.ofReal_sum, hf]
  have hpos : (0 : ℝ) < 37 ^ 8 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  have hmul :
      (37 ^ 8 : ℝ) * ((1369 * (1 / 5 : ℝ)) ^ 2 * (f ⬝ᵥ f)) =
      (1369 * (1 / 5 : ℝ)) ^ 2 * ((37 ^ 8 : ℝ) * (f ⬝ᵥ f)) := by
    ring
  rw [hmul, ← parseval (baseH.adjMatrix *ᵥ f), ← parseval f, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [fourier_adjMatrix_mulVec, map_mul]
  by_cases hc : c = 0
  · subst hc
    simp [h0]
  · rw [baseEig_eq_card_roots c]
    set k := (Finset.univ.filter fun a : ZMod 37 => ∑ j : Fin 8, c j * a ^ (j : ℕ) = 0).card
    have hk : k ≤ 7 := card_roots_le_seven hc
    have hnorm : Complex.normSq ((37 * k : ℕ) : ℂ) = ((37 * k : ℕ) : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
    rw [hnorm]
    have hle : ((37 * k : ℕ) : ℝ) ^ 2 ≤ (1369 * (1 / 5 : ℝ)) ^ 2 := by
      have hk' : ((37 * k : ℕ) : ℝ) ≤ 1369 * (1 / 5 : ℝ) := by
        have hkR : (k : ℝ) ≤ 7 := by exact_mod_cast hk
        push_cast
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (37 * k)]
    exact mul_le_mul_of_nonneg_right hle (Complex.normSq_nonneg _)

/-! ### Explicit base-37 / base-`37^8` bijections and conjugation with `zigzagFamily` -/

private def pairEquiv (m n : ℕ) (hn : 0 < n) : Fin (m * n) ≃ Fin m × Fin n where
  toFun x :=
    (⟨x.val / n, (Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩, ⟨x.val % n, Nat.mod_lt _ hn⟩)
  invFun p :=
    ⟨p.1.val * n + p.2.val, by
      have h1 : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n p.1.isLt
      linarith [p.2.isLt]⟩
  left_inv x := by
    ext
    exact Nat.div_add_mod' x.val n
  right_inv p := by
    ext
    · change (p.1.val * n + p.2.val) / n = p.1.val
      rw [mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · change (p.1.val * n + p.2.val) % n = p.2.val
      rw [mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private lemma add_mul37_div_mod (a b : ℕ) (ha : a < 37) :
    (a + 37 * b) / 37 = b ∧ (a + 37 * b) % 37 = a :=
  ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add],
   by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩

private lemma horner8_digits (d0 d1 d2 d3 d4 d5 d6 d7 : ℕ)
    (h0 : d0 < 37) (h1 : d1 < 37) (h2 : d2 < 37) (h3 : d3 < 37)
    (h4 : d4 < 37) (h5 : d5 < 37) (h6 : d6 < 37) (h7 : d7 < 37) :
    let s :=
      d0 + 37 * (d1 + 37 * (d2 + 37 * (d3 + 37 * (d4 + 37 * (d5 + 37 * (d6 + 37 * d7))))))
    s / 37 ^ 0 % 37 = d0 ∧ s / 37 ^ 1 % 37 = d1 ∧ s / 37 ^ 2 % 37 = d2 ∧
    s / 37 ^ 3 % 37 = d3 ∧ s / 37 ^ 4 % 37 = d4 ∧ s / 37 ^ 5 % 37 = d5 ∧
    s / 37 ^ 6 % 37 = d6 ∧ s / 37 ^ 7 % 37 = d7 := by
  intro s
  have s0 : s / 37 ^ 0 % 37 = d0 := by
    rw [pow_zero, Nat.div_one]
    exact (add_mul37_div_mod _ _ h0).2
  have q1 : s / 37 =
      d1 + 37 * (d2 + 37 * (d3 + 37 * (d4 + 37 * (d5 + 37 * (d6 + 37 * d7))))) :=
    (add_mul37_div_mod _ _ h0).1
  have s1 : s / 37 ^ 1 % 37 = d1 := by
    rw [pow_one, q1]
    exact (add_mul37_div_mod _ _ h1).2
  have q2 : s / 37 ^ 2 = d2 + 37 * (d3 + 37 * (d4 + 37 * (d5 + 37 * (d6 + 37 * d7)))) := by
    rw [show 37 ^ 2 = 37 * 37 by rfl, ← Nat.div_div_eq_div_mul, q1]
    exact (add_mul37_div_mod _ _ h1).1
  have s2 : s / 37 ^ 2 % 37 = d2 := by
    rw [q2]
    exact (add_mul37_div_mod _ _ h2).2
  have q3 : s / 37 ^ 3 = d3 + 37 * (d4 + 37 * (d5 + 37 * (d6 + 37 * d7))) := by
    rw [show 37 ^ 3 = 37 ^ 2 * 37 by rfl, ← Nat.div_div_eq_div_mul, q2]
    exact (add_mul37_div_mod _ _ h2).1
  have s3 : s / 37 ^ 3 % 37 = d3 := by
    rw [q3]
    exact (add_mul37_div_mod _ _ h3).2
  have q4 : s / 37 ^ 4 = d4 + 37 * (d5 + 37 * (d6 + 37 * d7)) := by
    rw [show 37 ^ 4 = 37 ^ 3 * 37 by rfl, ← Nat.div_div_eq_div_mul, q3]
    exact (add_mul37_div_mod _ _ h3).1
  have s4 : s / 37 ^ 4 % 37 = d4 := by
    rw [q4]
    exact (add_mul37_div_mod _ _ h4).2
  have q5 : s / 37 ^ 5 = d5 + 37 * (d6 + 37 * d7) := by
    rw [show 37 ^ 5 = 37 ^ 4 * 37 by rfl, ← Nat.div_div_eq_div_mul, q4]
    exact (add_mul37_div_mod _ _ h4).1
  have s5 : s / 37 ^ 5 % 37 = d5 := by
    rw [q5]
    exact (add_mul37_div_mod _ _ h5).2
  have q6 : s / 37 ^ 6 = d6 + 37 * d7 := by
    rw [show 37 ^ 6 = 37 ^ 5 * 37 by rfl, ← Nat.div_div_eq_div_mul, q5]
    exact (add_mul37_div_mod _ _ h5).1
  have s6 : s / 37 ^ 6 % 37 = d6 := by
    rw [q6]
    exact (add_mul37_div_mod _ _ h6).2
  have q7 : s / 37 ^ 7 = d7 := by
    rw [show 37 ^ 7 = 37 ^ 6 * 37 by rfl, ← Nat.div_div_eq_div_mul, q6]
    exact (add_mul37_div_mod _ _ h6).1
  have s7 : s / 37 ^ 7 % 37 = d7 := by
    rw [q7, Nat.mod_eq_of_lt h7]
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

private lemma horner8_reconstruct (v : ℕ) (hv : v < 37 ^ 8) :
    v % 37 + 37 * (v / 37 ^ 1 % 37 + 37 * (v / 37 ^ 2 % 37 + 37 * (v / 37 ^ 3 % 37 +
    37 * (v / 37 ^ 4 % 37 + 37 * (v / 37 ^ 5 % 37 + 37 * (v / 37 ^ 6 % 37 +
    37 * (v / 37 ^ 7 % 37))))))) = v := by
  have step : ∀ k : ℕ, v / 37 ^ k % 37 + 37 * (v / 37 ^ (k + 1)) = v / 37 ^ k := fun k => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, add_comm, Nat.div_add_mod]
  have h7 : v / 37 ^ 7 % 37 = v / 37 ^ 7 := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact hv
  rw [h7, step 6, step 5, step 4, step 3, step 2, step 1]
  have h0 := step 0
  rw [pow_zero, Nat.div_one] at h0
  exact h0

private def equivK : Fin (37 ^ 8) ≃ BaseV where
  toFun v := fun j => ((v.val / 37 ^ (j : ℕ) % 37 : ℕ) : ZMod 37)
  invFun x :=
    ⟨(x 0).val + 37 * ((x 1).val + 37 * ((x 2).val + 37 * ((x 3).val +
      37 * ((x 4).val + 37 * ((x 5).val + 37 * ((x 6).val + 37 * (x 7).val)))))), by
      have h0 := (x 0).val_lt
      have h1 := (x 1).val_lt
      have h2 := (x 2).val_lt
      have h3 := (x 3).val_lt
      have h4 := (x 4).val_lt
      have h5 := (x 5).val_lt
      have h6 := (x 6).val_lt
      have h7 := (x 7).val_lt
      omega⟩
  left_inv v := by
    ext
    dsimp only
    simp only [ZMod.val_natCast, Nat.mod_mod]
    change v.val / 37 ^ 0 % 37 + 37 * (v.val / 37 ^ 1 % 37 +
      37 * (v.val / 37 ^ 2 % 37 + 37 * (v.val / 37 ^ 3 % 37 +
      37 * (v.val / 37 ^ 4 % 37 + 37 * (v.val / 37 ^ 5 % 37 +
      37 * (v.val / 37 ^ 6 % 37 + 37 * (v.val / 37 ^ 7 % 37))))))) = v.val
    rw [pow_zero, Nat.div_one]
    exact horner8_reconstruct v.val v.isLt
  right_inv x := by
    funext j
    dsimp only
    obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := horner8_digits
      (x 0).val (x 1).val (x 2).val (x 3).val (x 4).val (x 5).val (x 6).val (x 7).val
      (x 0).val_lt (x 1).val_lt (x 2).val_lt (x 3).val_lt
      (x 4).val_lt (x 5).val_lt (x 6).val_lt (x 7).val_lt
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      rcases j with ⟨n, hn⟩
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Fin.ext_iff]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Fin.val_zero, hd0, ZMod.natCast_zmod_val]
    · rw [Fin.val_one, hd1, ZMod.natCast_zmod_val]
    · rw [Fin.val_two, hd2, ZMod.natCast_zmod_val]
    · change (_ / 37 ^ 3 % 37 : ℕ) = x 3; rw [hd3, ZMod.natCast_zmod_val]
    · change (_ / 37 ^ 4 % 37 : ℕ) = x 4; rw [hd4, ZMod.natCast_zmod_val]
    · change (_ / 37 ^ 5 % 37 : ℕ) = x 5; rw [hd5, ZMod.natCast_zmod_val]
    · change (_ / 37 ^ 6 % 37 : ℕ) = x 6; rw [hd6, ZMod.natCast_zmod_val]
    · change (_ / 37 ^ 7 % 37 : ℕ) = x 7; rw [hd7, ZMod.natCast_zmod_val]

private def equivL : Fin (37 ^ 2) ≃ BaseL where
  toFun p := (((p.val / 37 : ℕ) : ZMod 37), ((p.val % 37 : ℕ) : ZMod 37))
  invFun ab :=
    ⟨ab.1.val * 37 + ab.2.val, by
      have h1 := ab.1.val_lt
      have h2 := ab.2.val_lt
      omega⟩
  left_inv p := by
    ext
    dsimp only
    simp only [ZMod.val_natCast]
    have hp := p.isLt
    omega
  right_inv ab := by
    have h1 := ab.1.val_lt
    have h2 := ab.2.val_lt
    ext
    · dsimp only
      have hdiv : (ab.1.val * 37 + ab.2.val) / 37 = ab.1.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · dsimp only
      have hmod : (ab.1.val * 37 + ab.2.val) % 37 = ab.2.val := by omega
      rw [hmod, ZMod.natCast_zmod_val]

private def equivL2 : Fin (37 ^ 4) ≃ BaseL × BaseL :=
  (pairEquiv (37 ^ 2) (37 ^ 2) (by norm_num)).trans (Equiv.prodCongr equivL equivL)

private def equivL4 : Fin (37 ^ 8) ≃ (BaseL × BaseL) × (BaseL × BaseL) :=
  (pairEquiv (37 ^ 4) (37 ^ 4) (by norm_num)).trans (Equiv.prodCongr equivL2 equivL2)

private def eRelabel : (BaseL × BaseL) × (BaseL × BaseL) ≃ BaseV :=
  equivL4.symm.trans equivK

private def equivV :
    (level : ℕ) → Fin ((37 ^ 8) ^ (level + 1)) ≃ RotationMap.ZigZagFamilyVertex BaseV level
  | 0 => (finCongr (pow_one (37 ^ 8))).trans equivK
  | level + 1 =>
      (finCongr (pow_succ (37 ^ 8) (level + 1))).trans
        ((pairEquiv ((37 ^ 8) ^ (level + 1)) (37 ^ 8) (by positivity)).trans
          (Equiv.prodCongr (equivV level) equivK))

private lemma equivL2_apply (p : Fin (37 ^ 4)) :
    equivL2 p = (equivL ⟨p.val / 37 ^ 2, by omega⟩, equivL ⟨p.val % 37 ^ 2, by omega⟩) :=
  rfl

private lemma equivL2_pack (q₁ q₂ : Fin (37 ^ 2)) :
    equivL2 ⟨q₁.val * 37 ^ 2 + q₂.val, by omega⟩ = (equivL q₁, equivL q₂) := by
  have h1 : (q₁.val * 37 ^ 2 + q₂.val) / 37 ^ 2 = q₁.val := by omega
  have h2 : (q₁.val * 37 ^ 2 + q₂.val) % 37 ^ 2 = q₂.val := by omega
  rw [equivL2_apply]
  exact Prod.ext (congrArg equivL (Fin.ext h1)) (congrArg equivL (Fin.ext h2))

private lemma eRelabel_symm_equivK (k : Fin (37 ^ 8)) :
    eRelabel.symm (equivK k) =
      (equivL2 ⟨k.val / 37 ^ 4, by omega⟩, equivL2 ⟨k.val % 37 ^ 4, by omega⟩) := by
  simp only [eRelabel, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

private lemma eRelabel_pack (q₁ q₂ : Fin (37 ^ 4)) :
    eRelabel (equivL2 q₁, equivL2 q₂) = equivK ⟨q₁.val * 37 ^ 4 + q₂.val, by omega⟩ := by
  have h1 : (q₁.val * 37 ^ 4 + q₂.val) / 37 ^ 4 = q₁.val := by omega
  have h2 : (q₁.val * 37 ^ 4 + q₂.val) % 37 ^ 4 = q₂.val := by omega
  have hL4 : equivL4 ⟨q₁.val * 37 ^ 4 + q₂.val, by omega⟩ = (equivL2 q₁, equivL2 q₂) := by
    change (equivL2 ⟨(q₁.val * 37 ^ 4 + q₂.val) / 37 ^ 4, _⟩,
      equivL2 ⟨(q₁.val * 37 ^ 4 + q₂.val) % 37 ^ 4, _⟩) = _
    exact Prod.ext (congrArg equivL2 (Fin.ext h1)) (congrArg equivL2 (Fin.ext h2))
  simp only [eRelabel, Equiv.trans_apply, ← hL4, Equiv.symm_apply_apply]

private lemma lt_of_pow_one {n m : ℕ} (h : n < m ^ 1) : n < m := by
  rwa [pow_one] at h

private lemma div_lt_pow_of_lt_pow_succ {v m k : ℕ} (hm : 0 < m) (h : v < m ^ (k + 1)) :
    v / m < m ^ k := by
  rw [Nat.div_lt_iff_lt_mul hm, ← pow_succ]
  exact h

private lemma mul_add_lt_pow_succ {u k m n : ℕ} (hu : u < m ^ n) (hk : k < m) :
    u * m + k < m ^ (n + 1) := by
  rw [pow_succ]
  have h1 : (u + 1) * m ≤ m ^ n * m := Nat.mul_le_mul_right m hu
  linarith

private lemma equivV_zero_apply (v : Fin ((37 ^ 8) ^ 1)) :
    equivV 0 v = equivK ⟨v.val, lt_of_pow_one v.isLt⟩ := by
  change equivK (Fin.cast (pow_one (37 ^ 8)) v) = _
  exact congrArg equivK (Fin.ext (Fin.val_cast (pow_one (37 ^ 8)) v))

private lemma equivV_succ_apply (level : ℕ) (v : Fin ((37 ^ 8) ^ (level + 2))) :
    equivV (level + 1) v =
      (equivV level ⟨v.val / 37 ^ 8, div_lt_pow_of_lt_pow_succ (by positivity) v.isLt⟩,
       equivK ⟨v.val % 37 ^ 8, Nat.mod_lt _ (by positivity)⟩) := by
  change (equivV level ⟨(Fin.cast (pow_succ (37 ^ 8) (level + 1)) v).val / 37 ^ 8, _⟩,
    equivK ⟨(Fin.cast (pow_succ (37 ^ 8) (level + 1)) v).val % 37 ^ 8, _⟩) = _
  refine Prod.ext (congrArg (equivV level) (Fin.ext ?_)) (congrArg equivK (Fin.ext ?_))
  · simp [Fin.val_cast]
  · simp [Fin.val_cast]

private lemma equivV_succ_pack (level : ℕ)
    (u : Fin ((37 ^ 8) ^ (level + 1))) (k : Fin (37 ^ 8)) :
    equivV (level + 1) ⟨u.val * 37 ^ 8 + k.val, mul_add_lt_pow_succ u.isLt k.isLt⟩ =
      (equivV level u, equivK k) := by
  rw [equivV_succ_apply]
  have h1 : (u.val * 37 ^ 8 + k.val) / 37 ^ 8 = u.val := by
    rw [mul_comm u.val (37 ^ 8), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt k.isLt,
      add_zero]
  have h2 : (u.val * 37 ^ 8 + k.val) % 37 ^ 8 = k.val := by
    rw [mul_comm u.val (37 ^ 8), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  exact Prod.ext (congrArg (equivV level) (Fin.ext h1)) (congrArg equivK (Fin.ext h2))

private lemma zmod37_neg_natCast (b : ℕ) (hb : b < 37) :
    (((37 - b) % 37 : ℕ) : ZMod 37) = -((b : ℕ) : ZMod 37) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega : b ≤ 37), ZMod.natCast_self, zero_sub]

private lemma baseExpanderRot_fst_eq (v p : ℕ) :
    let a := p / 37
    let b := p % 37
    let a2 := a * a % 37
    let a3 := a2 * a % 37
    let a4 := a3 * a % 37
    let a5 := a4 * a % 37
    let a6 := a5 * a % 37
    let a7 := a6 * a % 37
    (baseExpanderRot v p).1 =
      ((v % 37 + b) % 37) + 37 * (((v / 37 ^ 1 % 37 + b * a) % 37) +
      37 * (((v / 37 ^ 2 % 37 + b * a2) % 37) + 37 * (((v / 37 ^ 3 % 37 + b * a3) % 37) +
      37 * (((v / 37 ^ 4 % 37 + b * a4) % 37) + 37 * (((v / 37 ^ 5 % 37 + b * a5) % 37) +
      37 * (((v / 37 ^ 6 % 37 + b * a6) % 37) + 37 * ((v / 37 ^ 7 % 37 + b * a7) % 37))))))) := by
  intro a b a2 a3 a4 a5 a6 a7
  have hv1 : v / 37 = v / 37 ^ 1 := by rw [pow_one]
  have hv2 : v / 37 / 37 = v / 37 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hv3 : v / 37 / 37 / 37 = v / 37 ^ 3 := by rw [hv2, Nat.div_div_eq_div_mul]; rfl
  have hv4 : v / 37 / 37 / 37 / 37 = v / 37 ^ 4 := by rw [hv3, Nat.div_div_eq_div_mul]; rfl
  have hv5 : v / 37 / 37 / 37 / 37 / 37 = v / 37 ^ 5 := by rw [hv4, Nat.div_div_eq_div_mul]; rfl
  have hv6 : v / 37 / 37 / 37 / 37 / 37 / 37 = v / 37 ^ 6 := by
    rw [hv5, Nat.div_div_eq_div_mul]; rfl
  have hv7 : v / 37 / 37 / 37 / 37 / 37 / 37 / 37 = v / 37 ^ 7 := by
    rw [hv6, Nat.div_div_eq_div_mul]; rfl
  rw [← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7]
  rfl

private lemma baseExpanderRot_digits (v p : ℕ) :
    let a := p / 37
    let b := p % 37
    let a2 := a * a % 37
    let a3 := a2 * a % 37
    let a4 := a3 * a % 37
    let a5 := a4 * a % 37
    let a6 := a5 * a % 37
    let a7 := a6 * a % 37
    (baseExpanderRot v p).1 / 37 ^ 0 % 37 = (v % 37 + b) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 1 % 37 = (v / 37 ^ 1 % 37 + b * a) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 2 % 37 = (v / 37 ^ 2 % 37 + b * a2) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 3 % 37 = (v / 37 ^ 3 % 37 + b * a3) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 4 % 37 = (v / 37 ^ 4 % 37 + b * a4) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 5 % 37 = (v / 37 ^ 5 % 37 + b * a5) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 6 % 37 = (v / 37 ^ 6 % 37 + b * a6) % 37 ∧
    (baseExpanderRot v p).1 / 37 ^ 7 % 37 = (v / 37 ^ 7 % 37 + b * a7) % 37 := by
  intro a b a2 a3 a4 a5 a6 a7
  rw [baseExpanderRot_fst_eq v p]
  exact horner8_digits
    ((v % 37 + b) % 37) ((v / 37 ^ 1 % 37 + b * a) % 37)
    ((v / 37 ^ 2 % 37 + b * a2) % 37) ((v / 37 ^ 3 % 37 + b * a3) % 37)
    ((v / 37 ^ 4 % 37 + b * a4) % 37) ((v / 37 ^ 5 % 37 + b * a5) % 37)
    ((v / 37 ^ 6 % 37 + b * a6) % 37) ((v / 37 ^ 7 % 37 + b * a7) % 37)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

private lemma baseExpanderRot_snd (v p : ℕ) :
    (baseExpanderRot v p).2 = p / 37 * 37 + (37 - p % 37) % 37 :=
  rfl

private lemma baseExpanderRot_digits_zmod (v p : ℕ) :
    (((baseExpanderRot v p).1 / 37 ^ 0 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 0 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 0 ∧
    (((baseExpanderRot v p).1 / 37 ^ 1 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 1 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 1 ∧
    (((baseExpanderRot v p).1 / 37 ^ 2 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 2 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 2 ∧
    (((baseExpanderRot v p).1 / 37 ^ 3 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 3 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 3 ∧
    (((baseExpanderRot v p).1 / 37 ^ 4 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 4 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 4 ∧
    (((baseExpanderRot v p).1 / 37 ^ 5 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 5 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 5 ∧
    (((baseExpanderRot v p).1 / 37 ^ 6 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 6 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 6 ∧
    (((baseExpanderRot v p).1 / 37 ^ 7 % 37 : ℕ) : ZMod 37) =
      ((v / 37 ^ 7 % 37 : ℕ) : ZMod 37) +
      ((p % 37 : ℕ) : ZMod 37) * ((p / 37 : ℕ) : ZMod 37) ^ 7 := by
  let a := p / 37
  let b := p % 37
  let a2 := a * a % 37
  let a3 := a2 * a % 37
  let a4 := a3 * a % 37
  let a5 := a4 * a % 37
  let a6 := a5 * a % 37
  let a7 := a6 * a % 37
  have ha2 : (a2 : ZMod 37) = (a : ZMod 37) ^ 2 := by
    simp [a2, ZMod.natCast_mod, sq]
  have ha3 : (a3 : ZMod 37) = (a : ZMod 37) ^ 3 := by
    simp [a3, ZMod.natCast_mod, ha2, pow_succ]
  have ha4 : (a4 : ZMod 37) = (a : ZMod 37) ^ 4 := by
    simp [a4, ZMod.natCast_mod, ha3, pow_succ]
  have ha5 : (a5 : ZMod 37) = (a : ZMod 37) ^ 5 := by
    simp [a5, ZMod.natCast_mod, ha4, pow_succ]
  have ha6 : (a6 : ZMod 37) = (a : ZMod 37) ^ 6 := by
    simp [a6, ZMod.natCast_mod, ha5, pow_succ]
  have ha7 : (a7 : ZMod 37) = (a : ZMod 37) ^ 7 := by
    simp [a7, ZMod.natCast_mod, ha6, pow_succ]
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := baseExpanderRot_digits v p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd0, ZMod.natCast_mod, Nat.cast_add, pow_zero, Nat.div_one, pow_zero, mul_one]
  · rw [hd1, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, pow_one, pow_one]
  · rw [hd2, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 2 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha2
  · rw [hd3, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 3 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha3
  · rw [hd4, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 4 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha4
  · rw [hd5, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 5 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha5
  · rw [hd6, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 6 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha6
  · rw [hd7, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    exact congrArg (((v / 37 ^ 7 % 37 : ℕ) : ZMod 37) + (b : ZMod 37) * ·) ha7

private lemma baseExpanderRot_conj (v : Fin (37 ^ 8)) (p : Fin (37 ^ 2)) :
    baseH.rot (equivK v, equivL p) =
      (equivK ⟨(baseExpanderRot v.val p.val).1, (baseExpanderRot_lt v.val p.val p.isLt).1⟩,
       equivL ⟨(baseExpanderRot v.val p.val).2, (baseExpanderRot_lt v.val p.val p.isLt).2⟩) := by
  refine Prod.ext ?_ ?_
  · funext j
    simp only [baseH, baseGen, equivK, equivL, Equiv.coe_fn_mk, Pi.add_apply]
    obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := baseExpanderRot_digits_zmod v.val p.val
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
        j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by
      omega
    rcases hj with hj | hj | hj | hj | hj | hj | hj | hj <;> rw [hj]
    · exact hd0.symm
    · exact hd1.symm
    · exact hd2.symm
    · exact hd3.symm
    · exact hd4.symm
    · exact hd5.symm
    · exact hd6.symm
    · exact hd7.symm
  · refine Prod.ext ?_ ?_
    · simp only [baseH, equivL, Equiv.coe_fn_mk]
      rw [baseExpanderRot_snd]
      have hd : (p.val / 37 * 37 + (37 - p.val % 37) % 37) / 37 = p.val / 37 := by
        rw [mul_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), add_zero]
      rw [hd]
    · simp only [baseH, equivL, Equiv.coe_fn_mk]
      rw [baseExpanderRot_snd]
      have hm : (p.val / 37 * 37 + (37 - p.val % 37) % 37) % 37 = (37 - p.val % 37) % 37 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      rw [hm, zmod37_neg_natCast _ (Nat.mod_lt _ (by omega))]

private lemma square_rot_eq {V L : Type*} (G : RotationMap V L) {v w u : V} {i j i' j' : L}
    (h1 : G.rot (v, i) = (w, i')) (h2 : G.rot (w, j) = (u, j')) :
    G.square.rot (v, (i, j)) = (u, (j', i')) := by
  simp [RotationMap.square, h1, h2]

private lemma relabel_rot_eq {V L L' : Type*} (G : RotationMap V L) (e : L ≃ L')
    {v w : V} {i' : L'} {i j : L} (h1 : e.symm i' = i) (h2 : G.rot (v, i) = (w, j)) :
    (G.relabel e).rot (v, i') = (w, e j) := by
  simp [RotationMap.relabel, h1, h2]

private lemma zigzag_rot_eq {V K L : Type*} (G : RotationMap V K) (H : RotationMap K L)
    {u u' : V} {k k' l' l : K} {i j i' j' : L}
    (ha : H.rot (k, i) = (k', i')) (hb : G.rot (u, k') = (u', l'))
    (hc : H.rot (l', j) = (l, j')) :
    (G.zigzag H).rot ((u, k), (i, j)) = ((u', l), (j', i')) := by
  simp [RotationMap.zigzag, ha, hb, hc]

private lemma zigzagNatRot_conj (level : ℕ)
    (v : Fin ((37 ^ 8) ^ (level + 1))) (p : Fin (37 ^ 4)) :
    (RotationMap.zigzagFamily baseH eRelabel level).rot (equivV level v, equivL2 p) =
      (equivV level ⟨(zigzagNatRot level v.val p.val).1,
          (zigzagNatRot_lt level v.val p.val v.isLt p.isLt).1⟩,
       equivL2 ⟨(zigzagNatRot level v.val p.val).2,
          (zigzagNatRot_lt level v.val p.val v.isLt p.isLt).2⟩) := by
  induction level generalizing p with
  | zero =>
    let v0 : Fin (37 ^ 8) := ⟨v.val, lt_of_pow_one v.isLt⟩
    let i : Fin (37 ^ 2) := ⟨p.val / 37 ^ 2, by omega⟩
    let j : Fin (37 ^ 2) := ⟨p.val % 37 ^ 2, by omega⟩
    let qv : Fin (37 ^ 8) := ⟨(baseExpanderRot v.val i.val).1,
      (baseExpanderRot_lt v.val i.val i.isLt).1⟩
    let qp : Fin (37 ^ 2) := ⟨(baseExpanderRot v.val i.val).2,
      (baseExpanderRot_lt v.val i.val i.isLt).2⟩
    let rv : Fin (37 ^ 8) := ⟨(baseExpanderRot qv.val j.val).1,
      (baseExpanderRot_lt qv.val j.val j.isLt).1⟩
    let rp : Fin (37 ^ 2) := ⟨(baseExpanderRot qv.val j.val).2,
      (baseExpanderRot_lt qv.val j.val j.isLt).2⟩
    have hsq := square_rot_eq baseH (baseExpanderRot_conj v0 i) (baseExpanderRot_conj qv j)
    rw [equivV_zero_apply, equivL2_apply]
    change baseH.square.rot (equivK v0, (equivL i, equivL j)) = _
    rw [hsq]
    refine Prod.ext ?_ ?_
    · rw [equivV_zero_apply]
      exact congrArg equivK (Fin.ext rfl)
    · rw [← equivL2_pack rp qp]
      exact congrArg equivL2 (Fin.ext rfl)
  | succ level ih =>
    let u : Fin ((37 ^ 8) ^ (level + 1)) :=
      ⟨v.val / 37 ^ 8, div_lt_pow_of_lt_pow_succ (by positivity) v.isLt⟩
    let k : Fin (37 ^ 8) := ⟨v.val % 37 ^ 8, Nat.mod_lt _ (by positivity)⟩
    let i : Fin (37 ^ 2) := ⟨p.val / 37 ^ 2, by omega⟩
    let j : Fin (37 ^ 2) := ⟨p.val % 37 ^ 2, by omega⟩
    let k' : Fin (37 ^ 8) := ⟨(baseExpanderRot k.val i.val).1,
      (baseExpanderRot_lt k.val i.val i.isLt).1⟩
    let i' : Fin (37 ^ 2) := ⟨(baseExpanderRot k.val i.val).2,
      (baseExpanderRot_lt k.val i.val i.isLt).2⟩
    let q1 : Fin (37 ^ 4) := ⟨k'.val / 37 ^ 4, by omega⟩
    let q2 : Fin (37 ^ 4) := ⟨k'.val % 37 ^ 4, by omega⟩
    let w : Fin ((37 ^ 8) ^ (level + 1)) :=
      ⟨(zigzagNatRot level u.val q1.val).1, (zigzagNatRot_lt level u.val q1.val u.isLt q1.isLt).1⟩
    let q1' : Fin (37 ^ 4) :=
      ⟨(zigzagNatRot level u.val q1.val).2, (zigzagNatRot_lt level u.val q1.val u.isLt q1.isLt).2⟩
    let u' : Fin ((37 ^ 8) ^ (level + 1)) :=
      ⟨(zigzagNatRot level w.val q2.val).1, (zigzagNatRot_lt level w.val q2.val w.isLt q2.isLt).1⟩
    let q2' : Fin (37 ^ 4) :=
      ⟨(zigzagNatRot level w.val q2.val).2, (zigzagNatRot_lt level w.val q2.val w.isLt q2.isLt).2⟩
    let l' : Fin (37 ^ 8) := ⟨q2'.val * 37 ^ 4 + q1'.val, by omega⟩
    let l : Fin (37 ^ 8) := ⟨(baseExpanderRot l'.val j.val).1,
      (baseExpanderRot_lt l'.val j.val j.isLt).1⟩
    let j' : Fin (37 ^ 2) := ⟨(baseExpanderRot l'.val j.val).2,
      (baseExpanderRot_lt l'.val j.val j.isLt).2⟩
    have ha := baseExpanderRot_conj k i
    have hsq := square_rot_eq (RotationMap.zigzagFamily baseH eRelabel level) (ih u q1) (ih w q2)
    have hrel := relabel_rot_eq (RotationMap.zigzagFamily baseH eRelabel level).square eRelabel
      (eRelabel_symm_equivK k') hsq
    rw [eRelabel_pack q2' q1'] at hrel
    have hc := baseExpanderRot_conj l' j
    have hzz := zigzag_rot_eq
      ((RotationMap.zigzagFamily baseH eRelabel level).square.relabel eRelabel) baseH ha hrel hc
    rw [equivV_succ_apply, equivL2_apply]
    change (((RotationMap.zigzagFamily baseH eRelabel level).square.relabel eRelabel).zigzag
      baseH).rot ((equivV level u, equivK k), (equivL i, equivL j)) = _
    rw [hzz]
    refine Prod.ext ?_ ?_
    · rw [← equivV_succ_pack level u' l]
      exact congrArg (equivV (level + 1)) (Fin.ext rfl)
    · rw [← equivL2_pack j' i']
      exact congrArg equivL2 (Fin.ext rfl)

/-- **Involution property of `baseExpanderRot`.** -/
theorem baseExpanderRot_inv (v p : ℕ) (hv : v < 37 ^ 8) (hp : p < 37 ^ 2) :
    baseExpanderRot (baseExpanderRot v p).1 (baseExpanderRot v p).2 = (v, p) := by
  let vf : Fin (37 ^ 8) := ⟨v, hv⟩
  let pf : Fin (37 ^ 2) := ⟨p, hp⟩
  have hr := baseExpanderRot_lt v p hp
  let vf' : Fin (37 ^ 8) := ⟨(baseExpanderRot v p).1, hr.1⟩
  let pf' : Fin (37 ^ 2) := ⟨(baseExpanderRot v p).2, hr.2⟩
  have hrot := baseH.rot_rot (equivK vf, equivL pf)
  rw [baseExpanderRot_conj vf pf, baseExpanderRot_conj vf' pf'] at hrot
  have h1 := equivK.injective (Prod.ext_iff.mp hrot).1
  have h2 := equivL.injective (Prod.ext_iff.mp hrot).2
  exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)

/-- **Involution property of `zigzagNatRot`.** -/
theorem zigzagNatRot_inv (level v p : ℕ) (hv : v < (37 ^ 8) ^ (level + 1)) (hp : p < 37 ^ 4) :
    zigzagNatRot level (zigzagNatRot level v p).1 (zigzagNatRot level v p).2 = (v, p) := by
  let vf : Fin ((37 ^ 8) ^ (level + 1)) := ⟨v, hv⟩
  let pf : Fin (37 ^ 4) := ⟨p, hp⟩
  have hr := zigzagNatRot_lt level v p hv hp
  let vf' : Fin ((37 ^ 8) ^ (level + 1)) := ⟨(zigzagNatRot level v p).1, hr.1⟩
  let pf' : Fin (37 ^ 4) := ⟨(zigzagNatRot level v p).2, hr.2⟩
  have hrot := (RotationMap.zigzagFamily baseH eRelabel level).rot_rot (equivV level vf, equivL2 pf)
  rw [zigzagNatRot_conj level vf pf, zigzagNatRot_conj level vf' pf'] at hrot
  have h1 := (equivV level).injective (Prod.ext_iff.mp hrot).1
  have h2 := equivL2.injective (Prod.ext_iff.mp hrot).2
  exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)

private lemma isNDLambdaGraph_of_equiv {V V' L L' : Type*}
    [Fintype V] [Fintype V'] [Fintype L] [Fintype L'] [DecidableEq V] [DecidableEq V']
    {G : RotationMap V L} {G' : RotationMap V' L'} {lam : ℝ}
    (hG : G.IsNDLambdaGraph lam) (eV : V' ≃ V) (eL : L' ≃ L)
    (hconj : ∀ v p, (G.rot (eV v, eL p)).1 = eV (G'.rot (v, p)).1) :
    G'.IsNDLambdaGraph lam := by
  refine ⟨hG.1, fun x' hx' => ?_⟩
  let x : V → ℝ := fun v => x' (eV.symm v)
  have hx : ∑ v : V, x v = 0 := by
    calc ∑ v : V, x v = ∑ v' : V', x (eV v') := (Equiv.sum_comp eV x).symm
      _ = ∑ v' : V', x' v' := by simp [x]
      _ = 0 := hx'
  have hxx : x ⬝ᵥ x = x' ⬝ᵥ x' := by
    simp only [dotProduct]
    calc ∑ v : V, x v * x v = ∑ v' : V', x (eV v') * x (eV v') :=
          (Equiv.sum_comp eV fun v => x v * x v).symm
      _ = ∑ v' : V', x' v' * x' v' := by simp [x]
  have hAx : ∀ v' : V', (G'.adjMatrix *ᵥ x') v' = (G.adjMatrix *ᵥ x) (eV v') := fun v' => by
    simp only [RotationMap.adjMatrix_mulVec_apply]
    calc ∑ p' : L', x' (G'.rot (v', p')).1
        = ∑ p' : L', x (eV (G'.rot (v', p')).1) := by simp [x]
      _ = ∑ p' : L', x (G.rot (eV v', eL p')).1 := by
          refine Finset.sum_congr rfl fun p' _ => by rw [hconj v' p']
      _ = ∑ p : L, x (G.rot (eV v', p)).1 :=
          Equiv.sum_comp eL (fun p => x (G.rot (eV v', p)).1)
  have hAA : (G'.adjMatrix *ᵥ x') ⬝ᵥ (G'.adjMatrix *ᵥ x') =
      (G.adjMatrix *ᵥ x) ⬝ᵥ (G.adjMatrix *ᵥ x) := by
    simp only [dotProduct, hAx]
    exact Equiv.sum_comp eV (fun v => (G.adjMatrix *ᵥ x) v * (G.adjMatrix *ᵥ x) v)
  rw [hAA, ← hxx, Fintype.card_congr eL]
  exact hG.2 x hx

/-- **Typed rotation map at level `level` of the explicit expander family.** -/
def explicitGraph (level : ℕ) : RotationMap (Fin ((37 ^ 8) ^ (level + 1))) (Fin (37 ^ 4)) where
  rot vp :=
    let r := zigzagNatRot level vp.1.val vp.2.val
    (⟨r.1, (zigzagNatRot_lt level vp.1.val vp.2.val vp.1.isLt vp.2.isLt).1⟩,
     ⟨r.2, (zigzagNatRot_lt level vp.1.val vp.2.val vp.1.isLt vp.2.isLt).2⟩)
  rot_rot vp := by
    rcases vp with ⟨v, p⟩
    have hinv := zigzagNatRot_inv level v.val p.val v.isLt p.isLt
    exact Prod.ext (Fin.ext (Prod.ext_iff.mp hinv).1) (Fin.ext (Prod.ext_iff.mp hinv).2)

/-- **Spectral expansion of `explicitGraph level`.** Every graph in the explicit family is a
`((37^8)^(level+1), 37^4, 2/5)`-graph. -/
theorem explicitGraph_isExpander (level : ℕ) : (explicitGraph level).IsNDLambdaGraph (2 / 5) :=
  isNDLambdaGraph_of_equiv
    (RotationMap.isNDLambdaGraph_zigzagFamily baseH_isNDLambdaGraph eRelabel level)
    (equivV level) equivL2
    (fun v p => congrArg Prod.fst (zigzagNatRot_conj level v p))

/-- **Explicit computable constant-degree expander family.**
Level `level` has `(37^8)^(level + 1)` vertices, regular degree `37^4`, concrete elementary-`ℕ`
rotation map `zigzagNatRot`, and spectral expansion parameter at most `2 / 5`. -/
def explicitExpanderFamily : ExpanderFamily where
  base := 37 ^ 8
  base_ge_two := by omega
  deg := 37 ^ 4
  deg_pos := by omega
  rot := zigzagNatRot
  rot_lt := zigzagNatRot_lt
  rot_inv := zigzagNatRot_inv
  graph := explicitGraph
  graph_rot_eq _ _ _ := ⟨rfl, rfl⟩
  isExpander := explicitGraph_isExpander

/-- **Base size factor of `explicitExpanderFamily`.** -/
theorem explicitExpanderFamily_base : explicitExpanderFamily.base = 37 ^ 8 :=
  rfl

/-- **Regular degree of `explicitExpanderFamily`.** -/
theorem explicitExpanderFamily_deg : explicitExpanderFamily.deg = 37 ^ 4 :=
  rfl

/-- **Rotation map of `explicitExpanderFamily`.** -/
theorem explicitExpanderFamily_rot : explicitExpanderFamily.rot = zigzagNatRot :=
  rfl

end Cslib.Complexity.PCPTheorem
