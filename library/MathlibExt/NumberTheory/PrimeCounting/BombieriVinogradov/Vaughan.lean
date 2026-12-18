/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Vaughan's identity

Vaughan's identity for the von Mangoldt function twisted by a completely multiplicative
function, and the elementary bounds on its coefficients.

The pointwise identity `MetaMathlibExt.vaughan_identity_general` in
`MathlibExt.NumberTheory.VaughanIdentity` is stated for $n > V$ over divisor-filtered ranges in an
abstract ring. The summed, twisted form needed here is instead derived from the Dirichlet
convolution identity
$\Lambda = \Lambda_{\le W} + \mu_{\le W} * \log - \mu_{\le W} * \Lambda_{\le W} * 1
+ (\mu_{> W} * 1) * \Lambda_{> W}$, which holds for every $n \ge 1$ and takes a few lines in the
ring of arithmetic functions.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 24)][davenport1980multiplicative]
* [R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][vaughan1977sommes]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- **Type I coefficient of Vaughan's identity.** For natural numbers $W$ and $t$,
$a_W(t) = \sum_{bc = t,\ b \le W,\ c \le W} \mu(b) \Lambda(c)$, the sum running over the
divisors $b$ of $t$. Mathlib's divisor set of $0$ is empty, so $a_W(0) = 0$.

Sources: [H. Davenport, *Multiplicative Number Theory*
(Chapter 24)][davenport1980multiplicative];
[R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][vaughan1977sommes]. This is the
coefficient of Vaughan's identity with both cut-offs equal to $W$. -/
noncomputable def vaughanTypeICoeff (W t : ℕ) : ℝ :=
  ∑ b ∈ t.divisors, if b ≤ W ∧ t / b ≤ W then (μ b : ℝ) * Λ (t / b) else 0

/-- **Type II coefficient of Vaughan's identity.** For natural numbers $W$ and $m$,
$c_W(m) = \sum_{b \mid m,\ b > W} \mu(b)$, the sum running over the divisors $b$ of $m$.
Mathlib's divisor set of $0$ is empty, so $c_W(0) = 0$ (rather than a sum over all $b > W$).

Sources: [H. Davenport, *Multiplicative Number Theory*
(Chapter 24)][davenport1980multiplicative];
[R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][vaughan1977sommes]. This is the
coefficient of Vaughan's identity with both cut-offs equal to $W$. -/
noncomputable def vaughanTypeIICoeff (W m : ℕ) : ℝ :=
  ∑ b ∈ m.divisors, if W < b then (μ b : ℝ) else 0

/-! ### Auxiliary lemmas for Vaughan's identity -/

/-- Two sums agree when each summand off the common part vanishes. -/
private lemma sum_eq_of_vanish {ι M : Type*} [AddCommMonoid M] {s t : Finset ι}
    {F : ι → M} (hs : ∀ x ∈ s, x ∉ t → F x = 0) (ht : ∀ x ∈ t, x ∉ s → F x = 0) :
    ∑ x ∈ s, F x = ∑ x ∈ t, F x := by
  classical
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := t))
      (fun x hx hn => hs x hx fun h => hn (Finset.mem_inter.2 ⟨hx, h⟩)),
    ← Finset.sum_subset (Finset.inter_subset_right (s₁ := s))
      (fun x hx hn => ht x hx fun h => hn (Finset.mem_inter.2 ⟨h, hx⟩))]

/-- Summing a Dirichlet convolution against a completely multiplicative function. -/
private lemma sum_mul_sum_divisorsAntidiagonal (f g h : ℕ → ℂ) (hf : ∀ m n, f (m * n) = f m * f n)
    (y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 y, f n * ∑ x ∈ n.divisorsAntidiagonal, g x.1 * h x.2 =
      ∑ b ∈ Finset.Ioc 0 y, ∑ c ∈ Finset.Ioc 0 y,
        (if b * c ≤ y then g b * f b * (h c * f c) else 0) := by
  rw [← Finset.sum_product' (f := fun b c => if b * c ≤ y then g b * f b * (h c * f c) else 0),
    ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Ioc 0 y) (g := fun p : ℕ × ℕ => p.1 * p.2)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    have hn' := Finset.mem_Ioc.1 hn
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h => by simp [h] at h1; omega
        have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h => by simp [h] at h1; omega
        have l1 : p.1 ≤ n := Nat.le_of_dvd hn'.1 ⟨p.2, h1.symm⟩
        have l2 : p.2 ≤ n := Nat.le_of_dvd hn'.1 ⟨p.1, by rw [← h1, mul_comm]⟩
        exact ⟨⟨⟨⟨hp1, by omega⟩, hp2, by omega⟩, by omega⟩, h1⟩
      · rintro ⟨-, h2⟩; exact ⟨h2, by omega⟩
    · rw [Finset.mem_filter] at hp
      rw [← hp.2, hf]; ring
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
    exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩

/-- Re-indexing a double sum over `b * c ≤ y` to restricted ranges. -/
private lemma sum_sum_ite_eq {S T : Finset ℕ} {y : ℕ} (X Y : ℕ → ℕ → ℂ)
    (hS : ∀ b ∈ S, 0 < b) (hT : ∀ c ∈ T, 0 < c)
    (hXY : ∀ b c, 0 < b → 0 < c → b * c ≤ y → b ∈ S → c ∈ T → X b c = Y b c)
    (hY : ∀ b c, 0 < b → 0 < c → b * c ≤ y → ¬(b ∈ S ∧ c ∈ T) → Y b c = 0) :
    ∑ b ∈ S, ∑ c ∈ T, (if b * c ≤ y then X b c else 0) =
      ∑ b ∈ Finset.Ioc 0 y, ∑ c ∈ Finset.Ioc 0 y, (if b * c ≤ y then Y b c else 0) := by
  rw [← Finset.sum_product' (f := fun b c => if b * c ≤ y then X b c else 0),
    ← Finset.sum_product' (f := fun b c => if b * c ≤ y then Y b c else 0)]
  have hS' : ∀ p ∈ S ×ˢ T, (if p.1 * p.2 ≤ y then X p.1 p.2 else 0) =
      (if p.1 * p.2 ≤ y then Y p.1 p.2 else 0) := by
    intro p hp
    rw [Finset.mem_product] at hp
    split_ifs with h
    · exact hXY _ _ (hS _ hp.1) (hT _ hp.2) h hp.1 hp.2
    · rfl
  rw [Finset.sum_congr rfl hS']
  refine sum_eq_of_vanish (fun p hp hn => ?_) (fun p hp hn => ?_)
  · rw [Finset.mem_product] at hp
    have h1 := hS _ hp.1
    have h2 := hT _ hp.2
    simp only [Finset.mem_product, Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rw [ite_eq_right_iff]
    intro hle
    exfalso
    have l1 : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right _ h2
    have l2 : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left _ h1
    omega
  · simp only [Finset.mem_product, Finset.mem_Ioc] at hp
    split_ifs with h
    · exact hY _ _ hp.1.1 hp.2.1 h (by rwa [Finset.mem_product] at hn)
    · rfl

/-- `μ` restricted to `n ≤ W`. -/
private noncomputable def muLe (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ W then (μ n : ℝ) else 0, by simp⟩

/-- `μ` restricted to `n > W`. -/
private noncomputable def muGt (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if W < n then (μ n : ℝ) else 0, by simp⟩

/-- `Λ` restricted to `n ≤ W`. -/
private noncomputable def lamLe (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ W then Λ n else 0, by simp⟩

/-- `Λ` restricted to `n > W`. -/
private noncomputable def lamGt (W : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if W < n then Λ n else 0, by simp⟩

private lemma muLe_apply (W n : ℕ) : muLe W n = if n ≤ W then (μ n : ℝ) else 0 := rfl
private lemma muGt_apply (W n : ℕ) : muGt W n = if W < n then (μ n : ℝ) else 0 := rfl
private lemma lamLe_apply (W n : ℕ) : lamLe W n = if n ≤ W then Λ n else 0 := rfl
private lemma lamGt_apply (W n : ℕ) : lamGt W n = if W < n then Λ n else 0 := rfl

private lemma identity_af (W : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      lamLe W + muLe W * log - muLe W * lamLe W * (zeta : ArithmeticFunction ℝ) +
        muGt W * (zeta : ArithmeticFunction ℝ) * lamGt W := by
  have hΛ : (Λ : ArithmeticFunction ℝ) = lamLe W + lamGt W := by
    ext n; simp only [add_apply, lamLe_apply, lamGt_apply]; split_ifs <;> first | omega | simp
  have hμ : ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) = muLe W + muGt W := by
    ext n; simp only [add_apply, muLe_apply, muGt_apply, intCoe_apply]
    split_ifs <;> first | omega | simp
  have h1 : ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
      (zeta : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
  rw [← vonMangoldt_mul_zeta]
  linear_combination (1 - muLe W * (zeta : ArithmeticFunction ℝ)) * hΛ - lamGt W * h1 +
    lamGt W * (zeta : ArithmeticFunction ℝ) * hμ

private lemma muLe_mul_lamLe (W t : ℕ) : (muLe W * lamLe W) t = vaughanTypeICoeff W t := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => muLe W a * lamLe W b),
    vaughanTypeICoeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [muLe_apply, lamLe_apply]
  split_ifs <;> simp_all

private lemma muGt_mul_zeta (W m : ℕ) :
    (muGt W * (zeta : ArithmeticFunction ℝ)) m = vaughanTypeIICoeff W m := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => muGt W a * (zeta : ArithmeticFunction ℝ) b),
    vaughanTypeIICoeff]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hm := Nat.mem_divisors.1 hb
  have : m / b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.2) hm.1)
    (Nat.pos_of_mem_divisors hb)).ne'
  simp [muGt_apply, natCoe_apply, zeta_apply, this]

/-- **Vaughan's identity.** Let $f$ be a completely multiplicative arithmetic function and let
$W \ge 1$ and $y$ be natural numbers. Then
$$\sum_{n \le y} f(n) \Lambda(n) = \sum_{n \le \min(W, y)} f(n) \Lambda(n)
+ \sum_{\substack{b \le W,\ c \\ bc \le y}} \mu(b) f(b) f(c) \log c
- \sum_{\substack{t \le W^2,\ r \\ tr \le y}} a_W(t) f(t) f(r)
+ \sum_{\substack{m > W,\ n > W \\ mn \le y}} c_W(m) \Lambda(n) f(m) f(n),$$
with $a_W$ and $c_W$ the coefficients `vaughanTypeICoeff` and `vaughanTypeIICoeff`.

Sources: [H. Davenport, *Multiplicative Number Theory*
(Chapter 24)][davenport1980multiplicative];
[R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*][vaughan1977sommes]. Both
cut-offs equal $W$ here. -/
theorem sum_mul_vonMangoldt_eq_vaughan (f : ℕ → ℂ) (hf : ∀ m n, f (m * n) = f m * f n) {W : ℕ}
    (hW : 1 ≤ W)
    (y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 y, f n * (Λ n : ℂ) =
      ∑ n ∈ Finset.Ioc 0 (min W y), f n * (Λ n : ℂ) +
      ∑ b ∈ Finset.Ioc 0 W, ∑ c ∈ Finset.Ioc 0 y,
        (if b * c ≤ y then (μ b : ℂ) * f b * f c * (Real.log c : ℂ) else 0) -
      ∑ t ∈ Finset.Ioc 0 (W * W), ∑ r ∈ Finset.Ioc 0 y,
        (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * f t * f r else 0) +
      ∑ m ∈ Finset.Ioc W y, ∑ n ∈ Finset.Ioc W y,
        (if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * f m * f n else 0) := by
  have key : ∀ n, Λ n = lamLe W n + (muLe W * log) n -
      (muLe W * lamLe W * (zeta : ArithmeticFunction ℝ)) n +
      (muGt W * (zeta : ArithmeticFunction ℝ) * lamGt W) n := fun n => by
    conv_lhs => rw [identity_af W]
    simp only [add_apply, sub_apply]
  have T1 : ∑ n ∈ Finset.Ioc 0 y, f n * ((lamLe W n : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioc 0 (min W y), f n * (Λ n : ℂ) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Ioc_subset_Ioc_right (min_le_right _ _))
      (fun n hn => ?_) (fun n hn => ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_Ioc, le_min_iff] at hn
      simp [lamLe_apply, show ¬ n ≤ W by tauto]
    · simp only [Finset.mem_Ioc, le_min_iff] at hn
      simp [lamLe_apply, hn.2.1]
  have T2 : ∑ n ∈ Finset.Ioc 0 y, f n * (((muLe W * log) n : ℝ) : ℂ) =
      ∑ b ∈ Finset.Ioc 0 W, ∑ c ∈ Finset.Ioc 0 y,
        (if b * c ≤ y then (μ b : ℂ) * f b * f c * (Real.log c : ℂ) else 0) := by
    simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [sum_mul_sum_divisorsAntidiagonal f (fun b => ((muLe W b : ℝ) : ℂ))
      (fun c => ((log c : ℝ) : ℂ)) hf y]
    symm
    refine sum_sum_ite_eq (fun b c => (μ b : ℂ) * f b * f c * (Real.log c : ℂ)) _
      (fun b hb => (Finset.mem_Ioc.1 hb).1) (fun c hc => (Finset.mem_Ioc.1 hc).1) ?_ ?_
    · intro b c _ _ _ hb _
      simp only [muLe_apply, log_apply, (Finset.mem_Ioc.1 hb).2, ↓reduceIte]
      push_cast; ring
    · intro b c hb hc hbc hn
      have l1 : b ≤ b * c := Nat.le_mul_of_pos_right _ hc
      have l2 : c ≤ b * c := Nat.le_mul_of_pos_left _ hb
      have : ¬ b ≤ W := fun h => hn ⟨Finset.mem_Ioc.2 ⟨hb, h⟩, Finset.mem_Ioc.2 ⟨hc, by omega⟩⟩
      simp [muLe_apply, this]
  have T3 : ∑ n ∈ Finset.Ioc 0 y, f n *
        (((muLe W * lamLe W * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) =
      ∑ t ∈ Finset.Ioc 0 (W * W), ∑ r ∈ Finset.Ioc 0 y,
        (if t * r ≤ y then (vaughanTypeICoeff W t : ℂ) * f t * f r else 0) := by
    simp only [ArithmeticFunction.mul_apply (f := muLe W * lamLe W), Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [sum_mul_sum_divisorsAntidiagonal f (fun b => (((muLe W * lamLe W) b : ℝ) : ℂ))
      (fun c => (((zeta : ArithmeticFunction ℝ) c : ℝ) : ℂ)) hf y]
    symm
    refine sum_sum_ite_eq (fun t r => (vaughanTypeICoeff W t : ℂ) * f t * f r) _
      (fun b hb => (Finset.mem_Ioc.1 hb).1) (fun c hc => (Finset.mem_Ioc.1 hc).1) ?_ ?_
    · intro b c _ hc _ _ _
      simp only [muLe_mul_lamLe, natCoe_apply, zeta_apply, hc.ne', ↓reduceIte]
      push_cast; ring
    · intro b c hb hc hbc hn
      have l1 : b ≤ b * c := Nat.le_mul_of_pos_right _ hc
      have l2 : c ≤ b * c := Nat.le_mul_of_pos_left _ hb
      have hbW : ¬ b ≤ W * W := fun h =>
        hn ⟨Finset.mem_Ioc.2 ⟨hb, h⟩, Finset.mem_Ioc.2 ⟨hc, by omega⟩⟩
      have : vaughanTypeICoeff W b = 0 := by
        refine Finset.sum_eq_zero fun d hd => ite_eq_right_iff.2 fun h => absurd ?_ hbW
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
        exact Nat.mul_le_mul h.1 h.2
      simp only [muLe_mul_lamLe, this, Complex.ofReal_zero, zero_mul]
  have T4 : ∑ n ∈ Finset.Ioc 0 y, f n *
        (((muGt W * (zeta : ArithmeticFunction ℝ) * lamGt W) n : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc W y, ∑ n ∈ Finset.Ioc W y,
        (if m * n ≤ y then (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * f m * f n else 0) := by
    simp only [ArithmeticFunction.mul_apply (g := lamGt W), Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [sum_mul_sum_divisorsAntidiagonal f
      (fun b => (((muGt W * (zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ))
      (fun c => ((lamGt W c : ℝ) : ℂ)) hf y]
    symm
    refine sum_sum_ite_eq (fun m n => (vaughanTypeIICoeff W m : ℂ) * (Λ n : ℂ) * f m * f n) _
      (fun b hb => by have := (Finset.mem_Ioc.1 hb).1; omega)
      (fun c hc => by have := (Finset.mem_Ioc.1 hc).1; omega) ?_ ?_
    · intro b c _ _ _ _ hc
      simp only [muGt_mul_zeta, lamGt_apply, (Finset.mem_Ioc.1 hc).1, ↓reduceIte]
      ring
    · intro b c hb hc hbc hn
      have l1 : b ≤ b * c := Nat.le_mul_of_pos_right _ hc
      have l2 : c ≤ b * c := Nat.le_mul_of_pos_left _ hb
      by_cases hcW : W < c
      · have hbW : b ≤ W := by
          by_contra h
          exact hn ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, Finset.mem_Ioc.2 ⟨hcW, by omega⟩⟩
        have : vaughanTypeIICoeff W b = 0 :=
          Finset.sum_eq_zero fun d hd => ite_eq_right_iff.2 fun h =>
            absurd (Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)) (by omega)
        simp only [muGt_mul_zeta, this, Complex.ofReal_zero, zero_mul]
      · simp [lamGt_apply, hcW]
  calc ∑ n ∈ Finset.Ioc 0 y, f n * (Λ n : ℂ)
      = ∑ n ∈ Finset.Ioc 0 y, (f n * ((lamLe W n : ℝ) : ℂ) +
          f n * (((muLe W * log) n : ℝ) : ℂ) -
          f n * (((muLe W * lamLe W * (zeta : ArithmeticFunction ℝ)) n : ℝ) : ℂ) +
          f n * (((muGt W * (zeta : ArithmeticFunction ℝ) * lamGt W) n : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun n _ => by rw [key n]; push_cast; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, T1, T2, T3, T4]

/-- **Size of the Type I coefficient.** For natural numbers $W$ and $t$,
$|a_W(t)| \le \log t$.

Source: derived here, from $\sum_{c \mid t} \Lambda(c) = \log t$ and $|\mu| \le 1$. -/
theorem abs_vaughanTypeICoeff_le (W t : ℕ) : |vaughanTypeICoeff W t| ≤ Real.log t := by
  rw [← vonMangoldt_sum, ← Nat.sum_div_divisors]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  split_ifs
  · rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    have : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    nlinarith [vonMangoldt_nonneg (n := t / b), abs_nonneg (μ b : ℝ)]
  · simp

/-- **Size of the Type II coefficient.** For natural numbers $W$ and $m$,
$|c_W(m)| \le d(m)$, the number of divisors of $m$.

Source: derived here, from $|\mu| \le 1$. -/
theorem abs_vaughanTypeIICoeff_le (W m : ℕ) :
    |vaughanTypeIICoeff W m| ≤ (m.divisors.card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  split_ifs
  · push_cast; exact_mod_cast abs_moebius_le_one
  · simp

/-- The map `(m, a, b) ↦ (gcd a b, a / gcd a b, b / gcd a b, m / lcm a b)`. -/
private def dsqMap (p : Σ _ : ℕ, ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (Nat.gcd p.2.1 p.2.2, p.2.1 / Nat.gcd p.2.1 p.2.2, p.2.2 / Nat.gcd p.2.1 p.2.2,
    p.1 / Nat.lcm p.2.1 p.2.2)

private lemma dsqMap_spec {m a b : ℕ} (ha : a ∣ m) (hb : b ∣ m) :
    let x := dsqMap ⟨m, (a, b)⟩
    x.1 * x.2.1 = a ∧ x.1 * x.2.2.1 = b ∧ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 = m := by
  simp only [dsqMap]
  refine ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b), ?_⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have h1 : a * (b / Nat.gcd a b) = Nat.lcm a b := by
    rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  rw [h1, Nat.mul_div_cancel' (Nat.lcm_dvd ha hb)]

/-- **Second moment of the divisor function.** For every natural number $M$,
$\sum_{m \le M} d(m)^2 \le M (1 + \log M)^3$.

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit constant is derived here. -/
theorem sum_card_divisors_sq_le (M : ℕ) :
    ∑ m ∈ Finset.Ioc 0 M, ((m.divisors.card : ℝ)) ^ 2 ≤ M * (1 + Real.log M) ^ 3 := by
  set S := Finset.Icc 1 M
  set T := (S ×ˢ S ×ˢ S ×ˢ S).filter fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2 ≤ M
  have hcard : ∑ m ∈ Finset.Ioc 0 M, (m.divisors.card) ^ 2 ≤ T.card := by
    have : ∑ m ∈ Finset.Ioc 0 M, (m.divisors.card) ^ 2 =
        ((Finset.Ioc 0 M).sigma fun m => m.divisors ×ˢ m.divisors).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun m _ => by rw [Finset.card_product, sq]
    rw [this]
    refine Finset.card_le_card_of_injOn dsqMap ?_ ?_
    · rintro ⟨m, a, b⟩ hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ioc, Set.mem_Ioc,
        Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hp
      obtain ⟨⟨hm0, hmM⟩, ⟨ha, -⟩, ⟨hb, -⟩⟩ := hp
      obtain ⟨h1, h2, h3⟩ := dsqMap_spec ha hb
      set x := dsqMap ⟨m, (a, b)⟩
      have hpos : 0 < x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by omega
      have p1 : 0 < x.1 := by
        rcases Nat.eq_zero_or_pos x.1 with h | h <;> [simp [h] at hpos; exact h]
      have p2 : 0 < x.2.1 := by
        rcases Nat.eq_zero_or_pos x.2.1 with h | h <;> [simp [h] at hpos; exact h]
      have p3 : 0 < x.2.2.1 := by
        rcases Nat.eq_zero_or_pos x.2.2.1 with h | h <;> [simp [h] at hpos; exact h]
      have p4 : 0 < x.2.2.2 := by
        rcases Nat.eq_zero_or_pos x.2.2.2 with h | h <;> [simp [h] at hpos; exact h]
      have l1 : x.1 ≤ m := by
        calc x.1 ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by
              rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
          _ = m := h3
      have l2 : x.2.1 ≤ m := by
        calc x.2.1 ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by
              rw [mul_comm x.1, mul_assoc, mul_assoc]
              exact Nat.le_mul_of_pos_right _ (by positivity)
          _ = m := h3
      have l3 : x.2.2.1 ≤ m := by
        calc x.2.2.1 ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by
              rw [mul_comm (x.1 * x.2.1), mul_assoc]
              exact Nat.le_mul_of_pos_right _ (by positivity)
          _ = m := h3
      have l4 : x.2.2.2 ≤ m := by
        calc x.2.2.2 ≤ x.1 * x.2.1 * x.2.2.1 * x.2.2.2 :=
              Nat.le_mul_of_pos_left _ (by positivity)
          _ = m := h3
      simp only [T, S, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
      omega
    · rintro ⟨m, a, b⟩ hp ⟨m', a', b'⟩ hp' he
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ioc, Set.mem_Ioc,
        Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hp hp'
      obtain ⟨h1, h2, h3⟩ := dsqMap_spec hp.2.1.1 hp.2.2.1
      obtain ⟨h1', h2', h3'⟩ := dsqMap_spec hp'.2.1.1 hp'.2.2.1
      rw [he] at h1 h2 h3
      obtain rfl : m = m' := h3.symm.trans h3'
      obtain rfl : a = a' := h1.symm.trans h1'
      obtain rfl : b = b' := h2.symm.trans h2'
      rfl
  -- count `T`
  have hT : (T.card : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (M : ℝ) / (a * b * c) := by
    have : T.card = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        (S.filter fun d => a * b * c * d ≤ M).card := by
      simp only [T, Finset.card_filter, Finset.sum_product]
    rw [this]; push_cast
    gcongr with a ha b hb c hc
    simp only [S, Finset.mem_Icc] at ha hb hc
    have hpos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha.1 hb.1) hc.1
    have hsub : (S.filter fun d => a * b * c * d ≤ M) ⊆ Finset.Icc 1 (M / (a * b * c)) := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      refine ⟨hd.1.1, (Nat.le_div_iff_mul_le hpos).2 ?_⟩
      rw [mul_comm]; exact hd.2
    calc ((S.filter fun d => a * b * c * d ≤ M).card : ℝ) ≤ ((M / (a * b * c) : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ (M : ℝ) / ((a * b * c : ℕ) : ℝ) := Nat.cast_div_le
      _ = (M : ℝ) / (a * b * c) := by push_cast; ring
  have hH : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (M : ℝ) / (a * b * c) =
      M * (harmonic M : ℝ) ^ 3 := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, S]
    rw [pow_three]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  have hlog : (harmonic M : ℝ) ^ 3 ≤ (1 + Real.log M) ^ 3 :=
    pow_le_pow_left₀ (by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact Finset.sum_nonneg fun i _ => inv_nonneg.2 (Nat.cast_nonneg i))
      (harmonic_le_one_add_log M) 3
  calc ∑ m ∈ Finset.Ioc 0 M, ((m.divisors.card : ℝ)) ^ 2
      = ((∑ m ∈ Finset.Ioc 0 M, (m.divisors.card) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ T.card := by exact_mod_cast hcard
    _ ≤ M * (harmonic M : ℝ) ^ 3 := hT.trans hH.le
    _ ≤ M * (1 + Real.log M) ^ 3 := by gcongr

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
