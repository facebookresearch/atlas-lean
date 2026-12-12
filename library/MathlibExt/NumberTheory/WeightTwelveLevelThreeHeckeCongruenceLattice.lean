/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The integral Hecke congruence in weight twelve at level three
-/

namespace LevelThreeHecke
open Finset CongruenceSubgroup UpperHalfPlane Module
private def productCoeff (weight : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | d + 1, n =>
    ∑ j ∈ range (n / (d + 1) + 1),
      (-1 : ℤ) ^ j * ((weight (d + 1)).choose j : ℤ) *
        productCoeff weight d (n - (d + 1) * j)

private def forms (i : Fin 3) (n : ℕ) : ℤ :=
  if (i.val + 1) ≤ n then
    let k := n - (i.val + 1)
    productCoeff
      (fun d =>
        if i = 0 then 24
        else if i = 1 then (if 3 ∣ d then 24 else 12) else (if 3 ∣ d then 24 else 0))
      k k
  else 0

private def first (i : Fin 3) (n : Fin 6) : ℤ :=
  (![![1, -24, 252, -1472, 4830, -6048], ![0, 1, -12, 54, -100, 45],
        ![0, 0, 1, 0, 0, -24]] :
      Fin 3 → Fin 6 → ℤ)
    i n

private lemma six : ∀ i j, forms i (j.val + 1) = first i j := by decide +kernel

private lemma h1 (i : Fin 3) : forms i 1 = (![1, 0, 0] : Fin 3 → ℤ) i :=
  (six i 0).trans (by fin_cases i <;> rfl)

private lemma h2 (i : Fin 3) : forms i 2 = (![-24, 1, 0] : Fin 3 → ℤ) i :=
  (six i 1).trans (by fin_cases i <;> rfl)

private lemma h3 (i : Fin 3) : forms i 3 = (![252, -12, 1] : Fin 3 → ℤ) i :=
  (six i 2).trans (by fin_cases i <;> rfl)

private lemma h4 (i : Fin 3) : forms i 4 = (![-1472, 54, 0] : Fin 3 → ℤ) i :=
  (six i 3).trans (by fin_cases i <;> rfl)

private lemma h6 (i : Fin 3) : forms i 6 = (![-6048, 45, -24] : Fin 3 → ℤ) i :=
  (six i 5).trans (by fin_cases i <;> rfl)

private abbrev U :=
  Fin 3 → ℂ

private abbrev L :=
  Fin 3 → ℤ

private noncomputable def combine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Fin 3 → V) : U →ₗ[ℂ] V :=
  { toFun := fun c => ∑ i, c i • F i,
    map_add' := by intro c d; simp [add_smul, sum_add_distrib],
    map_smul' := by intro a c; simp [Finset.smul_sum, mul_smul] }

private def earth (a : L) : U := fun i => (a i : ℂ)

private def step (a : L) : L :=
  ![-24 * a 0 + a 1, 78 * a 1, 729 * a 1 - 24 * a 2]

private def residue : L →+ ZMod 102 :=
  { toFun := fun a => (a 1 : ZMod 102), map_zero' := by simp,
    map_add' := by intro a b; simp }

private lemma eigens (v : L) :
    (step v = (-24 : ℤ) • v ↔ v 1 = 0) ∧
      (step v = (78 : ℤ) • v ↔ ∃ z : ℤ, v = ![z, 102 * z, 729 * z]) := by
  constructor
  · constructor
    · intro e; have h := congrFun e 0; change -24 * v 0 + v 1 = -24 * v 0 at h; omega
    · intro h; funext i; fin_cases i <;> simp [step, h]
  · constructor
    · intro e; have h := congrFun e 0; have j := congrFun e 2
      change -24 * v 0 + v 1 = 78 * v 0 at h; change 729 * v 1 - 24 * v 2 = 78 * v 2 at j
      refine ⟨v 0, ?_⟩; funext i; fin_cases i <;> simp <;> omega
    · rintro ⟨z, rfl⟩; funext i; fin_cases i <;> simp [step] <;> ring

private lemma integralQuot :
    (∀ v : L,
        v ∈ residue.ker ↔
          ∃ x y : L, x + y = v ∧ step x = (-24 : ℤ) • x ∧ step y = (78 : ℤ) • y) ∧
      Nonempty ((L ⧸ residue.ker) ≃+ ZMod 102) := by
  have sur : Function.Surjective residue := fun x =>
    ⟨![0, (x.val : ℤ), 0], by change ((x.val : ℤ) : ZMod 102) = x; simp⟩
  constructor
  · intro v; change (v 1 : ZMod 102) = 0 ↔ _; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨z, eq⟩; let y : L := ![z, 102 * z, 729 * z]
      exact
        ⟨v - y, y, sub_add_cancel ..,
          (eigens _).1.mpr (by change v 1 - 102 * z = 0; omega),
          (eigens _).2.mpr ⟨_, rfl⟩⟩
    · rintro ⟨x, y, rfl, ex, ey⟩; obtain ⟨z, rfl⟩ := (eigens _).2.mp ey; refine ⟨z, ?_⟩
      change x 1 + 102 * z = 102 * z; rw [(eigens _).1.mp ex, zero_add]
  · exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective residue sur⟩

private lemma project (m : ℤ) :
    (∀ v : L, ∃ w : L, ∀ i : Fin 3, (102 : ℤ) * w i = m * (step v i + 24 * v i)) ↔
      102 ∣ m := by
  constructor
  · intro h; obtain ⟨w, eq⟩ := h ![0, 1, 0]; refine ⟨w 0, ?_⟩
    simpa [step] using (eq 0).symm
  · rintro ⟨z, rfl⟩; exact fun v => ⟨fun i => z * (step v i + 24 * v i), fun i => by ring⟩

private noncomputable def recover (q : ℕ → ℂ) : U :=
  ![q 1, q 2 + 24 * q 1, q 3 - 252 * q 1 + 12 * (q 2 + 24 * q 1)]

private lemma evaluate {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V →ₗ[ℂ] ℕ → ℂ)
    (F : Fin 3 → V) (qF : ∀ i n, q (F i) n = forms i n) (v : U) (n : ℕ) :
    q (combine F v) n = ∑ i, v i * (forms i n : ℂ) := by
  change q (∑ i, v i • F i) n = _
  rw [map_sum, Finset.sum_apply]; apply sum_congr rfl; intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, qF]

private lemma leading {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V →ₗ[ℂ] ℕ → ℂ)
    (F : Fin 3 → V) (qF : ∀ i n, q (F i) n = forms i n) (v : U) :
    recover (q (combine F v)) = v := by
  have get (j : Fin 6) : q (combine F v) (j.val + 1) = ∑ i, v i * (first i j : ℂ) := by
    rw [evaluate q F qF]; simp only [six]
  have h := get 0; have k := get 1; have l := get 2
  norm_num [Fin.sum_univ_three, first] at h k l; funext i
  fin_cases i <;> simp [recover, h, k, l] <;> ring

private lemma basis {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V →ₗ[ℂ] ℕ → ℂ)
    (F : Fin 3 → V) (qF : ∀ i n, q (F i) n = forms i n)
    (valence : ∀ f : V, (∀ j : Fin 3, q f (j.val + 1) = 0) → f = 0) :
    Function.Bijective (combine F) := by
  have left := leading q F qF
  refine
    ⟨fun x y h =>
      (left x).symm.trans ((congrArg (fun z => recover (q z)) h).trans (left y)), ?_⟩
  intro f; let v := recover (q f); refine ⟨v, sub_eq_zero.mp (valence _ ?_)⟩; intro j
  rw [map_sub, Pi.sub_apply, sub_eq_zero, evaluate q F qF]
  fin_cases j <;> norm_num [v, recover, Fin.sum_univ_three, h1, h2, h3] <;> ring

private lemma integral {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V →ₗ[ℂ] ℕ → ℂ)
    (F : Fin 3 → V) (qF : ∀ i n, q (F i) n = forms i n) (v : U) :
    (∀ n, ∃ a : ℤ, q (combine F v) n = a) ↔ ∃ z : L, v = earth z := by
  constructor
  · intro H; obtain ⟨a, h⟩ := H 1; obtain ⟨b, k⟩ := H 2; obtain ⟨c, l⟩ := H 3
    refine ⟨![a, b + 24 * a, c - 252 * a + 12 * (b + 24 * a)], ?_⟩
    rw [← leading q F qF v]; funext i; fin_cases i <;> simp [earth, recover, h, k, l]
  · rintro ⟨z, rfl⟩ n; refine ⟨∑ i, z i * forms i n, ?_⟩
    rw [evaluate q F qF, Int.cast_sum]; simp [earth]

private lemma operator {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V →ₗ[ℂ] ℕ → ℂ)
    (F : Fin 3 → V) (T : Module.End ℂ V) (qF : ∀ i n, q (F i) n = forms i n)
    (valence : ∀ f : V, (∀ j : Fin 3, q f (j.val + 1) = 0) → f = 0)
    (hecke : ∀ f n, q (T f) n = q f (2 * n) + 2 ^ 11 * (if 2 ∣ n then q f (n / 2) else 0))
    (v : U) :
    T (combine F v) = combine F ![-24 * v 0 + v 1, 78 * v 1, 729 * v 1 - 24 * v 2] := by
  apply sub_eq_zero.mp; apply valence; intro j
  rw [map_sub, Pi.sub_apply, sub_eq_zero, hecke, evaluate q F qF, evaluate q F qF]
  have data (n : ℕ) (j : Fin 6) (h : n = j.val + 1) (x : U) :
    (∑ i, x i * (forms i n : ℂ)) = ∑ i, x i * (first i j : ℂ) := by
    subst n
    simp only [six]
  fin_cases j <;>
          norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd,
            Nat.reduceMul, Nat.reduceDvd, ite_true, ite_false, Fin.isValue, Nat.reduceDiv,
            mul_zero, add_zero] <;>
        simp only [evaluate q F qF, Fin.sum_univ_three] <;>
      norm_num [h1, h2, h3, h4, h6] <;>
    ring

/-- **An index of 102 in the weight-twelve Hecke lattice of level three.**
Use the discriminant, the product of the twelfth powers of eta at the argument
and three times the argument, and the discriminant at three times the argument.
Their leading orders are one, two and three. Their integral linear combinations
are exactly the weight-twelve cusp forms on $\Gamma_0(3)$ with integral Fourier
coefficients. The first Hecke operator at two has columns
$(-24,0,0)$, $(1,78,729)$ and $(0,0,-24)$ in this
basis. The old lattice is the saturated plane of middle coordinate zero. The
other eigenline has normalized generator $(1,102,729)$. The sum of the integral
eigenlattices has cyclic quotient of order 102, and the projection onto the
new eigenline has exact denominator 102.

Use the eta-product modularity and Fourier products, and the good-prime Hecke
coefficient formula. For the dimension comparison use the valence bound: the
level has index four, and a cusp form already vanishes at the other cusp, so
zero Fourier coefficients through degree three at infinity force the form to
vanish. The basis, matrix, integral quotient and denominator are deduced, not
assumed as parts of the Hecke comparison.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=74),
Corollary 5.17, pp. 73–75, and §5, pp. 83–85; the discriminant product in
Theorem 4.21, pp. 57–58. The level-three integral lattice is a specialization. -/
public theorem weight_twelve_level_three_hecke_congruence_lattice :
    let V := CuspForm (Gamma0 3) 12
    let L := Fin 3 → ℤ
    let U := Fin 3 → ℂ
    let step (a : L) : L := ![-24 * a 0 + a 1, 78 * a 1, 729 * a 1 - 24 * a 2]
    let zc (a : L) : U := fun i => (a i : ℂ)
    ∃ A : (ℕ → ℕ) → ℕ → ℕ → ℤ,
      (∀ b n, A b 0 n = if n = 0 then 1 else 0) ∧
        (∀ b d n,
            A b (d + 1) n =
              ∑ j ∈ range (n / (d + 1) + 1),
                (-1 : ℤ) ^ j * ((b (d + 1)).choose j : ℤ) * A b d (n - (d + 1) * j)) ∧
          ∀ (F : Fin 3 → V) (T : Module.End ℂ V) (q : V →ₗ[ℂ] ℕ → ℂ),
            (∀ f n, q f n = PowerSeries.coeff n (qExpansion 1 ⇑f)) →
              (∀ i n,
                  q (F i) n =
                    if i.val + 1 ≤ n then
                      let k := n - (i.val + 1)
                      ((A
                            (fun d =>
                              if i = 0 then 24
                              else
                                if i = 1 then (if 3 ∣ d then 24 else 12)
                                else (if 3 ∣ d then 24 else 0))
                            k k :
                          ℤ) :
                        ℂ)
                    else 0) →
                (∀ f : V, (∀ j : Fin 3, q f (j.val + 1) = 0) → f = 0) →
                  (∀ f n,
                      q (T f) n =
                        q f (2 * n) + 2 ^ 11 * (if 2 ∣ n then q f (n / 2) else 0)) →
                    ∃ e : U ≃ₗ[ℂ] V,
                      (∀ v, e v = ∑ i, v i • F i) ∧
                        finrank ℂ V = 3 ∧
                          (∀ v : U,
                              T (e v) =
                                e ![-24 * v 0 + v 1, 78 * v 1, 729 * v 1 - 24 * v 2]) ∧
                            (∀ v : U, (∀ n, ∃ a : ℤ, q (e v) n = a) ↔ ∃ z : L, v = zc z) ∧
                              (∀ v : L,
                                  (step v = (-24 : ℤ) • v ↔ v 1 = 0) ∧
                                    (step v = (78 : ℤ) • v ↔
                                      ∃ z : ℤ, v = ![z, 102 * z, 729 * z])) ∧
                                (∃ H : AddSubgroup L,
                                    (∀ v,
                                        v ∈ H ↔
                                          ∃ x y : L,
                                            x + y = v ∧
                                              step x = (-24 : ℤ) • x ∧
                                                step y = (78 : ℤ) • y) ∧
                                      Nonempty ((L ⧸ H) ≃+ ZMod 102)) ∧
                                  ∀ m : ℤ,
                                    (∀ v : L,
                                        ∃ w : L,
                                          ∀ i : Fin 3,
                                            (102 : ℤ) * w i = m * (step v i + 24 * v i)) ↔
                                      102 ∣ m := by
  intro V L U step zc; refine ⟨productCoeff, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro F T q _ hf valence hecke
  have h : ∀ i n, q (F i) n = forms i n := by
    intro i n; rw [hf]; unfold forms
    split_ifs <;> simp
  let e := LinearEquiv.ofBijective (combine F) (basis q F h valence)
  exact
    ⟨e, fun _ => rfl, e.finrank_eq.symm.trans (Module.finrank_fin_fun ..),
      operator q F T h valence hecke, integral q F h, eigens,
      ⟨residue.ker, integralQuot.1, integralQuot.2⟩, project⟩


end LevelThreeHecke
