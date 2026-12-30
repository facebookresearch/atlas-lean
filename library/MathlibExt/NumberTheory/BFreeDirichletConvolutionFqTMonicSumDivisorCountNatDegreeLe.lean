/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import MathlibExt.NumberTheory.FunctionField.BFreeConvolution
public import MathlibExt.NumberTheory.FunctionField.DivisorEuler
public import MathlibExt.NumberTheory.FunctionField.KappaPowMoebius
public import MathlibExt.NumberTheory.FunctionField.MonicConvolution
public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumModOneIsBigO
public import MathlibExt.NumberTheory.FunctionField.MonicCount
public import MathlibExt.NumberTheory.FunctionField.MonicPerron

/-!
# Summatory divisor function over a finite field

`MetaMathlibExt.monic_sum_divisorCount_natDegree_le` evaluates the sum of the monic divisor
counts of monic polynomials of degree at most `N`. The proof counts ordered monic
factor pairs by their total degree and the degree of the first factor.

Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Proposition 4
(`integers-2026-A80-prop-4`), case `h = 2`, `m = 1`.
-/

open Polynomial

namespace MetaMathlibExt

/-- Monic polynomials of degree exactly `n`. -/
private abbrev MonicOfDegree (F : Type*) [Field F] (n : ℕ) :=
  {f : F[X] // f.Monic ∧ f.natDegree = n}

/-- Monic divisors of `f`. -/
private abbrev MonicDivisor {F : Type*} [Field F] (f : F[X]) :=
  {a : F[X] // a.Monic ∧ a ∣ f}

/-- A monic polynomial of degree `n` with a chosen monic divisor is specified by an ordered
pair of monic factors whose degrees add to `n`. -/
private noncomputable def factorDegreeEquiv {F : Type*} [Field F] (n : ℕ) :
    (Σ d : Fin (n + 1), MonicOfDegree F d × MonicOfDegree F (n - d)) ≃
      (Σ f : MonicOfDegree F n, MonicDivisor f.val) := by
  let toDivisor : (Σ d : Fin (n + 1), MonicOfDegree F d × MonicOfDegree F (n - d)) →
      (Σ f : MonicOfDegree F n, MonicDivisor f.val) := fun ⟨d, a, b⟩ =>
    ⟨⟨a.val * b.val, a.property.1.mul b.property.1, by
        rw [a.property.1.natDegree_mul b.property.1, a.property.2, b.property.2]
        exact Nat.add_sub_of_le (Nat.le_of_lt_succ d.isLt)⟩,
      ⟨a.val, a.property.1, dvd_mul_right _ _⟩⟩
  refine Equiv.ofBijective toDivisor ⟨?_, ?_⟩
  · rintro ⟨⟨d, hd⟩, a, b⟩ ⟨⟨e, he⟩, c, g⟩ h
    have hprod : a.val * b.val = c.val * g.val := congrArg (fun p => p.1.val) h
    have hdiv : a.val = c.val := congrArg (fun p => p.2.val) h
    have hdegree : d = e :=
      a.property.2.symm.trans ((congrArg natDegree hdiv).trans c.property.2)
    subst e
    have ha : a = c := Subtype.ext hdiv
    subst c
    have hb : b = g := Subtype.ext (mul_left_cancel₀ a.property.1.ne_zero hprod)
    subst g
    rfl
  · rintro ⟨⟨f, hf, hn⟩, a, ha, hab⟩
    change a ∣ f at hab
    obtain ⟨b, rfl⟩ := hab
    have hb : b.Monic := ha.of_mul_monic_left hf
    rw [ha.natDegree_mul hb] at hn
    refine ⟨⟨⟨a.natDegree, by omega⟩, ⟨a, ha, rfl⟩, ⟨b, hb, ?_⟩⟩, rfl⟩
    change b.natDegree = n - a.natDegree
    omega

private theorem finite_monicOfDegree {F : Type*} [Field F] [Finite F] (n : ℕ) :
    {f : F[X] | f.Monic ∧ f.natDegree = n}.Finite :=
  (finite_monics (F := F) n).subset fun _ hf => ⟨hf.1, hf.2.le⟩

private theorem finite_monicDivisor {F : Type*} [Field F] [Finite F] {f : F[X]} (hf : f.Monic) :
    {a : F[X] | a.Monic ∧ a ∣ f}.Finite :=
  (finite_monics (F := F) f.natDegree).subset fun _ ha =>
    ⟨ha.1, natDegree_le_of_dvd ha.2 hf.ne_zero⟩

private theorem sum_divisorCount_ofDegree {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n},
        monicDirichletConv (fun _ => (1 : ℂ)) (fun _ => 1) f =
      ((n : ℂ) + 1) * (Fintype.card F : ℂ) ^ n := by
  classical
  let monicFintype (d : ℕ) : Fintype (MonicOfDegree F d) :=
    (finite_monicOfDegree (F := F) d).fintype
  let divisorFintype (f : MonicOfDegree F n) : Fintype (MonicDivisor f.val) :=
    (finite_monicDivisor f.property.1).fintype
  calc
    _ = (Nat.card (Σ f : MonicOfDegree F n, MonicDivisor f.val) : ℂ) := by
      have hsubtype :
          (∑ᶠ f : MonicOfDegree F n, monicDirichletConv (fun _ => (1 : ℂ)) (fun _ => 1) f.val) =
            ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree = n},
              monicDirichletConv (fun _ => (1 : ℂ)) (fun _ => 1) f := by
        rw [finsum_subtype_eq_finsum_cond (fun f : F[X] => f.Monic ∧ f.natDegree = n),
          finsum_mem_def]
        refine finsum_congr fun f => ?_
        simp only [finsum_eq_if, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Nat.card_sigma, Nat.cast_sum, ← hsubtype, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hf := finite_monicDivisor f.property.1
      have hcard : Nat.card (MonicDivisor f.val) = hf.toFinset.card :=
        Nat.card_eq_card_finite_toFinset hf
      rw [monicDirichletConv, finsum_mem_eq_finite_toFinset_sum _ hf, hcard]
      simp
    _ = _ := by
      rw [← Nat.card_congr (factorDegreeEquiv (F := F) n), Nat.card_sigma]
      have hcard (d : ℕ) : Nat.card (MonicOfDegree F d) = Fintype.card F ^ d := by
        rw [Nat.card_congr ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv),
          Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
      have hdegree (d : Fin (n + 1)) : (d : ℕ) + (n - d) = n :=
        Nat.add_sub_of_le (Nat.le_of_lt_succ d.isLt)
      simp only [Nat.card_prod, hcard, ← pow_add, hdegree]
      simp

@[expose] public section

/-- **Summatory divisor function for monic polynomials over a finite field.** Let $F$ be a finite
field with $q$ elements. For monic $f \in F[T]$, the Dirichlet convolution $(1 * 1)(f)$ of the
constant function $1$ with itself is the number of monic divisors of $f$. Then for every natural
number $N$,

$$\sum_{f \text{ monic},\ \deg f \le N} (1 * 1)(f) =
\frac{(N + 1) q^{N + 2} - (N + 2) q^{N + 1} + 1}{(q - 1)^2}.$$

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Proposition 4
(`integers-2026-A80-prop-4`), case `h = 2`, `m = 1`. -/
public theorem monic_sum_divisorCount_natDegree_le {F : Type*} [Field F] [Fintype F]
    (N : ℕ) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N},
        monicDirichletConv (fun _ => (1 : ℂ)) (fun _ => 1) f =
      (((N + 1 : ℂ) * (Fintype.card F : ℂ) ^ (N + 2) - (N + 2) * (Fintype.card F : ℂ) ^ (N + 1)
          + 1) / ((Fintype.card F : ℂ) - 1) ^ 2)
 := by
  have hq : (Fintype.card F : ℂ) ≠ 1 := by
    exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hq))).2
  induction N with
  | zero =>
    have hset : {f : F[X] | f.Monic ∧ f.natDegree ≤ 0} = {1} := by
      ext f
      exact monic_natDegree_le_zero_iff
    rw [hset, finsum_mem_singleton, monicDirichletConv_one]
    simp only [Nat.cast_zero, zero_add, one_mul]
    ring
  | succ n ih =>
    let lower : Set F[X] := {f | f.Monic ∧ f.natDegree ≤ n}
    let top : Set F[X] := {f | f.Monic ∧ f.natDegree = n + 1}
    have hset : {f : F[X] | f.Monic ∧ f.natDegree ≤ n + 1} = lower ∪ top := by
      ext f
      change f.Monic ∧ f.natDegree ≤ n + 1 ↔
        (f.Monic ∧ f.natDegree ≤ n) ∨ (f.Monic ∧ f.natDegree = n + 1)
      by_cases hf : f.Monic
      · simp only [hf, true_and]
        omega
      · simp [hf]
    have hdisj : Disjoint lower top := Set.disjoint_left.mpr fun f hl ht => by
      have hl' : f.natDegree ≤ n := hl.2
      have ht' : f.natDegree = n + 1 := ht.2
      omega
    rw [hset, finsum_mem_union hdisj (finite_monics n) (finite_monicOfDegree (n + 1)),
      sum_divisorCount_ofDegree, add_mul, ih]
    simp only [Nat.cast_add, Nat.cast_one, pow_add, pow_one]
    ring

end

end MetaMathlibExt
