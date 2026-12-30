/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.LinearCombination

/-!
# Sums of a fixed number of squares over a field of rational functions

Let $k$ be a field of characteristic different from $2$ and let $m \ge 1$ be an integer. A
polynomial $f \in k[t]$ is a sum of $m$ squares in a fraction field of $k[t]$ exactly when it is a
sum of $m$ squares in $k[t]$ (`exists_sum_sq_eq_algebraMap_iff`).

## References

* [Y. Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
  variables* (§2, (2.2)(3), p. 4)][hu2015pythagoras] (not read; unverified); read in
  arXiv:1303.1005v2, whose numbering is used.
-/

public section

namespace MathlibExt.Algebra.Polynomial.SumsOfSquares

open _root_.Polynomial

private theorem sum_sq_add_mul {R ι : Type*} [CommSemiring R] (s : Finset ι) (α β : R)
    (x y : ι → R) :
    ∑ i ∈ s, (α * x i + β * y i) ^ 2 =
      α ^ 2 * ∑ i ∈ s, x i ^ 2 + 2 * α * β * ∑ i ∈ s, x i * y i + β ^ 2 * ∑ i ∈ s, y i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {k : Type*} [Field k]

private theorem exists_of_isotropic {m : ℕ} (h2 : (2 : k) ≠ 0) {w : Fin m → k} (hw : w ≠ 0)
    (hQ : ∑ i, w i ^ 2 = 0) (f : k[X]) : ∃ p : Fin m → k[X], ∑ i, p i ^ 2 = f := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hj
  let a : Fin m → k := Pi.single j (w j)⁻¹
  have hwa : ∑ i, a i * w i = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [a, hj]
    · intro i _ hij
      simp [a, hij]
    · simp
  let g : k[X] := C (2 : k)⁻¹ * (f - C (∑ i, a i ^ 2))
  refine ⟨fun i => 1 * C (a i) + g * C (w i), ?_⟩
  rw [sum_sq_add_mul]
  have e1 : ∑ i, (C (a i) : k[X]) ^ 2 = C (∑ i, a i ^ 2) := by simp [map_sum, map_pow]
  have e2 : ∑ i, (C (a i) : k[X]) * C (w i) = 1 := by
    rw [← map_one C, ← hwa, map_sum]
    simp [map_mul]
  have e3 : ∑ i, (C (w i) : k[X]) ^ 2 = 0 := by
    rw [← map_zero C, ← hQ, map_sum]
    simp [map_pow]
  have e4 : (2 : k[X]) * C (2 : k)⁻¹ = 1 := by
    rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ h2, C_1]
  rw [e1, e2, e3]
  simp only [g]
  linear_combination (f - C (∑ i, a i ^ 2)) * e4

private theorem descent {m : ℕ} (hanis : ∀ w : Fin m → k, ∑ i, w i ^ 2 = 0 → w = 0)
    (f : k[X]) : ∀ n (b : k[X]), b ≠ 0 → b.natDegree = n → ∀ a : Fin m → k[X],
      ∑ i, a i ^ 2 = b ^ 2 * f → ∃ p : Fin m → k[X], ∑ i, p i ^ 2 = f := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hb hbn a ha
  let h : Fin m → k[X] := fun i => a i / b
  let r : Fin m → k[X] := fun i => a i % b
  have hdecomp : ∀ i, a i = b * h i + 1 * r i := fun i => by
    simp only [one_mul, h, r]; exact (EuclideanDomain.div_add_mod (a i) b).symm
  have ha' : ∑ i, (b * h i + 1 * r i) ^ 2 = b ^ 2 * f := by
    rw [← ha]; exact Finset.sum_congr rfl fun i _ => by rw [← hdecomp i]
  rw [sum_sq_add_mul] at ha'
  by_cases hr : r = 0
  · refine ⟨h, mul_left_cancel₀ (pow_ne_zero 2 hb) ?_⟩
    have hr0 : ∀ i, r i = 0 := fun i => congrFun hr i
    simp only [hr0, mul_zero, Finset.sum_const_zero, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ha'
    exact ha'
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
    simp only [Pi.zero_apply] at hj
    let s := Finset.univ.filter fun i => r i ≠ 0
    have hs : s.Nonempty := ⟨j, by simp [s, hj]⟩
    obtain ⟨i₀, hi₀, hd⟩ := Finset.exists_mem_eq_sup s hs fun i => (r i).natDegree
    have hri₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let d := (r i₀).natDegree
    have hle : ∀ i, (r i).natDegree ≤ d := by
      intro i
      by_cases hi : r i = 0
      · simp [hi]
      · rw [show d = s.sup fun i => (r i).natDegree from hd.symm]
        exact Finset.le_sup (f := fun i => (r i).natDegree) (by simp [s, hi])
    have hdb : d < b.natDegree := natDegree_lt_natDegree hri₀ (degree_mod_lt _ hb)
    have hcoeff : (∑ i, r i ^ 2).coeff (2 * d) = ∑ i, (r i).coeff d ^ 2 := by
      rw [finsetSum_coeff]
      exact Finset.sum_congr rfl fun i _ => coeff_pow_of_natDegree_le (hle i)
    have hw : (fun i => (r i).coeff d) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 i₀
      simp only [Pi.zero_apply] at h1
      rw [coeff_natDegree] at h1
      exact hri₀ (leadingCoeff_eq_zero.mp h1)
    have hRne : ∑ i, r i ^ 2 ≠ 0 := by
      intro h0
      apply hw
      apply hanis
      rw [← hcoeff, h0, coeff_zero]
    have hRdeg : (∑ i, r i ^ 2).natDegree ≤ 2 * d :=
      natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_pow_le.trans (by
        have := hle i
        omega)
    let lam : k[X] := f - ∑ i, h i ^ 2
    let S : k[X] := ∑ i, h i * r i
    let c : k[X] := b * lam - 2 * S
    have hR : ∑ i, r i ^ 2 = b * c := by
      simp only [c, lam, S]
      linear_combination ha'
    have hc : c ≠ 0 := by
      intro h0
      apply hRne
      rw [hR, h0, mul_zero]
    have hcdeg : c.natDegree < n := by
      have := natDegree_mul hb hc
      rw [← hR] at this
      omega
    refine ih c.natDegree hcdeg c hc rfl (fun i => c * h i + (-lam) * r i) ?_
    rw [sum_sq_add_mul]
    simp only [c, lam, S] at hR ⊢
    linear_combination (f - ∑ i, h i ^ 2) ^ 2 * hR

/-- **A polynomial sum of rational squares has a polynomial representation of the same
length.** Let $k$ be a field of characteristic different from $2$, let $t$ be an indeterminate,
and let $K$ be a fraction field of the polynomial ring $k[t]$, such as `FractionRing k[X]` or
`RatFunc k`; identify $k[t]$ with its image in $K$. For every integer $m \ge 1$ and every
$f \in k[t]$, $f$ is a sum of $m$ squares of elements of $K$ if and only if it is a sum of $m$
squares of polynomials. Zero summands are allowed. The hypothesis $m \ge 1$ is not needed: for
$m = 0$ both sides say $f = 0$.

Source: derived here. [Y. Hu, *The Pythagoras number and the u-invariant of Laurent series fields
in several variables* (§2, (2.2)(3), p. 4)][hu2015pythagoras] (not read; unverified); read in
arXiv:1303.1005v2, whose numbering is used. That passage deduces from the Cassels–Pfister
theorem, for which it cites T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005),
Theorem IX.1.3 (not read; unverified), that $k[t]$ and its fraction field have the same
Pythagoras number and the same level. -/
theorem exists_sum_sq_eq_algebraMap_iff {k K : Type*} [Field k] [CommRing K] [Algebra k[X] K]
    [IsFractionRing k[X] K] (hk : ringChar k ≠ 2) (m : ℕ) (_hm : 1 ≤ m) (f : k[X]) :
    (∃ g : Fin m → K, ∑ i, g i ^ 2 = algebraMap k[X] K f) ↔
      ∃ p : Fin m → k[X], ∑ i, p i ^ 2 = f := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    by_cases hiso : ∃ w : Fin m → k, w ≠ 0 ∧ ∑ i, w i ^ 2 = 0
    · obtain ⟨w, hw, hQ⟩ := hiso
      exact exists_of_isotropic (Ring.two_ne_zero hk) hw hQ f
    · have hanis : ∀ w : Fin m → k, ∑ i, w i ^ 2 = 0 → w = 0 := fun w hw0 => by
        by_contra hne
        exact hiso ⟨w, hne, hw0⟩
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
      have hb' : ∀ i, ∃ a : k[X], algebraMap k[X] K a = (b : k[X]) • g i := fun i => hb i
      choose a ha using hb'
      have hb0 : (b : k[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero b
      refine descent hanis f _ b hb0 rfl a ?_
      apply IsFractionRing.injective k[X] K
      simp only [map_sum, map_pow, map_mul, ha, Algebra.smul_def, mul_pow, ← Finset.mul_sum, hg]
  · rintro ⟨p, hp⟩
    exact ⟨fun i => algebraMap k[X] K (p i), by rw [← hp, map_sum]; simp [map_pow]⟩

end MathlibExt.Algebra.Polynomial.SumsOfSquares
