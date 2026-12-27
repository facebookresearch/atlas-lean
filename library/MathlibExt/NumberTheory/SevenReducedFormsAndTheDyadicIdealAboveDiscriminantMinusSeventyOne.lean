/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine the seven reduced forms and the dyadic ideal at discriminant minus seventy-one -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def z (a b : ℤ) : QuadraticAlgebra ℤ (-18) 1 :=
  ⟨a, b⟩

private def lat (m r : ℤ) : Ideal (QuadraticAlgebra ℤ (-18) 1) :=
  Ideal.span {z m 0, z (-r) 1}

private def iC : Ideal (QuadraticAlgebra ℤ (-18) 1) :=
  lat 2 0

private def r (e : Fin 7) : ℤ :=
  ![0, 2, 6, 6, 22, 54, 118] e

private def normC (a b : ℤ) : ℤ :=
  a * a + a * b + 18 * b * b

private abbrev R :=
  QuadraticAlgebra ℤ (-18) 1

private theorem linearM {I : Ideal R} {x y u v : R} (hx : x ∈ I) (hy : y ∈ I) :
    u * x + v * y ∈ I :=
  I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)

private theorem both {I : Ideal R} {m r : ℤ} (hx : z m 0 ∈ I) (hy : z (-r) 1 ∈ I) :
    lat m r ≤ I := by
  apply Ideal.span_le.mpr
  intro w h
  rcases h with h | h
  · exact h ▸ hx
  · exact (Set.mem_singleton_iff.mp h) ▸ hy

private theorem memA (m r : ℤ) : z m 0 ∈ lat m r :=
  Ideal.subset_span (Set.mem_insert _ _)

private theorem memB (m r : ℤ) : z (-r) 1 ∈ lat m r :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem lattice {m r : ℤ} (root : m ∣ r * r - r + 18) (x : R) :
    x ∈ lat m r ↔ m ∣ x.re + r * x.im := by
  constructor
  · intro h; obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp h; rw [← h]; obtain ⟨a, v⟩ := a;
    obtain ⟨b, w⟩ := b; obtain ⟨s, hs⟩ := root
    refine ⟨a + r * v - s * w, ?_⟩;
    change
      a * m + (-18) * v * 0 + (b * (-r) + (-18) * w * 1) +
          r * (a * 0 + v * m + 1 * v * 0 + (b * 1 + w * (-r) + 1 * w * 1)) =
        _;
    linear_combination -w * hs
  · rintro ⟨s, hs⟩; refine Ideal.mem_span_pair.mpr ⟨z s 0, z x.im 0, ?_⟩;
    apply QuadraticAlgebra.ext
    · change s * m + (-18) * 0 * 0 + (x.im * (-r) + (-18) * 0 * 1) = _; linear_combination -hs
    · change s * 0 + 0 * m + 1 * 0 * 0 + (x.im * 1 + 0 * (-r) + 1 * 0 * 1) = _; ring

private theorem step {m r s : ℤ}
    (double :
      ∀ a ∈ ({z m 0, z (-r) 1} : Set R),
        ∀ b ∈ ({z 2 0, z 0 1} : Set R), a * b ∈ lat (2 * m) s)
    (rep : z (-s) 1 ∈ lat m r * iC) : lat m r * iC = lat (2 * m) s := by
  apply le_antisymm
  · change Ideal.span {z m 0, z (-r) 1} * Ideal.span {z 2 0, z 0 1} ≤ _;
    rw [Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr
    intro a ha; rcases ha with ha | ha | ha | ha
    · subst a; exact double _ (by simp) _ (by simp)
    · subst a; exact double _ (by simp) _ (by simp)
    · subst a; exact double _ (by simp) _ (by simp)
    · have eq := Set.mem_singleton_iff.mp ha; subst a; exact double _ (by simp) _ (by simp)
  · apply both _ rep
    have eq : z (2 * m) 0 = z m 0 * z 2 0 := by
      apply QuadraticAlgebra.ext <;>
          dsimp [z, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
        ring
    rw [eq]; exact Ideal.mul_mem_mul (memA m r) (memA 2 0)

private theorem pow2 : iC ^ 2 = lat 4 2 := by
  rw [show 2 = 1 + 1 by decide, pow_succ, show iC ^ 1 = lat 2 0 by simp [iC]]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 2) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 2 0) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 2 0) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 2 0) (memB 2 0)
    have hp := linearM (u := z 4 0) (v := z 0 0) h1 h2
    convert (lat 2 0 * iC).add_mem hp h3 using 1; decide +kernel

private theorem pow3 : iC ^ 3 = lat 8 6 := by
  rw [show 3 = 2 + 1 by decide, pow_succ, pow2]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 6) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 4 2) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 4 2) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 4 2) (memB 2 0)
    have hp := linearM (u := z 2 0) (v := z 1 0) h1 h2
    convert (lat 4 2 * iC).add_mem hp h3 using 1; decide +kernel

private theorem pow4 : iC ^ 4 = lat 16 6 := by
  rw [show 4 = 3 + 1 by decide, pow_succ, pow3]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 6) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 8 6) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 8 6) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 8 6) (memB 2 0)
    have hp := linearM (u := z 3 0) (v := z 3 0) h1 h2
    convert (lat 8 6 * iC).add_mem hp h3 using 1; decide +kernel

private theorem pow5 : iC ^ 5 = lat 32 22 := by
  rw [show 5 = 4 + 1 by decide, pow_succ, pow4]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 22) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 16 6) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 16 6) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 16 6) (memB 2 0)
    have hp := linearM (u := z 1 0) (v := z 3 0) h1 h2
    convert (lat 16 6 * iC).add_mem hp h3 using 1; decide +kernel

private theorem pow6 : iC ^ 6 = lat 64 54 := by
  rw [show 6 = 5 + 1 by decide, pow_succ, pow5]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 54) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 32 22) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 32 22) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 32 22) (memB 2 0)
    have hp := linearM (u := z 7 0) (v := z 11 0) h1 h2
    convert (lat 32 22 * iC).add_mem hp h3 using 1; decide +kernel

private theorem pow7 : iC ^ 7 = lat 128 118 := by
  rw [show 7 = 6 + 1 by decide, pow_succ, pow6]; apply step
  · intro u hu v hv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv;
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        apply (lattice (r := 118) (by decide) _).mpr <;>
      decide +kernel
  · have h1 := Ideal.mul_mem_mul (memA 64 54) (memA 2 0)
    have h2 := Ideal.mul_mem_mul (memB 64 54) (memA 2 0)
    have h3 := Ideal.mul_mem_mul (memB 64 54) (memB 2 0)
    have hp := linearM (u := z 22 0) (v := z 27 0) h1 h2
    convert (lat 64 54 * iC).add_mem hp h3 using 1; decide +kernel

private theorem principalNorm {m r : ℤ} (hm : 0 < m) (hr : m ∣ r * r - r + 18) {a b : ℤ}
    (eq : lat m r = Ideal.span {z a b}) : normC a b = m := by
  have mem1 : z m 0 ∈ Ideal.span {z a b} := eq ▸ memA m r;
  have mem2 : z (-r) 1 ∈ Ideal.span {z a b} := eq ▸ memB m r
  obtain ⟨⟨u, v⟩, h⟩ := Ideal.mem_span_singleton.mp mem1;
  obtain ⟨⟨j, k⟩, l⟩ := Ideal.mem_span_singleton.mp mem2
  have h1 := congrArg QuadraticAlgebra.re h; have h2 := congrArg QuadraticAlgebra.im h;
  have h3 := congrArg QuadraticAlgebra.re l; have h4 := congrArg QuadraticAlgebra.im l
  change m = a * u + (-18) * b * v at h1; change 0 = a * v + b * u + 1 * b * v at h2;
  change -r = a * j + (-18) * b * k at h3; change 1 = a * k + b * j + 1 * b * k at h4
  have dv : normC a b ∣ m := by
    refine ⟨u * k - v * j, ?_⟩; unfold normC
    linear_combination h1 + (a * u - 18 * b * v) * h4 - (a * j - 18 * b * k) * h2
  have hz : z a b ∈ lat m r := eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hw := (lat m r).mul_mem_left (z 0 1) hz; obtain ⟨s, hs⟩ := (lattice hr _).mp hz;
  obtain ⟨t, ht⟩ := (lattice hr _).mp hw
  change a + r * b = m * s at hs;
  change 0 * a + (-18) * 1 * b + r * (0 * b + 1 * a + 1 * 1 * b) = m * t at ht
  have dm : m ∣ normC a b := by
    refine ⟨s * (a + b) - t * b, ?_⟩; unfold normC
    linear_combination (a + b) * hs - b * ht
  have pos : 0 ≤ normC a b := by unfold normC; nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  have nz : normC a b ≠ 0 := by
    intro hzero; obtain ⟨u, hu⟩ := dv; rw [hzero, zero_mul] at hu
    omega
  exact le_antisymm (Int.le_of_dvd hm dv) (Int.le_of_dvd (show 0 < normC a b by omega) dm)

private theorem bounds {a b : ℤ} (h : normC a b ≤ 128) : -20 ≤ a ∧ a ≤ 20 ∧ -3 ≤ b ∧ b ≤ 3 := by
  unfold normC at h; have sq : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg _
  constructor
  · nlinarith [sq_nonneg (a + 2 * b), sq_nonneg b]
  constructor
  · nlinarith [sq_nonneg (a + 2 * b), sq_nonneg b]
  constructor <;> nlinarith [sq_nonneg (2 * a + b)]

private theorem parity {m r a b : ℤ} (hm : 2 ∣ m) (hr : 2 ∣ r) (root : m ∣ r * r - r + 18)
    (eq : lat m r = Ideal.span {z a b}) : a % 2 = 0 ∧ b % 2 = 1 := by
  have mem : z a b ∈ lat m r := eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have ha := dvd_trans hm ((lattice root _).mp mem);
  have evenR : 2 ∣ r * b := dvd_mul_of_dvd_left hr b;
  have ea : 2 ∣ a := (dvd_add_left evenR).mp ha
  have span : z (-r) 1 ∈ Ideal.span {z a b} := eq ▸ memB m r;
  obtain ⟨⟨u, v⟩, h⟩ := Ideal.mem_span_singleton.mp span;
  have zz := congrArg QuadraticAlgebra.im h
  change 1 = a * v + b * u + 1 * b * v at zz; constructor
  · exact Int.emod_eq_zero_of_dvd ea
  · by_contra hz; have eb : 2 ∣ b := by omega
    obtain ⟨c, hc⟩ := ea; obtain ⟨d, hd⟩ := eb; rw [hc, hd] at zz;
    have bad : 2 ∣ (1 : ℤ) := ⟨c * v + d * u + d * v, by linear_combination zz⟩;
    norm_num at bad

private theorem finiteC (a b : ℤ) (e : Fin 7) (h : normC a b = (2 : ℤ) ^ (e.val + 1))
    (ha : a % 2 = 0) (hb : b % 2 = 1) : e = 6 ∧ ((a, b) = (10, 1) ∨ (a, b) = (-10, -1)) := by
  have lim : ∀ e : Fin 7, (2 : ℤ) ^ (e.val + 1) ≤ 128 := by decide
  have v := bounds (le_trans (le_of_eq h) (lim e))
  let i : Fin 41 := ⟨(a + 20).toNat, by omega⟩
  let j : Fin 7 := ⟨(b + 3).toNat, by omega⟩
  have c :
    ∀ i : Fin 41,
      ∀ j : Fin 7,
        ∀ e : Fin 7,
          let a : ℤ := i.val - 20;
          let b : ℤ := j.val - 3;
          normC a b = (2 : ℤ) ^ (e.val + 1) →
            a % 2 = 0 → b % 2 = 1 → e = 6 ∧ ((a, b) = (10, 1) ∨ (a, b) = (-10, -1)) :=
    by decide +kernel
  have ei : (i.val : ℤ) - 20 = a := by dsimp [i]; omega
  have ej : (j.val : ℤ) - 3 = b := by dsimp [j]; omega
  have z := c i j e; dsimp only at z; rw [ei, ej] at z; exact z h ha hb

private theorem allPow (e : Fin 7) : iC ^ (e.val + 1) = lat ((2 : ℤ) ^ (e.val + 1)) (r e) := by
  fin_cases e
  · simp [iC, r]
  · exact pow2
  · exact pow3
  · exact pow4
  · exact pow5
  · exact pow6
  · exact pow7

private theorem finalP : lat 128 118 = Ideal.span {z 10 1} := by
  apply le_antisymm
  · apply both
    · exact Ideal.mem_span_singleton.mpr ⟨z 11 (-1), by decide +kernel⟩
    · exact Ideal.mem_span_singleton.mpr ⟨z (-10) 1, by decide +kernel⟩
  · apply Ideal.span_le.mpr; intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx;
    exact (lattice (r := 118) (by decide) _).mpr (by decide)

/-- **Determine the seven reduced forms and the dyadic ideal at discriminant minus seventy-one**

At discriminant $-71$ the primitive reduced forms have coefficients $(1,1,18)$, $(2,\pm1,9)$,
$(3,\pm1,6)$ and $(4,\pm3,5)$. Thus the Gauss class number is seven.

In $\mathbb Z[\omega]$ with $\omega^2-\omega+18=0$, let $I=(2,\omega)$. For $k=1,\ldots,7$,
membership of $a+b\omega$ in $I^k$ means $a+r_k b\equiv0\pmod{2^k}$, where the successive
$r_k$ are $0,2,6,6,22,54,118$. The seventh power is generated by $10+\omega$; none of the
first six powers is principal. Among elements with even $a$ and odd $b$, the norm
$a^2+ab+18b^2$ takes no value $2^k$ for $1\le k < 7$ and equals $128$ only at $\pm(10+\omega)$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=669)
author edition v1.0.7u (5 August 2026), the reduced-form computation is posed as an exercise
in §35, Exercise 35.7, p. 649. The ideal-power and principality computation is a further
deduction. -/
public theorem seven_reduced_forms_and_the_dyadic_ideal_above_discriminant_minus_seventy_one :
    let z (a b : ℤ) : QuadraticAlgebra ℤ (-18) 1 := ⟨a, b⟩
    let lat (m r : ℤ) : Ideal (QuadraticAlgebra ℤ (-18) 1) := Ideal.span {z m 0, z (-r) 1}
    let iC : Ideal (QuadraticAlgebra ℤ (-18) 1) := lat 2 0
    let r (e : Fin 7) : ℤ := ![0, 2, 6, 6, 22, 54, 118] e
    let normC (a b : ℤ) : ℤ := a * a + a * b + 18 * b * b
    reducedFormsOfDiscriminant (-71) =
        {(1, 1, 18), (2, -1, 9), (2, 1, 9), (3, -1, 6), (3, 1, 6), (4, -3, 5), (4, 3, 5)} ∧
      gaussClassNumber (-71) = 7 ∧
        (∀ e : Fin 7,
            ∀ w : QuadraticAlgebra ℤ (-18) 1,
              w ∈ iC ^ (e.val + 1) ↔ (2 : ℤ) ^ (e.val + 1) ∣ w.re + r e * w.im) ∧
          iC ^ 7 = Ideal.span {z 10 1} ∧
            (∀ e : Fin 7,
                (∃ w : QuadraticAlgebra ℤ (-18) 1, iC ^ (e.val + 1) = Ideal.span { w }) ↔
                  e = 6) ∧
              ∀ e : Fin 7,
                ∀ a b : ℤ,
                  normC a b = (2 : ℤ) ^ (e.val + 1) →
                    a % 2 = 0 → b % 2 = 1 → e = 6 ∧ ((a, b) = (10, 1) ∨ (a, b) = (-10, -1)) := by
  intro z lat iC r normC
  refine
    ⟨by decide +kernel, by decide +kernel, ?_, pow7.trans finalP, ?_, fun e a b ↦
      finiteC a b e⟩
  · intro e w; change w ∈ MetaMathlibExt.iC ^ (e.val + 1) ↔ _; rw [allPow]; apply lattice;
    exact
      (by decide +kernel :
          ∀ e : Fin 7,
            (2 : ℤ) ^ (e.val + 1) ∣
              MetaMathlibExt.r e * MetaMathlibExt.r e - MetaMathlibExt.r e + 18)
        e
  · intro e; constructor
    · rintro ⟨⟨a, b⟩, he⟩;
      have eq :
        lat ((2 : ℤ) ^ (e.val + 1)) (MetaMathlibExt.r e) =
          Ideal.span {MetaMathlibExt.z a b} :=
        (allPow e).symm.trans he
      have h :
        ∀ e : Fin 7,
          0 < (2 : ℤ) ^ (e.val + 1) ∧
            2 ∣ (2 : ℤ) ^ (e.val + 1) ∧
              2 ∣ MetaMathlibExt.r e ∧
                (2 : ℤ) ^ (e.val + 1) ∣
                  MetaMathlibExt.r e * MetaMathlibExt.r e - MetaMathlibExt.r e + 18 :=
        by decide +kernel
      have ht := h e; have par := parity ht.2.1 ht.2.2.1 ht.2.2.2 eq;
      exact (finiteC a b e (principalNorm ht.1 ht.2.2.2 eq) par.1 par.2).1
    · rintro rfl; exact ⟨z 10 1, pow7.trans finalP⟩

end MetaMathlibExt
