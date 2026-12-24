/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Multiplier order of a rank-two quadratic lattice

## References

* P. L. Clark, [*8430 Handout 4*](https://web.archive.org/web/20140323152928id_/http://math.uga.edu/~pete/8430notes4.pdf),
  Lemma 4, p. 4.
-/

namespace MetaMathlibExt
open Submodule
private lemma pair_mem {K : Type*} [Field K] (t x : K) :
    x ∈ span ℤ ({1,t} : Set K) ↔ ∃ r s : ℤ, x=r+s*t := by
  rw [mem_span_pair]; simp only [zsmul_eq_mul,mul_one]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ eq_comm

/-- **The primitive quadratic relation determines the multiplier order of a lattice.**
Let $K$ have rational basis $1,\tau$, and suppose $a\tau^2+b\tau+c=0$ for relatively prime
integer coefficients $a,b,c$. The elements of $K$ preserving the additive lattice
$L=\mathbb Z+\mathbb Z\tau$ by multiplication form precisely $\mathbb Z+\mathbb Z(a\tau)$,
which is also the ring $\mathbb Z[a\tau]$.

Source: P. L. Clark, [*8430 Handout 4*](https://web.archive.org/web/20140323152928id_/http://math.uga.edu/~pete/8430notes4.pdf),
Lemma 4, p. 4, identifies the multiplier order in both of these forms (under $a > 0$; the
statement for arbitrary $a \in \mathbb{Z}$ is proved here). -/
public theorem quadratic_lattice_multiplier_order_leading_coefficient {K : Type*} [Field K]
    [Algebra ℚ K] (e : Module.Basis (Fin 2) ℚ K) (he : e 0 = 1) (t : K) (ht : e 1 = t)
    (a b c : ℤ) (hp : a.gcd (b.gcd c) = 1) (hf : (a : K) * t ^ 2 + b * t + c = 0) :
    let L := span ℤ ({1,t} : Set K)
    ∀ x : K, ((∀ y ∈ L, x*y ∈ L) ↔ x ∈ span ℤ ({1,(a:K)*t} : Set K)) ∧
      (x ∈ span ℤ ({1,(a:K)*t} : Set K) ↔ x ∈ Algebra.adjoin ℤ {(a:K)*t}) := by
  let L := span ℤ ({1,t} : Set K)
  let P : Subalgebra ℤ K := {
    carrier := {x | ∀ y ∈ L, x*y ∈ L}
    algebraMap_mem' := fun r y h ↦ by simpa [zsmul_eq_mul] using L.smul_mem r h
    add_mem' := fun hx hy y h ↦ by rw [add_mul]; exact L.add_mem (hx y h) (hy y h)
    mul_mem' := fun hx hy y h ↦ by rw [mul_assoc]; exact hx _ (hy y h) }
  have gen : (a:K)*t ∈ P := by
    intro y hy; obtain ⟨r,s,rfl⟩ := (pair_mem _ _).mp hy
    apply (pair_mem _ _).mpr; refine ⟨-s*c,a*r-s*b,?_⟩; push_cast; linear_combination (s:K)*hf
  have sub : Algebra.adjoin ℤ {(a:K)*t} ≤ P := Algebra.adjoin_le (by simpa using gen)
  have inc : span ℤ ({1,(a:K)*t} : Set K) ≤ (Algebra.adjoin ℤ {(a:K)*t}).toSubmodule :=
    span_le.mpr (by rintro y (rfl|h); · exact Subalgebra.one_mem _
                    exact Set.mem_singleton_iff.mp h ▸ Algebra.subset_adjoin (by simp))
  have li : LinearIndependent ℚ ![(1:K),t] := by
    convert e.linearIndependent using 1; funext i; fin_cases i <;> simp [he,ht]
  have compare (r s : ℤ) (h : (r:K)+s*t=0) : r=0 ∧ s=0 := by
    have H := LinearIndependent.pair_iff.mp li (r:ℚ) (s:ℚ) (by
      simpa only [Algebra.smul_def,mul_one,eq_ratCast,Rat.cast_intCast] using h)
    exact_mod_cast H
  dsimp only; intro x
  have forward (h : x ∈ P) : x ∈ span ℤ ({1,(a:K)*t} : Set K) := by
    have hx : x ∈ L := by simpa using h 1 (subset_span (by simp))
    obtain ⟨u,v,hx⟩ := (pair_mem _ _).mp hx
    obtain ⟨w,z,hy⟩ := (pair_mem _ _).mp (h t (subset_span (by simp)))
    rw [hx] at hy
    have H := compare (a*w+v*c) (a*z+v*b-a*u) (by push_cast; linear_combination (v:K)*hf-(a:K)*hy)
    have hc : a ∣ v*c := ⟨-w,by nlinarith [H.1]⟩
    have hb : a ∣ v*b := ⟨u-z,by nlinarith [H.2]⟩
    have hd : a ∣ (b.gcd c:ℤ)*v := by
      rw [Int.gcd_eq_gcd_ab]
      convert dvd_add (hb.mul_right (b.gcdA c)) (hc.mul_right (b.gcdB c)) using 1; ring
    obtain ⟨j,hj⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hp).dvd_of_dvd_mul_left hd
    apply (pair_mem _ _).mpr; refine ⟨u,j,?_⟩; rw [hx,hj]; push_cast; ring
  exact ⟨⟨forward,fun h ↦ sub (inc h)⟩,⟨fun h ↦ inc h,fun h ↦ forward (sub h)⟩⟩

end MetaMathlibExt
