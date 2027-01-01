/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.BoundedEngelPrime
import Mathlib.Order.Zorn
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A prime ideal preserving long words

If a finite alphabet admits arbitrarily long nonzero products, maximize the ideal modulo
which this remains true. Annihilators on the left and right show that this ideal is prime.
-/

namespace LieAlgebra.BoundedEngel.Internal

variable {R : Type} [Ring R] {ι : Type}

private def survives (g : ι → R) (P : TwoSidedIdeal R) : Prop :=
  ∀ k : ℕ, ∃ xs : List ι, xs.length = k ∧ (xs.map g).prod ∉ P

private theorem maximal_survives [Finite ι] (g : ι → R) (h : survives g ⊥) :
    ∃ P : TwoSidedIdeal R, survives g P ∧ ∀ I, P ≤ I → survives g I → I ≤ P := by
  let F : Set (TwoSidedIdeal R) := {P | survives g P}
  have hub (C : Set (TwoSidedIdeal R)) (hC : C ⊆ F) (hc : IsChain (· ≤ ·) C)
      (A : TwoSidedIdeal R) (hA : A ∈ C) : ∃ B ∈ F, ∀ D ∈ C, D ≤ B := by
    let U := {x | ∃ D ∈ C, x ∈ D}
    have hz : (0 : R) ∈ U := ⟨A, hA, A.zero_mem⟩
    have hadd : ∀ {x y}, x ∈ U → y ∈ U → x + y ∈ U := by
      rintro x y ⟨D, hd, hx⟩ ⟨B, hb, hy⟩
      obtain ⟨Z, hZ, hd', hb'⟩ := hc.directedOn D hd B hb
      exact ⟨Z, hZ, Z.add_mem (hd' hx) (hb' hy)⟩
    let I := TwoSidedIdeal.mk' U hz hadd
      (by rintro x ⟨D, hd, hx⟩; exact ⟨D, hd, D.neg_mem hx⟩)
      (by rintro x y ⟨D, hd, hy⟩; exact ⟨D, hd, D.mul_mem_left x y hy⟩)
      (by rintro x y ⟨D, hd, hx⟩; exact ⟨D, hd, D.mul_mem_right x y hx⟩)
    have hI (x : R) : x ∈ I ↔ x ∈ U := TwoSidedIdeal.mem_mk' ..
    refine ⟨I, ?_, fun D hd x hx => (hI x).mpr ⟨D, hd, hx⟩⟩
    intro k
    by_contra! hk
    have hs (f : Fin k → ι) : ∃ D : C, ((List.ofFn f).map g).prod ∈ D.val := by
      obtain ⟨D, hd, hm⟩ := (hI _).mp (hk (List.ofFn f) (by simp))
      exact ⟨⟨D, hd⟩, hm⟩
    choose D hd using hs
    have : Nonempty C := ⟨⟨A, hA⟩⟩
    have hdir : Directed (· ≤ ·) (fun I : C => I.val) := by
      intro X Y
      obtain ⟨Z, hZ, hx, hy⟩ := hc.directedOn _ X.2 _ Y.2
      exact ⟨⟨Z, hZ⟩, hx, hy⟩
    let _ := Fintype.ofFinite ι
    obtain ⟨B, hB⟩ := hdir.finite_le D
    obtain ⟨xs, hlen, hxs⟩ := hC B.2 k
    subst k
    apply hxs
    simpa only [List.ofFn_get] using (hB xs.get) (hd xs.get)
  obtain ⟨P, _, hP, hmax⟩ := zorn_le_nonempty₀ F hub ⊥ h
  exact ⟨P, hP, fun I hle hi => hmax hi hle⟩

private def leftAnn (P : TwoSidedIdeal R) (b : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ r : R, x * r * b ∈ P}
    (by intro r; simp only [zero_mul]; exact P.zero_mem)
    (by intro x y hx hy r; rw [add_mul, add_mul]; exact P.add_mem (hx r) (hy r))
    (by intro x hx r; rw [neg_mul, neg_mul]; exact P.neg_mem (hx r))
    (by intro x y hy r; rw [mul_assoc x y, mul_assoc]; exact P.mul_mem_left _ _ (hy r))
    (by intro x y hx r; rw [mul_assoc x y]; exact hx _)

private def rightAnn (P I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y | ∀ x ∈ I, x * y ∈ P}
    (by intro x _; rw [mul_zero]; exact P.zero_mem)
    (by intro y z hy hz x hx; rw [mul_add]; exact P.add_mem (hy x hx) (hz x hx))
    (by intro y hy x hx; rw [mul_neg]; exact P.neg_mem (hy x hx))
    (by intro y z hz x hx; rw [← mul_assoc]; exact hz _ (I.mul_mem_right _ _ hx))
    (by intro y z hy x hx; rw [← mul_assoc]; exact P.mul_mem_right _ _ (hy x hx))

/-- A finite alphabet with nonzero words of every length still has them modulo some prime ideal. -/
public theorem prime_of_words [Finite ι] (g : ι → R)
    (h : ∀ k : ℕ, ∃ xs : List ι, xs.length = k ∧ (xs.map g).prod ≠ 0) :
    ∃ P : TwoSidedIdeal R, (∀ a b : R, (∀ r, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) ∧
      ∀ k : ℕ, ∃ xs : List ι, xs.length = k ∧ (xs.map g).prod ∉ P := by
  obtain ⟨P, hs, hmax⟩ := maximal_survives g (by simpa only [survives, TwoSidedIdeal.mem_bot])
  refine ⟨P, ?_, hs⟩
  intro a b hab
  by_contra! hh
  let I := leftAnn P b
  let J := rightAnn P I
  have hi (x : R) : x ∈ I ↔ ∀ r, x * r * b ∈ P := TwoSidedIdeal.mem_mk' ..
  have hj (y : R) : y ∈ J ↔ ∀ x ∈ I, x * y ∈ P := TwoSidedIdeal.mem_mk' ..
  have hI : ¬survives g I := by
    intro h'
    exact hh.1 (hmax I (fun x hx => (hi _).mpr fun r =>
      P.mul_mem_right _ _ (P.mul_mem_right _ _ hx)) h' ((hi _).mpr hab))
  have hJ : ¬survives g J := by
    intro h'
    have hb : b ∈ J := (hj _).mpr fun x hx => by simpa using (hi x).mp hx 1
    exact hh.2 (hmax J (fun y hy => (hj _).mpr fun x _ => P.mul_mem_left _ _ hy) h' hb)
  unfold survives at hI hJ
  push Not at hI hJ
  obtain ⟨k, hk⟩ := hI
  obtain ⟨l, hl⟩ := hJ
  obtain ⟨xs, hlen, hxs⟩ := hs (k + l)
  have hv := (hj _).mp (hl (xs.drop k) (by simp [hlen])) _ (hk (xs.take k) (by simp [hlen]))
  apply hxs
  rwa [← List.prod_append, ← List.map_append, List.take_append_drop] at hv

end LieAlgebra.BoundedEngel.Internal
