/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Order.Filter.Extr
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# The maximum of finitely many polynomials attains its minimum on a disc

Let `v` be a valuation on a field, and let `p i` be finitely many polynomials that split into linear
factors, for instance any finitely many polynomials over an algebraically closed field. The function
sending `x` to the largest of the values `v (p i x)` attains its minimum on every nonempty disc
centred at `0`, open or closed (`Valuation.exists_isMinOn_sup_eval`). The field need not be
complete, and the values of `v` may lie in any linearly ordered commutative monoid with zero.
-/

public section

open Polynomial

variable {F Γ₀ ι : Type*} [Field F] [LinearOrderedCommMonoidWithZero Γ₀]

/-- **The maximum of finitely many polynomials attains its minimum on a disc.** Let `v` be a
valuation on a field, and let `S` be a set of values that contains `0` and, with a value, all
smaller ones. Let `p i`, for `i` in a finite set `s`, be polynomials that split into linear factors.
The function sending `x` to the largest of the values `v (p i x)`, or to `0` if `s` is empty,
attains its minimum on the disc `{x | v x ∈ S}`. -/
theorem Valuation.exists_isMinOn_sup_eval (v : Valuation F Γ₀) {S : Set Γ₀} (hS : IsLowerSet S)
    (h0 : (0 : Γ₀) ∈ S) {s : Finset ι} {p : ι → F[X]} (hp : ∀ i ∈ s, (p i).Splits) :
    ∃ y ∈ {x | v x ∈ S}, IsMinOn (fun x ↦ s.sup fun i ↦ v ((p i).eval x)) {x | v x ∈ S} y := by
  classical
  -- For `x` in the disc, the nearest among `0` and the roots of the nonzero `p i` lies in the disc
  -- and is not farther than `x` from any of these roots. So it suffices to minimize over them.
  let t := insert (0 : F) (s.biUnion fun i ↦ (p i).roots.toFinset)
  have h0t : (0 : F) ∈ t.filter fun a ↦ v a ∈ S := by simp [t, h0]
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (t.filter fun a ↦ v a ∈ S)
    (fun x ↦ s.sup fun i ↦ v ((p i).eval x)) ⟨0, h0t⟩
  refine ⟨y, (Finset.mem_filter.mp hy).2, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hle⟩ := Finset.exists_min_image t (fun a ↦ v (x - a))
    ⟨0, Finset.mem_insert_self ..⟩
  have hzx : v z ≤ v x := by
    have h := hle 0 (Finset.mem_insert_self ..)
    rw [sub_zero] at h
    simpa using v.map_sub_le le_rfl h
  refine (hmin z (Finset.mem_filter.mpr ⟨hz, hS hzx hx⟩)).trans (Finset.sup_mono_fun fun i hi ↦ ?_)
  rw [(hp i hi).eval_eq_prod_roots z, (hp i hi).eval_eq_prod_roots x, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_of_nonneg_left (Multiset.prod_map_le_prod_map _ _ fun a ha ↦ ?_) zero_le
  have h := hle a (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i, hi, Multiset.mem_toFinset.mpr ha⟩))
  simpa using v.map_sub_le (le_refl (v (x - a))) h
