/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Minimisers of cyclically invariant strictly convex functions are constant

Let `f : (Fin n → ℝ) → ℝ` with `n > 0` be strictly convex on `S`, with `S` and `f` invariant under
the cyclic shift of coordinates. Then every minimiser of `f` on `S` has all coordinates equal: by strict
convexity the minimiser is unique, so it equals its own cyclic shift.

## Main results

* `StrictConvexOn.apply_eq_of_isMinOn_of_cyclic`
-/

@[expose] public section

namespace StrictConvexOn

/-- If `n > 0`, `f` is strictly convex on `S`, `S` and `f` are invariant under the cyclic shift and
`x⋆` minimises `f` on `S`, then `x⋆ i = x⋆ j` for all `i`, `j`. -/
theorem apply_eq_of_isMinOn_of_cyclic {n : ℕ} (hn : 0 < n) (S : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : StrictConvexOn ℝ S f)
    (hcycleS : ∀ x ∈ S, (fun i : Fin n => x ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) ∈ S)
    (hcyclef : ∀ x ∈ S, f (fun i : Fin n => x ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) = f x)
    (x_star : Fin n → ℝ) (hx_star : x_star ∈ S)
    (hmin : ∀ y ∈ S, f x_star ≤ f y) :
    ∀ i j : Fin n, x_star i = x_star j := by
  have huniq : ∀ y ∈ S, f y ≤ f x_star → y = x_star := by
    intro y hy hfy
    by_contra hne
    have half_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have half_sum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x_star ∈ S :=
      hf.1 hy hx_star half_nonneg half_nonneg half_sum
    have hlt := hf.2 hy hx_star hne half_pos half_pos half_sum
    have hmin_mid := hmin _ hmid
    simp only [smul_eq_mul] at hlt
    linarith
  have hshift : (fun i : Fin n => x_star ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) = x_star :=
    huniq _ (hcycleS x_star hx_star) (le_of_eq (hcyclef x_star hx_star))
  suffices h : ∀ k : ℕ, (hk : k < n) → x_star ⟨k, hk⟩ = x_star ⟨0, hn⟩ from
    fun i j => (h i.val i.isLt).trans (h j.val j.isLt).symm
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    have hm : m < n := by omega
    have key : x_star ⟨(m + 1) % n, Nat.mod_lt _ hn⟩ = x_star ⟨m, hm⟩ :=
      congr_fun hshift ⟨m, hm⟩
    have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hk
    have heq : (⟨(m + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨m + 1, hk⟩ :=
      Fin.ext hmod
    rw [heq] at key
    exact key.trans (ih hm)

end StrictConvexOn
