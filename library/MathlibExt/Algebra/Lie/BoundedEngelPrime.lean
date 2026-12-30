/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Order.Zorn
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

/-!
# Products of homogeneous elements modulo a prime ideal

A homogeneous stabilizer consists of the letters, even or odd, killing a given element
modulo the ideal. We enlarge it by using a last nonzero product on an orbit.
-/

namespace LieAlgebra.BoundedEngel.Internal

variable {R : Type} [Ring R]

private def killSet (P : TwoSidedIdeal R) (S : Set R) (b : R) : Set R :=
  {u | u ∈ S ∧ u * b ∈ P}

private theorem last_product (P : TwoSidedIdeal R) (S T : Set R)
    (hstep : ∀ u ∈ S, ∀ v ∈ T, ∃ w ∈ T, u * v - w ∈ P)
    (m : ℕ) (b : R) (hb : b ∈ T) (hb' : b ∉ P)
    (hm : ∀ xs : List R, xs.length = m → (∀ x ∈ xs, x ∈ S) → xs.prod * b ∈ P) :
    ∃ c ∈ T, c ∉ P ∧ ∀ u ∈ S, u * c ∈ P := by
  induction m generalizing b with
  | zero => exact (hb' (by simpa using hm [] rfl (by simp))).elim
  | succ m ih =>
    by_cases h : ∀ u ∈ S, u * b ∈ P
    · exact ⟨b, hb, hb', h⟩
    push Not at h
    obtain ⟨u, hu, hub⟩ := h
    obtain ⟨c, hc, he⟩ := hstep u hu b hb
    refine ih c hc (fun h => hub (by simpa using P.add_mem he h)) ?_
    intro xs hlen hxs
    have hz := hm (xs ++ [u]) (by simp [hlen])
      (List.forall_mem_append.mpr ⟨hxs, by simpa using hu⟩)
    rw [List.prod_append, List.prod_singleton, mul_assoc] at hz
    have hj := P.mul_mem_left xs.prod _ he
    rw [mul_sub] at hj
    simpa using P.sub_mem hz hj

private theorem maximal_killSet (P : TwoSidedIdeal R) (S : Set R) (m : ℕ)
    (h1 : (1 : R) ∉ P)
    (hm : ∀ b ∉ P, ∀ xs : List R, xs.length = m → (∀ x ∈ xs, x ∈ killSet P S b) →
      xs.prod ∈ P) :
    ∃ b ∉ P, ∀ c ∉ P, killSet P S b ⊆ killSet P S c → killSet P S c ⊆ killSet P S b := by
  let F : Set (Set R) := {A | ∃ b ∉ P, killSet P S b = A}
  have hub (C : Set (Set R)) (hC : C ⊆ F) (hchain : IsChain (· ≤ ·) C)
      (A : Set R) (hA : A ∈ C) : ∃ B ∈ F, ∀ D ∈ C, D ≤ B := by
    let U := {x | ∃ D ∈ C, x ∈ D}
    have common (xs : List R) (hx : ∀ x ∈ xs, x ∈ U) : ∃ D ∈ C, ∀ x ∈ xs, x ∈ D := by
      induction xs with
      | nil => exact ⟨A, hA, by simp⟩
      | cons x xs ih =>
        rw [List.forall_mem_cons] at hx
        obtain ⟨D, hd, hxd⟩ := hx.1
        obtain ⟨B, hb, hxb⟩ := ih hx.2
        obtain ⟨Z, hz, hd', hb'⟩ := hchain.directedOn D hd B hb
        exact ⟨Z, hz, List.forall_mem_cons.mpr ⟨hd' hxd, fun y hy => hb' (hxb y hy)⟩⟩
    have hU (xs : List R) (hlen : xs.length = m) (hx : ∀ x ∈ xs, x ∈ U) : xs.prod * 1 ∈ P := by
      obtain ⟨D, hd, hxd⟩ := common xs hx
      obtain ⟨b, hb, rfl⟩ := hC hd
      rw [mul_one]
      exact hm b hb xs hlen hxd
    obtain ⟨c, _, hc, hk⟩ := last_product P U Set.univ
      (fun u _ v _ => ⟨u * v, trivial, by rw [sub_self]; exact P.zero_mem⟩) m 1 trivial h1 hU
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    intro D hd x hx
    refine ⟨?_, hk x ⟨D, hd, hx⟩⟩
    obtain ⟨b, _, rfl⟩ := hC hd
    exact hx.1
  obtain ⟨_, _, ⟨b, hb, rfl⟩, hmax⟩ := zorn_le_nonempty₀ F hub _ ⟨1, h1, rfl⟩
  exact ⟨b, hb, fun c hc => hmax ⟨c, hc, rfl⟩⟩

private theorem all_kill (P : TwoSidedIdeal R) (S : Set R) (m : ℕ)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S ∨ x * y + y * x ∈ S)
    (hn : ∀ y ∈ S, ∃ k : ℕ, y ^ k = 0)
    (hm : ∀ b ∉ P, ∀ xs : List R, xs.length = m → (∀ x ∈ xs, x ∈ killSet P S b) →
      xs.prod ∈ P) (h1 : (1 : R) ∉ P) : ∃ b ∉ P, ∀ y ∈ S, y * b ∈ P := by
  obtain ⟨b, hb, hmax⟩ := maximal_killSet P S m h1 hm
  refine ⟨b, hb, ?_⟩
  intro x hx
  by_contra hxb
  have swap (u : R) (hu : u ∈ S) (y : R) (hy : y ∈ S) :
      ∃ z ∈ S, ∀ c, u * c ∈ P → u * (y * c) - z * c ∈ P := by
    rcases hc u hu y hy with h | h
    · refine ⟨_, h, fun c hc' => ?_⟩
      rw [sub_mul, mul_assoc, mul_assoc, sub_sub_cancel]
      exact P.mul_mem_left _ _ hc'
    · refine ⟨_, h, fun c hc' => ?_⟩
      rw [add_mul, mul_assoc, mul_assoc, sub_add_cancel_left]
      exact P.neg_mem (P.mul_mem_left _ _ hc')
  let T := {w | ∃ y ∈ S, y * b = w}
  have step : ∀ u ∈ killSet P S b, ∀ v ∈ T, ∃ w ∈ T, u * v - w ∈ P := by
    rintro u hu _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hs⟩ := swap u hu.1 y hy
    exact ⟨z * b, ⟨z, hz, rfl⟩, hs b hu.2⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyb, hk⟩ := last_product P (killSet P S b) T step m (x * b)
    ⟨x, hx, rfl⟩ hxb (fun xs hl hs => P.mul_mem_right _ _ (hm b hb xs hl hs))
  have persist (k : ℕ) : y ^ k * b ∉ P ∧ killSet P S b ⊆ killSet P S (y ^ k * b) := by
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      refine ⟨fun h => hyb (hmax _ ih.1 ih.2 (show y ∈ killSet P S (y ^ k * b) from
        ⟨hy, h⟩)).2, ?_⟩
      intro u hu
      obtain ⟨z, hz, hs⟩ := swap u hu.1 y hy
      have hzb : z ∈ killSet P S b := ⟨hz, by simpa using P.sub_mem (hk u hu) (hs b hu.2)⟩
      exact ⟨hu.1, by simpa using P.add_mem (hs _ (ih.2 hu).2) (ih.2 hzb).2⟩
  obtain ⟨k, hk⟩ := hn y hy
  exact (persist k).1 (by rw [hk, zero_mul]; exact P.zero_mem)

variable {K : Type} [Field K] [CharZero K] [Algebra K R]

/-- In a prime quotient, the stabilizer bound `m` kills all homogeneous words of length `m`. -/
public theorem prime_words (P : TwoSidedIdeal R)
    (hp : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) (E O : Submodule K R)
    (hee : ∀ x ∈ E, ∀ y ∈ E, x * y - y * x ∈ E)
    (heo : ∀ x ∈ E, ∀ y ∈ O, x * y - y * x ∈ O)
    (hoo : ∀ x ∈ O, ∀ y ∈ O, x * y + y * x ∈ E)
    (n m : ℕ) (hn : ∀ x ∈ E, x ^ n = 0)
    (hs : ∀ (b : R) (xs : List R), xs.length = m → (∀ x ∈ xs, x ∈ E ∨ x ∈ O) →
      (∀ x ∈ xs, x * b ∈ P) → ∀ a : R, xs.prod * a * b ∈ P)
    (xs : List R) (hlen : xs.length = m) (hxs : ∀ x ∈ xs, x ∈ E ∨ x ∈ O) : xs.prod ∈ P := by
  let S : Set R := {x | x ∈ E ∨ x ∈ O}
  by_cases h1 : (1 : R) ∈ P
  · simpa using P.mul_mem_left xs.prod _ h1
  have hc : ∀ x ∈ S, ∀ y ∈ S, x * y - y * x ∈ S ∨ x * y + y * x ∈ S := by
    rintro x (hxe | hxo) y (hye | hyo)
    · exact .inl (.inl (hee x hxe y hye))
    · exact .inl (.inr (heo x hxe y hyo))
    · exact .inl (.inr (by simpa using O.neg_mem (heo y hye x hxo)))
    · exact .inr (.inl (hoo x hxo y hyo))
  have hnil : ∀ y ∈ S, ∃ k : ℕ, y ^ k = 0 := by
    rintro y (hye | hyo)
    · exact ⟨n, hn y hye⟩
    have he := E.smul_mem (2 : K)⁻¹ (hoo y hyo y hyo)
    rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)] at he
    exact ⟨2 * n, by rw [pow_mul, pow_two, hn _ he]⟩
  have hm (b : R) (hb : b ∉ P) (zs : List R) (hz : zs.length = m)
      (hsz : ∀ z ∈ zs, z ∈ killSet P S b) : zs.prod ∈ P :=
    (hp _ _ (hs b zs hz (fun z h => (hsz z h).1) (fun z h => (hsz z h).2))).resolve_right hb
  obtain ⟨b, hb, h⟩ := all_kill P S m hc hnil hm h1
  exact hm b hb xs hlen fun x hx => ⟨hxs x hx, h x (hxs x hx)⟩

end LieAlgebra.BoundedEngel.Internal
