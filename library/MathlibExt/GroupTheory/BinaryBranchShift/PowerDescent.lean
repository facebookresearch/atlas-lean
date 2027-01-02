/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.FixedCosets
import Mathlib.Tactic.Group

/-!
# Power descent inside an isolated subgroup

For a fourth-power identity on a 2-group, an isolated subgroup contains
every element that commutes with its image. It also contains each element
fixed by the square. In the commuting case the powers of a difference
factor, so the argument works without normality of the subgroup.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup

variable {A : Type} [Group A] {s : MulAut A} {B : Subgroup A} {x : A}

namespace Isolated

private lemma descend (h : Isolated s B) (hp : IsPGroup 2 A)
    (hm : ∀ k : ℕ, x ^ k * s (x ^ k) ∈ B) : x ∈ B := by
  obtain ⟨n, hn⟩ := hp x
  induction n generalizing x with
  | zero =>
    have : x = 1 := by simpa using hn
    exact this.symm ▸ B.one_mem
  | succ n ih =>
    rw [pow_succ', pow_mul] at hn
    have hh := ih (x := x ^ 2) (fun k => by rw [← pow_mul]; exact hm _) hn
    apply h.reflect
    have ht := B.mul_mem (B.inv_mem hh) (hm 1)
    rw [pow_one] at ht
    convert ht using 1
    group

/-- In a 2-group, a point fixed by the square belongs to any isolated subgroup. -/
theorem square (h : Isolated s B) (hp : IsPGroup 2 A) (hx : s (s x) = x) : x ∈ B := by
  apply h.reflect
  apply h.descend hp
  intro k
  have he : s (x⁻¹ * s x) = (x⁻¹ * s x)⁻¹ := by simp [hx]
  rw [map_pow, he, inv_pow, mul_inv_cancel]
  exact B.one_mem

private lemma rotated (h : Isolated s B) (hp : IsPGroup 2 A)
    (hx : s (s x) = x⁻¹) (hc : Commute x (s x)) : x ∈ B := by
  obtain ⟨n, hn⟩ := hp x
  induction n generalizing x with
  | zero =>
    have : x = 1 := by simpa using hn
    exact this.symm ▸ B.one_mem
  | succ n ih =>
    rw [pow_succ', pow_mul] at hn
    have hh := ih (x := x ^ 2) (by rw [map_pow, map_pow, hx, inv_pow])
      (by rw [map_pow]; exact (hc.pow_left _).pow_right _) hn
    apply h.reflect
    apply h.reflect
    rw [map_mul, map_inv, hx, mul_inv_rev, inv_inv, hc.inv_right.mul_mul_mul_comm,
      mul_inv_cancel, mul_one, ← pow_two, inv_pow, ← map_pow]
    exact B.inv_mem ((h.invariant _).mpr hh)

private lemma second_difference (h : Isolated s B) (hp : IsPGroup 2 A) (hs : Fourth s)
    (hc : Commute x (s x)) : x⁻¹ * s (s x) ∈ B := by
  have h1 : Commute (s x) (s (s x)) := hc.map s.toMonoidHom
  have h2 : Commute (s (s x)) (s (s (s x))) := h1.map s.toMonoidHom
  have h3 : Commute (s (s (s x))) (s (s (s (s x)))) := h2.map s.toMonoidHom
  rw [hs x] at h3
  apply h.rotated hp
  · simp [hs x]
  rw [map_mul, map_inv]
  exact (hc.inv_left.inv_right.mul_right h3.symm.inv_left).mul_left
    (h1.symm.inv_right.mul_right h2)

/-- A point commuting with its image under an automorphism of fourth
power one on a 2-group belongs to every isolated subgroup. -/
theorem commuting (h : Isolated s B) (hp : IsPGroup 2 A) (hs : Fourth s)
    (hc : Commute x (s x)) : x ∈ B := by
  apply h.reflect
  apply h.descend hp
  intro k
  rw [hc.inv_left.mul_pow, inv_pow, map_mul, map_inv, map_pow, map_pow, mul_assoc,
    ← mul_assoc (s x ^ k), mul_inv_cancel, one_mul, ← map_pow, ← map_pow]
  exact h.second_difference hp hs (by rw [map_pow]; exact (hc.pow_left _).pow_right _)

/-- Every isolated subgroup for an automorphism of fourth power one
on a finite-index subgroup of the binary group is the whole subgroup. -/
theorem binary {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {B : Subgroup H}
    (h : Isolated s B) (hs : Fourth s) : B = ⊤ := by
  have hp := torsion.to_subgroup H
  obtain ⟨n, hn⟩ := deep_dichotomy hs
  have hi : B.FiniteIndex := by
    apply relative_index _ n
    intro v hv x hx
    rcases hn v hv.ge with hc | he
    · exact h.commuting hp hs (hc _ hx _ hx)
    exact h.square hp (he _ hx)
  exact h.top hs hp

end Isolated

end MathlibExt.GroupTheory.BinaryBranchShift
