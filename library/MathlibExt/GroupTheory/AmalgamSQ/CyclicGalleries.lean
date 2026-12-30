/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Galleries
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Nat.Find

/-!
# Cyclic reduction of galleries

For an element preserving the component of a point, minimize the distance from a point
to its image. If the minimum is positive, the last label must differ from the image of
the first, except possibly for a single step. Otherwise rotating the first step to
the end shortens the path. In particular bounded lengths of galleries to powers leave
only the fixed point and single-step cases.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ.Turns

variable {G X I : Type*} [Group G] [MulAction G X] [MulAction G I] {F : Turns X I}

/-- Group elements carry steps to steps with the corresponding translated labels. -/
def Equivariant (F : Turns X I) (G : Type*) [Group G] [MulAction G X] [MulAction G I] : Prop :=
  ∀ g : G, ∀ ⦃x i y⦄, F.step x i y → F.step (g • x) (g • i) (g • y)

variable (e : F.Equivariant G) {x y : X} {i j : I} {n : ℕ}

include e

theorem Reach.smul (p : F.Reach x y n) (g : G) : F.Reach (g • x) (g • y) n := by
  obtain rfl | ⟨i, j, m, q, hm⟩ := p
  · exact Or.inl rfl
  · exact (q.map _ _ (MulAction.injective g) (e g)).reach.mono hm

/-- The subgroup preserving the connected component of a point. -/
def component (e : F.Equivariant G) (x : X) : Subgroup G where
  carrier := {g | ∃ n, F.Reach x (g • x) n}
  one_mem' := ⟨0, Or.inl (one_smul G x).symm⟩
  mul_mem' := by
    rintro a b ⟨n, p⟩ ⟨m, q⟩
    refine ⟨n + m, ?_⟩
    rw [mul_smul]
    exact p.trans (q.smul e a)
  inv_mem' := by
    rintro a ⟨n, p⟩
    exact ⟨n, by simpa using p.symm.smul e a⁻¹⟩

variable {g : G}

private theorem iterate (p : F.Gallery x i (g • x) j n) (hne : j ≠ g • i) (m : ℕ) :
    ∃ k, F.Gallery x i (g ^ (m + 1) • x) k (n * (m + 1)) := by
  induction m with
  | zero => simpa using (show ∃ k, F.Gallery x i (g • x) k n from ⟨_, p⟩)
  | succ m ih =>
    obtain ⟨k, q⟩ := ih
    refine ⟨g • k, ?_⟩
    rw [pow_succ' g (m + 1), mul_smul, Nat.mul_succ, Nat.add_comm (n * (m + 1))]
    exact p.append (q.map _ _ (MulAction.injective g) (e g)) hne

/-- In an equivariant system of turns, suppose `g` preserves a component and at
every point the lengths of galleries
from it to its images under positive powers of `g` are bounded. Then `g` fixes some
point, or sends a point across a single step whose label it fixes. -/
theorem fixed_or_step (h : g ∈ component e x)
    (hb : ∀ y : X, ∃ b : ℕ, ∀ (m : ℕ) ⦃i j n⦄, F.Gallery y i (g ^ (m + 1) • y) j n → n ≤ b) :
    (∃ y : X, g • y = y) ∨ ∃ (y : X) (i : I), F.step y i (g • y) ∧ g • i = i := by
  classical
  have hex : ∃ n, ∃ y, F.Reach y (g • y) n := by
    obtain ⟨n, p⟩ := h
    exact ⟨n, x, p⟩
  obtain ⟨y, he | ⟨i, j, n, p, hn⟩⟩ := Nat.find_spec hex
  · exact Or.inl ⟨y, he.symm⟩
  have hj : j = g • i := by
    by_contra ne
    obtain ⟨b, hbound⟩ := hb y
    obtain ⟨k, q⟩ := iterate e p ne b
    have := hbound b q
    have := Nat.mul_le_mul_right (b + 1) p.pos
    omega
  right
  generalize hgy : g • y = z at p
  cases p with
  | one a => exact ⟨_, _, hgy.symm ▸ a, hj.symm⟩
  | @cons _ u _ _ _ _ _ a _ q =>
    have ha := e g a
    rw [hgy, ← hj] at ha
    have hmin := Nat.find_min' hex ⟨u, (q.reverse.fold_first (F.flip ha)).symm⟩
    omega

end MathlibExt.GroupTheory.AmalgamSQ.Turns
