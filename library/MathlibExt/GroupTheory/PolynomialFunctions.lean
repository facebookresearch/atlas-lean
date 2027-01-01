/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel

/-!
# Integer-valued polynomial functions on groups

The difference of a function `g : G → ℤ` on a group `G` in the direction `h : G` is the function
`w ↦ g (w * h) - g w`. This file defines the `ℤ`-module `polyLT G d` of polynomial functions of
degree less than `d`, those whose `d`-fold differences all vanish.

## References

* A. Leibman, *Polynomial mappings of groups*, Israel J. Math. 129 (2002), 29–60.
-/

namespace MathlibExt.GroupTheory.PolynomialFunctions

variable {G G' : Type*} [Group G] [Group G']

/-- **Integer-valued polynomial functions on a group.** For a group $G$ and a natural number $d$,
this is the $\mathbb{Z}$-module of polynomial functions $g : G \to \mathbb{Z}$ of degree less than
$d$, a submodule of the module of all functions $G \to \mathbb{Z}$. It is defined by recursion on
$d$. Only the zero function has degree less than $0$. A function $g$ has degree less than $d + 1$
when, for every $h \in G$, its difference $w \mapsto g(wh) - g(w)$ has degree less than $d$. So $g$
has degree less than $d$ when all its $d$-fold differences vanish.

Source: A. Leibman, *Polynomial mappings of groups*, Israel J. Math. 129 (2002), 29–60, for
polynomial mappings between groups; the case of functions to the integers is formalized here. -/
@[expose] public def polyLT (G : Type*) [Group G] : ℕ → Submodule ℤ (G → ℤ)
  | 0 => ⊥
  | d + 1 =>
    { carrier := {g | ∀ h, (fun w => g (w * h) - g w) ∈ polyLT G d}
      zero_mem' := fun h => by
        have : (fun w => (0 : G → ℤ) (w * h) - (0 : G → ℤ) w) = 0 := by ext w; simp
        rw [this]; exact zero_mem _
      add_mem' := fun {a b} ha hb h => by
        have : (fun w => (a + b) (w * h) - (a + b) w) =
            (fun w => a (w * h) - a w) + fun w => b (w * h) - b w := by
          ext w; simp only [Pi.add_apply]; abel
        rw [this]; exact add_mem (ha h) (hb h)
      smul_mem' := fun c a ha h => by
        have : (fun w => (c • a) (w * h) - (c • a) w) = c • fun w => a (w * h) - a w := by
          ext w; simp only [Pi.smul_apply, smul_sub]
        rw [this]; exact Submodule.smul_mem _ c (ha h) }

/-- Only the zero function has degree less than `0`. -/
public theorem mem_polyLT_zero {g : G → ℤ} : g ∈ polyLT G 0 ↔ g = 0 := Submodule.mem_bot ℤ

/-- A function has degree less than `d + 1` exactly when all its differences have degree less than
`d`. -/
public theorem mem_polyLT_succ {d : ℕ} {g : G → ℤ} :
    g ∈ polyLT G (d + 1) ↔ ∀ h, (fun w => g (w * h) - g w) ∈ polyLT G d := Iff.rfl

private theorem polyLT_le_succ (d : ℕ) : polyLT G d ≤ polyLT G (d + 1) := by
  induction d with
  | zero =>
    intro g hg h
    rw [mem_polyLT_zero.mp hg, mem_polyLT_zero]
    ext w; simp
  | succ d ih => exact fun g hg h => ih (hg h)

/-- **Degree bounds of polynomial functions can be weakened.** Let $G$ be a group and let
$d \le e$ be natural numbers. Every polynomial function $g : G \to \mathbb{Z}$ of degree less than
$d$ has degree less than $e$: if all $d$-fold differences of $g$ vanish, so do all $e$-fold
differences. The difference in the direction $h \in G$ is $w \mapsto g(wh) - g(w)$. -/
public theorem polyLT_mono : Monotone (polyLT G) := monotone_nat_of_le_succ polyLT_le_succ

/-- **Polynomial functions pull back along homomorphisms.** Let $\varphi : G' \to G$ be a
homomorphism of groups, and let $g : G \to \mathbb{Z}$ be a polynomial function of degree less than
$d$: all its $d$-fold differences vanish, where the difference in the direction $h \in G$ is
$w \mapsto g(wh) - g(w)$. Then $g \circ \varphi : G' \to \mathbb{Z}$ is a polynomial function of
degree less than $d$ on $G'$. -/
public theorem comp_mem_polyLT (φ : G' →* G) {d : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G d) :
    g ∘ φ ∈ polyLT G' d := by
  induction d generalizing g with
  | zero => rw [mem_polyLT_zero.mp hg]; exact mem_polyLT_zero.mpr rfl
  | succ d ih =>
    intro h
    have : (fun w => (g ∘ φ) (w * h) - (g ∘ φ) w) = (fun w => g (w * φ h) - g w) ∘ φ := by
      ext w; simp
    rw [this]
    exact ih (hg (φ h))

end MathlibExt.GroupTheory.PolynomialFunctions
