/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Coordinates for the weighted plane

Keep the direction points but omit the line at infinity. A marked line singles
out an affine point at which to use a family of pairwise intersecting blocks.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

/-- Affine points in the plane of order eleven. -/
abbrev Aff := ZMod 11 × ZMod 11

/-- The eleven slopes and the vertical direction. -/
abbrev Dir := Option (ZMod 11)

/-- An affine point or a direction point. -/
abbrev Point := Aff ⊕ Dir

/-- A direction and an intercept. -/
abbrev Line := Dir × ZMod 11

/-- A line and an affine point, not necessarily incident. -/
abbrev Mark := Line × Aff

/-- The intercept of the line of direction `m` through `x`. -/
def intercept (m : Dir) (x : Aff) : ZMod 11 :=
  match m with
  | none => x.1
  | some a => x.2 - a * x.1

/-- The affine points with given direction and intercept, together with the direction point. -/
def line (l : Line) : Finset Point :=
  (univ.filter fun x ↦ intercept l.1 x = l.2).disjSum {l.1}

/-- Point weights are `P` for affine points and `Q` for directions. -/
def weight (P Q : ℕ) : Point → ℕ := Sum.elim (fun _ ↦ P) (fun _ ↦ Q)

/-- The number of labels is the point weight, except at the marked affine point
where it is `P - 12` with subtraction in the natural numbers. -/
def labels (P Q : ℕ) (k : Mark) (v : Point) : ℕ :=
  if v = Sum.inl k.2 then P - 12 else weight P Q v

/-- Two marks cross at a point when it is a marked point of either, or when their lines
have different directions (at affine points) or different intercepts (at direction points). -/
def crossing (k l : Mark) (v : Point) : Prop :=
  v = Sum.inl k.2 ∨ v = Sum.inl l.2 ∨
    (match v with
    | .inl _ => k.1.1 ≠ l.1.1
    | .inr _ => k.1.2 ≠ l.1.2)

/-- For every mark and point, each label specifies a finite set of natural numbers of
size equal to the point weight. All pairs of blocks at a point where the marks cross must
intersect. For a fixed mark and point, a set of size `s` hits at most `s` labels, or at most
`2s` at the marked point. -/
structure Blocks (P Q : ℕ) where
  block : (k : Mark) → (v : Point) → Fin (labels P Q k v) → Finset ℕ
  size : ∀ k v i, (block k v i).card = weight P Q v
  meet : ∀ k l v, crossing k l v → ∀ i j, (block k v i ∩ block l v j).Nonempty
  cost : ∀ k v (S : Finset ℕ),
    #{i | ¬Disjoint S (block k v i)} ≤ if v = Sum.inl k.2 then 2 * S.card else S.card

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
