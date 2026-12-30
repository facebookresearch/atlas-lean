/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.BottomUp
import Mathlib.Data.Nat.Log

/-!
# Weighted bottom-up splaying

For positive integral node weights, the zipper returns the rotation count and a bound on the
change in the sum of subtree ranks.
-/

namespace Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis

open SplayTree (BottomUpFrame bottomUpSplayAux)

/-- The sum of node weights in an auxiliary subtree. -/
@[expose] public def mass (w : Nat → Nat) : BinaryTree Nat → Nat
  | .nil => 0
  | .node x l r => w x + mass w l + mass w r

/-- The sum of floor-logarithmic subtree ranks. -/
@[expose] public def pot (w : Nat → Nat) : BinaryTree Nat → Nat
  | .nil => 0
  | t@(.node _ l r) => (mass w t).log2 + pot w l + pot w r

/-- The floor-logarithmic rank is monotone in the subtree mass. -/
public theorem monoRank {s t : Nat} (h : s ≤ t) : s.log2 ≤ t.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

/-- If two positive masses fit in a subtree, at least one has smaller rank than the subtree. -/
public theorem splitRank {a b s : Nat} (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ s) :
    a.log2 < s.log2 ∨ b.log2 < s.log2 := by
  by_contra! h
  have h₁ := (Nat.le_log2 ha.ne').mp h.1
  have h₂ := (Nat.le_log2 hb.ne').mp h.2
  have h₃ := Nat.lt_log2_self (n := s)
  rw [Nat.pow_succ] at h₃
  omega

private theorem pairCharge {x p g p' g' : Nat} (hxp : x ≤ p) (hpg : p ≤ g)
    (hp' : p' ≤ g) (hg' : g' ≤ g) (h : x = g → p' < g ∨ g' < g) :
    2 + 3 * (p' + g') + 8 * x ≤ 3 * (x + p) + 8 * g := by
  by_cases he : x = g
  · rcases h he with h | h <;> omega
  · omega

/-- Rebuild a binary tree from its focus and nearest-parent-first zipper frames. -/
@[expose] public def plug (t : BinaryTree Nat) : List (BottomUpFrame Nat) → BinaryTree Nat
  | [] => t
  | .left p r :: path => plug (.node p t r) path
  | .right p l :: path => plug (.node p l t) path

private theorem plug_replace (w : Nat → Nat) (path : List (BottomUpFrame Nat))
    {a b : BinaryTree Nat} (h : mass w a = mass w b) :
    mass w (plug a path) = mass w (plug b path) ∧
    pot w (plug a path) + pot w b = pot w (plug b path) + pot w a := by
  induction path generalizing a b with
  | nil => exact ⟨h, Nat.add_comm ..⟩
  | cons f fs ih =>
    cases f with
    | left k r =>
      have eq : mass w (.node k a r) = mass w (.node k b r) := by simp [mass, h]
      obtain ⟨same, e⟩ := ih eq
      refine ⟨same, ?_⟩
      simp only [pot, eq] at e
      simp only [plug]; omega
    | right k l =>
      have eq : mass w (.node k l a) = mass w (.node k l b) := by simp [mass, h]
      obtain ⟨same, e⟩ := ih eq
      refine ⟨same, ?_⟩
      simp only [pot, eq] at e
      simp only [plug]; omega

private def wrap : BottomUpFrame Nat → BinaryTree Nat → BinaryTree Nat
  | .left p b, t => .node p t b
  | .right p b, t => .node p b t

private def pair (a b : BinaryTree Nat) : BottomUpFrame Nat → BottomUpFrame Nat →
    BinaryTree Nat × BinaryTree Nat
  | .left p c, .left g d => (a, .node p b (.node g c d))
  | .left p c, .right g d => (.node g d a, .node p b c)
  | .right p c, .left g d => (.node p c a, .node g b d)
  | .right p c, .right g d => (.node p (.node g d c) a, b)

private theorem massCharge {x p g p' g' : Nat} (hxp : x ≤ p) (hpg : p ≤ g)
    (hp' : p' ≤ g) (hg' : g' ≤ g) (hx : 0 < x) (h₁ : 0 < p') (h₂ : 0 < g')
    (sep : x + g' ≤ g ∨ p' + g' ≤ g) :
    2 + 3 * (p'.log2 + g'.log2) + 8 * x.log2 ≤ 3 * (x.log2 + p.log2) + 8 * g.log2 := by
  apply pairCharge (monoRank hxp) (monoRank hpg) (monoRank hp') (monoRank hg')
  intro he
  rcases sep with h | h
  · have := splitRank hx h₂ h
    omega
  · exact splitRank h₁ h₂ h

private def moved (a b : BinaryTree Nat) : BottomUpFrame Nat → BottomUpFrame Nat →
    BinaryTree Nat × BinaryTree Nat
  | .left p c, .left z d => (.node p b (.node z c d), .node z c d)
  | .left p c, .right z d => (.node p b c, .node z d a)
  | .right p c, .left z d => (.node p c a, .node z b d)
  | .right p c, .right z d => (.node p (.node z d c) a, .node z d c)

private theorem pair_local (w : Nat → Nat) (hw : ∀ i, 0 < w i) (x : Nat)
    (a b : BinaryTree Nat) (f g : BottomUpFrame Nat) :
    let t := BinaryTree.node x a b
    let u := wrap g (wrap f t)
    let v := BinaryTree.node x (pair a b f g).1 (pair a b f g).2
    mass w u = mass w v ∧ 2 + 3 * pot w v + 8 * (mass w t).log2 ≤
      3 * pot w u + 8 * (mass w v).log2 := by
  let X := BinaryTree.node x a b
  let P := wrap f X
  let G := wrap g P
  let P' := (moved a b f g).1
  let G' := (moved a b f g).2
  let V := BinaryTree.node x (pair a b f g).1 (pair a b f g).2
  have m : mass w V = mass w G := by
    cases f <;> cases g <;> dsimp [V, G, P, X, wrap, pair, mass] <;> omega
  have e : 2 + 3 * ((mass w P').log2 + (mass w G').log2) + 8 * (mass w X).log2 ≤
      3 * ((mass w X).log2 + (mass w P).log2) + 8 * (mass w G).log2 := by
    apply massCharge (g := mass w G)
    all_goals
      cases f <;> cases g <;> rename_i p c z d <;>
        dsimp [G, P, X, P', G', mass, wrap, moved] <;>
        have hx := hw x <;> have hp := hw p <;> have hg := hw z <;> omega
  change mass w G = mass w V ∧ _
  refine ⟨m.symm, ?_⟩
  change 2 + 3 * pot w V + 8 * (mass w X).log2 ≤ 3 * pot w G + 8 * (mass w V).log2
  cases f <;> cases g <;>
    dsimp only [V, G, P, X, P', G', pot, pair, moved, wrap] at e m ⊢ <;> rw [m] <;> omega

private def zig (a b : BinaryTree Nat) : BottomUpFrame Nat → BinaryTree Nat × BinaryTree Nat
  | .left p c => (a, .node p b c)
  | .right p c => (.node p c a, b)

private theorem zig_local (w : Nat → Nat) (x : Nat) (a b : BinaryTree Nat) (f : BottomUpFrame Nat) :
    let t := BinaryTree.node x a b
    let u := wrap f t
    let v := BinaryTree.node x (zig a b f).1 (zig a b f).2
    mass w u = mass w v ∧ 3 * pot w v + 8 * (mass w t).log2 ≤
      3 * pot w u + 8 * (mass w v).log2 := by
  let X := BinaryTree.node x a b
  let U := wrap f X
  let P' := match f with
    | .left p c => BinaryTree.node p b c
    | .right p c => BinaryTree.node p c a
  let V := BinaryTree.node x (zig a b f).1 (zig a b f).2
  have m : mass w V = mass w U := by cases f <;> dsimp [V, U, X, wrap, zig, mass] <;> omega
  have h₁ := monoRank (show mass w X ≤ mass w U by cases f <;> dsimp [U, wrap, mass] <;> omega)
  have h₂ := monoRank (show mass w P' ≤ mass w U by cases f <;> dsimp [P', U, X, wrap, mass] <;>
      omega)
  refine ⟨m.symm, ?_⟩
  change 3 * pot w V + 8 * (mass w X).log2 ≤ 3 * pot w U + 8 * (mass w V).log2
  cases f <;> dsimp only [V, U, X, P', pot, zig, wrap] at m h₁ h₂ ⊢ <;> rw [m] <;> omega

private theorem plug_cons (t : BinaryTree Nat) (f : BottomUpFrame Nat) (fs : List
    (BottomUpFrame Nat)) :
    plug t (f :: fs) = plug (wrap f t) fs := by cases f <;> rfl

private theorem aux_pair (x : Nat) (a b : BinaryTree Nat) (f g : BottomUpFrame Nat)
    (path : List (BottomUpFrame Nat)) : bottomUpSplayAux x a b (f :: g :: path) =
      let (l, r) := pair a b f g
      let (t, k) := bottomUpSplayAux x l r path
      (t, k + 2) := by cases f <;> cases g <;> rfl

private theorem aux_access (w : Nat → Nat) (hw : ∀ i, 0 < w i) (x : Nat)
    (a b : BinaryTree Nat) (path : List (BottomUpFrame Nat)) :
    let t := BinaryTree.node x a b
    let u := plug t path
    let (v, k) := bottomUpSplayAux x a b path
    mass w v = mass w u ∧ k + 3 * pot w v + 8 * (mass w t).log2 ≤
      1 + 3 * pot w u + 8 * (mass w u).log2 := by
  cases path with
  | nil => simp [plug, bottomUpSplayAux]
  | cons f path =>
    cases path with
    | nil =>
      have h := zig_local w x a b f
      cases f <;> dsimp [wrap, zig, plug, bottomUpSplayAux] at h ⊢ <;>
        obtain ⟨hm, hc⟩ := h <;> rw [hm] <;> omega
    | cons g path =>
      let t := BinaryTree.node x a b
      let u := wrap g (wrap f t)
      let c := pair a b f g
      let v := BinaryTree.node x c.1 c.2
      have h := pair_local w hw x a b f g
      change mass w u = mass w v ∧ 2 + 3 * pot w v + 8 * (mass w t).log2 ≤
        3 * pot w u + 8 * (mass w v).log2 at h
      have frame := plug_replace w path h.1
      have ih := aux_access w hw x c.1 c.2 path
      rw [aux_pair]; simp only [plug_cons]
      change mass w (bottomUpSplayAux x c.1 c.2 path).1 = mass w (plug u path) ∧
        (bottomUpSplayAux x c.1 c.2 path).2 + 2 + 3 * pot w (bottomUpSplayAux x c.1 c.2 path).1 +
        8 * (mass w t).log2 ≤ 1 + 3 * pot w (plug u path) + 8 * (mass w (plug u path)).log2
      change mass w (bottomUpSplayAux x c.1 c.2 path).1 = mass w (plug v path) ∧
        (bottomUpSplayAux x c.1 c.2 path).2 + 3 * pot w (bottomUpSplayAux x c.1 c.2 path).1 +
        8 * (mass w v).log2 ≤ 1 + 3 * pot w (plug v path) + 8 * (mass w (plug v path)).log2 at ih
      rw [frame.1]
      exact ⟨ih.1, by omega⟩
termination_by path.length

private theorem aux_rotations (x : Nat) (a b : BinaryTree Nat) (path : List (BottomUpFrame Nat)) :
    (bottomUpSplayAux x a b path).2 = path.length := by
  cases path with
  | nil => rfl
  | cons f path =>
    cases path with
    | nil => cases f <;> rfl
    | cons g fs => rw [aux_pair]; exact congrArg (· + 2) (aux_rotations x _ _ fs)
termination_by path.length

/-- Bottom-up splaying paired with its weighted access bound and exact rotation count. -/
public def rankedSplay (w : Nat → Nat) (hw : ∀ i, 0 < w i) (x : Nat)
    (a b : BinaryTree Nat) (fs : List (BottomUpFrame Nat)) :
    {r : BinaryTree Nat × Nat // r = bottomUpSplayAux x a b fs ∧
      mass w r.1 = mass w (plug (.node x a b) fs) ∧
      r.2 + 3 * pot w r.1 + 8 * (mass w (.node x a b)).log2 ≤
        1 + 3 * pot w (plug (.node x a b) fs) + 8 * (mass w (plug (.node x a b) fs)).log2 ∧
      r.2 = fs.length} :=
  ⟨bottomUpSplayAux x a b fs, rfl, (aux_access w hw x a b fs).1, (aux_access w hw x a b fs).2,
    aux_rotations x a b fs⟩

end Cslib.Algorithms.Lean.LinkCutTree.SplayForest.Analysis
