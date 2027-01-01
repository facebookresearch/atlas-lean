/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Runs
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.GroupTheory.OrderOfElement

/-!
# Removing and restoring the ends of signed variables

A positive occurrence exposes a prefix and a suffix, each consisting of copies of one
letter. A negative occurrence uses the same indices in reverse order and flips the signs.
Adjacent explicit stretches are joined before packing. Restoration ignores the values of
variables whose middle was removed.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A B P V W : Type}

/-- A word of signed letters over the unsigned alphabet `A`. -/
abbrev Word (A : Type) := List (A × Bool)

/-- An equation side made of explicit stretches and signed variables. -/
abbrev Side (P V : Type) := List (List P ⊕ (V × Bool))

/-- The distinguished index `none` belongs to constants. Each other index names a variable
and the left (true) or right (false) end of its positive image. -/
abbrev Index (V : Type) := Option (V × Bool)

/-- Popping data for positive variable images. A missing tip means the corresponding end
is empty, and `keep` specifies whether to retain the variable between its two ends. -/
structure Ends (A V : Type) where
  tip : V → Bool → Option (A × Bool)
  keep : V → Bool

/-- The sum of unsigned weights of letters, counted with multiplicity. -/
def weight [AddCommMonoid W] (wt : A → W) (w : Word A) := (w.map fun a => wt a.1).sum

section Weight

variable [AddCommMonoid W] (wt : A → W)

/-- Concatenation adds the two weights by `List.sum_append`. -/
@[simp] theorem weight_append (u v : Word A) : weight wt (u ++ v) = weight wt u + weight wt v := by
  simp [weight]

/-- By `List.sum_replicate`, the weight of `k` copies is `k` times the unsigned weight. -/
@[simp] theorem weight_replicate (k : ℕ) (a : A × Bool) :
    weight wt (List.replicate k a) = k • wt a.1 := by
  simp [weight, List.sum_replicate]

/-- Unsigned weight in a commutative additive monoid is invariant under inverse reversal
by `List.sum_reverse`. -/
@[simp] theorem weight_invRev (u : Word A) : weight wt (FreeGroup.invRev u) = weight wt u := by
  simp [weight, FreeGroup.invRev, Function.comp_def]

/-- A letter substitution preserving each unsigned weight preserves the sum on any word. -/
theorem weight_flatMap (g : B → W) (d : B × Bool → Word A) (h : ∀ a, weight wt (d a) = g a.1)
    (u : Word B) : weight wt (u.flatMap d) = weight g u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons, weight_append, h, ih]
    simp [weight]

/-- A run tag has the weight of the indicated number of copies of its atom. -/
def runWeight (a : A × ℕ) := a.2 • wt a.1

end Weight

/-- By `List.sum_le_length_nsmul`, concatenating at most `k` output symbols per input
symbol costs at most `k` times the input length. -/
theorem length_subst (d : A → List B) {k : ℕ} (hd : ∀ a, (d a).length ≤ k) (u : List A) :
    (u.flatMap d).length ≤ k * u.length := by
  rw [List.length_flatMap, Nat.mul_comm]
  simpa using List.sum_le_length_nsmul (u.map fun a => (d a).length) k
    (fun _ h => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; exact hd a)

/-- Prepend an explicit stretch, joining it to an initial explicit stretch if present. -/
def attach (u : List P) : Side P V → Side P V
  | .inl v :: s => .inl (u ++ v) :: s
  | s => .inl u :: s

/-- Coalesce consecutive explicit stretches, including any empty ones. -/
def coalesce : Side P V → Side P V
  | [] => []
  | .inl u :: s => attach u (coalesce s)
  | .inr v :: s => .inr v :: coalesce s

/-- If explicit pieces expand by concatenation, joining adjacent stretches preserves evaluation. -/
lemma interpret_coalesce (d : P → Word A) (z : V → Word A) (s : Side P V) :
    interpret (fun w => w.flatMap d) z (coalesce s) =
      interpret (fun w => w.flatMap d) z s := by
  unfold interpret
  induction s with
  | nil => rfl
  | cons p s ih =>
    cases p with
    | inr v => rw [coalesce, List.flatMap_cons, ih]; rfl
    | inl u =>
      rw [coalesce, List.flatMap_cons, ← ih]
      cases coalesce s with
      | nil => rfl
      | cons a s => cases a <;> simp [attach, Sum.elim, List.append_assoc]

namespace Ends

variable (p : Ends A V)

/-- A popped end as at most one piece. The occurrence sign `b` affects only the letter. -/
def boundary (v : V) (i b : Bool) : List (Piece A (Index V)) :=
  (p.tip v i).toList.map fun a => ((a.1, if b then a.2 else !a.2), some (v, i))

/-- Expose the ends at a signed occurrence, omitting the middle when requested. -/
def emit (v : V × Bool) : Side (Piece A (Index V)) V :=
  .inl (p.boundary v.1 v.2 v.2) ::
    (if p.keep v.1 then [Sum.inr v] else []) ++ [.inl (p.boundary v.1 (!v.2) v.2)]

/-- Expose all ends of variables and join the resulting neighboring stretches.
Each original constant uses the common index `none`. -/
def pop (s : Side (A × Bool) V) : Side (Piece A (Index V)) V :=
  coalesce (s.flatMap (Sum.elim (fun w => [.inl (w.map fun a => (a, none))]) p.emit))

/-- Restore ends with multiplicities `x`, ignoring the given middles at deleted variables. -/
def wrap (x : Index V → ℕ) (z : V → Word A) (v : V) : Word A :=
  (p.boundary v true true).flatMap (expand x) ++
    (if p.keep v then z v else []) ++ (p.boundary v false true).flatMap (expand x)

/-- A negative occurrence inverts each popped end while retaining its length parameter. -/
lemma boundary_inv (x : Index V → ℕ) (v : V) (i : Bool) :
    (p.boundary v i false).flatMap (expand x) =
      FreeGroup.invRev ((p.boundary v i true).flatMap (expand x)) := by
  unfold boundary
  cases p.tip v i <;> simp [expand, FreeGroup.invRev]

private lemma interpret_emit (x : Index V → ℕ) (z : V → Word A) (v : V × Bool) :
    interpret (fun w => w.flatMap (expand x)) z (p.emit v) =
      if v.2 then p.wrap x z v.1 else FreeGroup.invRev (p.wrap x z v.1) := by
  obtain ⟨v, b⟩ := v
  cases b <;> cases h : p.keep v <;>
    simp [interpret, emit, Sum.elim, wrap, h, boundary_inv, FreeGroup.invRev_append,
      List.append_assoc]

/-- For any middle images and multiplicities with unit constant length, evaluating the
popped side agrees with evaluating the original side at the restored images. -/
theorem interpret_pop (x : Index V → ℕ) (hx : x none = 1) (z : V → Word A)
    (s : Side (A × Bool) V) :
    interpret (fun w => w.flatMap (expand x)) z (p.pop s) = interpret id (p.wrap x z) s := by
  rw [pop, interpret_coalesce]
  unfold interpret
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  rintro (w | v) _
  · simp [Sum.elim, List.flatMap_map, expand, hx]
  · exact p.interpret_emit x z v

/-- Restoring the two ends increases each length by at most twice the uniform bound on
the multiplicities, even if a middle has been discarded. -/
theorem length_wrap (x : Index V → ℕ) (z : V → Word A) {k : ℕ} (hx : ∀ i, x i ≤ k) (v : V) :
    (p.wrap x z v).length ≤ (z v).length + 2 * k := by
  have h (i : Bool) : ((p.boundary v i true).flatMap (expand x)).length ≤ k := by
    unfold boundary
    cases p.tip v i <;> simp [expand, hx]
  have := h true
  have := h false
  unfold wrap
  rw [List.length_append, List.length_append]
  split
  · omega
  · rw [List.length_nil]
    omega

/-- Changing multiplicities without changing any repeated atom weight and
keeping each middle weight fixed preserves the weights of the restored images. -/
theorem weight_wrap [AddCommMonoid W] (wt : A → W)
    {x y : Index V → ℕ} (hp : ∀ i a, y i • wt a = x i • wt a)
    {z z' : V → Word A} (hz : ∀ v, weight wt (z' v) = weight wt (z v)) (v : V) :
    weight wt (p.wrap y z' v) = weight wt (p.wrap x z v) := by
  have h (i : Bool) : weight wt ((p.boundary v i true).flatMap (expand y)) =
      weight wt ((p.boundary v i true).flatMap (expand x)) := by
    unfold boundary
    cases p.tip v i with
    | none => rfl
    | some a =>
      simp only [Option.toList_some, List.map_singleton, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, expand, weight_replicate]
      exact hp _ _
  unfold wrap
  simp only [weight_append, h]
  split <;> simp [hz]

end Ends

/-- Map the explicit stretches of an equation side, keeping its variables in place. -/
def mapSide (g : List P → List B) (s : Side P V) : Side B V := s.map (Sum.map g id)

/-- To interpret a side after transforming its stretches, interpret each transformed
stretch in place and use the same variable images. -/
theorem interpret_mapSide (g : List P → Word A) (z : V → Word A) (s : Side P V) :
    interpret id z (mapSide g s) = interpret g z s := by
  rw [interpret, mapSide, List.flatMap_map, interpret]
  apply List.flatMap_congr
  rintro (_ | _) _ <;> rfl

/-- The list of explicit stretches across a family of sides, counting repeated occurrences. -/
def stretches (ss : List (Side P V)) := ss.flatten.filterMap Sum.getLeft?

/-- For finitely many variables and an alphabet with decidable equality, restore any
bounded assignment of the prescribed middle weights after signed run compression.
The weights take values in a commutative additive monoid killed by two.
There must be at most `n` explicit pieces after exposing ends, with unit length at `none`.
The restored images have length at most `(n * runBound n + 1) * k + 2 * runBound n` for
input lengths at most `k`. They have the weights obtained by wrapping the original middles and solve
every literal equality among the given sides that held after compression. -/
theorem restoreRuns [DecidableEq A] [Finite V] [AddCommMonoid W]
    (wt : A → W) (two : ∀ w : W, 2 • w = 0) (p : Ends A V)
    (x : Index V → ℕ) (hx : x none = 1) (mid : V → Word A) (ss : List (Side (A × Bool) V))
    {n : ℕ} (hsize : (stretches (ss.map p.pop)).flatten.length ≤ n)
    (z : V → Word (A × ℕ)) {k : ℕ} (hz : ∀ v, (z v).length ≤ k)
    (hw : ∀ v, weight (runWeight wt) (z v) = weight wt (mid v)) :
    ∃ y : V → Word A, (∀ v, (y v).length ≤ (n * runBound n + 1) * k + 2 * runBound n) ∧
      (∀ v, weight wt (y v) = weight wt (p.wrap x mid v)) ∧
      ∀ s ∈ ss, ∀ t ∈ ss,
        interpret id z (mapSide (packRuns x) (p.pop s)) =
          interpret id z (mapSide (packRuns x) (p.pop t)) →
        interpret id y s = interpret id y t := by
  let : Zero (Index V) := ⟨none⟩
  obtain ⟨y, f, h₀, hy, hp, _, hf, hfp, _, h⟩ :=
    backwardRuns x hx (stretches (ss.map p.pop)) hsize
  let z' (v) := (z v).flatMap (decodeRun f)
  refine ⟨p.wrap y z', fun v => ?_, ?_, ?_⟩
  · have hd (a : (A × ℕ) × Bool) : (decodeRun f a).length ≤ n * runBound n + 1 := by
      rw [decodeRun, List.length_replicate]
      exact hf _
    refine (p.length_wrap y z' (fun i => (hy i).le) v).trans (Nat.add_le_add_right ?_ _)
    exact (length_subst _ hd _).trans (Nat.mul_le_mul_left _ (hz v))
  · apply p.weight_wrap wt (fun i a => nsmul_eq_nsmul_of_modEq (hp i) (two (wt a)))
    intro v
    refine (weight_flatMap wt (runWeight wt) (decodeRun f) ?_ (z v)).trans (hw v)
    intro a
    rw [decodeRun, weight_replicate]
    exact nsmul_eq_nsmul_of_modEq (hfp _) (two _)
  · have eq (s) (hs : s ∈ ss) :
        (interpret id z (mapSide (packRuns x) (p.pop s))).flatMap (decodeRun f) =
          interpret id (p.wrap y z') s := by
      rw [interpret_mapSide, ← p.interpret_pop y h₀]
      apply h
      intro w hm
      exact List.mem_filterMap.mpr ⟨.inl w, List.mem_flatten.mpr
        ⟨p.pop s, List.mem_map.mpr ⟨s, hs, rfl⟩, hm⟩, rfl⟩
    intro s hs t ht he
    rw [← eq s hs, ← eq t ht, he]

end MathlibExt.GroupTheory.WordCompression
