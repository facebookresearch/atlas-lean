/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Cuts
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Logic.Equiv.List

/-!
# Systems of signed literal equations

The forward step packs a reduced assignment and all its evaluated sides. The return
step requires only literal equality and the prescribed weights. This distinction permits
a new choice of solution after each packing.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A B V W : Type}

/-- A system of equations between words of signed constants and signed variables. -/
abbrev Equations (A V : Type) := List (Side (A × Bool) V × Side (A × Bool) V)

namespace Equations

/-- The two sides of every equation, in order. -/
def sides (q : Equations A V) := q.flatMap fun e => [e.1, e.2]

/-- Apply the same transformation to both sides of every equation. -/
def change (q : Equations A V) (f : Side (A × Bool) V → Side (B × Bool) V) : Equations B V :=
  q.map (Prod.map f f)

/-- Number of explicit letters across both sides of all equations. -/
def explicit (q : Equations A V) := (stretches q.sides).flatten.length

/-- Number of occurrences of variables across both sides of all equations. -/
def occurrences (q : Equations A V) := slots q.sides.flatten

/-- Bounds on sides, variable occurrences, stretches and constants at a round boundary. -/
structure Fits (q : Equations A V) (n : ℕ) : Prop where
  sides_le : q.sides.length ≤ n
  vars_le : q.occurrences ≤ n
  stretches_le : (stretches q.sides).length ≤ 2 * n
  explicit_le : q.explicit ≤ 32 * n

/-- A literal solution equates the two evaluated lists of every equation. -/
def Solves (q : Equations A V) (z : V → Word A) : Prop :=
  ∀ e ∈ q, interpret id z e.1 = interpret id z e.2

/-- A strict witness of size at most `k` solves all equations literally. Its images have
length at most `k`, and its images and evaluated sides are reduced. -/
structure Strict (q : Equations A V) (z : V → Word A) (k : ℕ) : Prop where
  solves : q.Solves z
  size : ∀ v, (z v).length ≤ k
  reduced : ∀ v, FreeGroup.IsReduced (z v)
  sides_red : ∀ s ∈ q.sides, FreeGroup.IsReduced (interpret id z s)

/-- Existence of a literal solution with image lengths at most `k` and prescribed
weights `t`. No reducedness is required. -/
def Solution [AddCommMonoid W] (q : Equations A V) (wt : A → W) (t : V → W) (k : ℕ) :=
  ∃ z : V → Word A, q.Solves z ∧ (∀ i, (z i).length ≤ k) ∧ ∀ i, weight wt (z i) = t i

/-- Changing the equations maps the list of sides by the same function. -/
theorem sides_change (q : Equations A V) (f : Side (A × Bool) V → Side (B × Bool) V) :
    (q.change f).sides = q.sides.map f := by
  simp [sides, change, List.map_flatMap, List.flatMap_map]

private lemma both {q : Equations A V} {e} (he : e ∈ q) : e.1 ∈ q.sides ∧ e.2 ∈ q.sides :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- Transfer a solution back when every equality between evaluated transformed sides
implies the corresponding original equality. -/
theorem unchange {q : Equations A V} {f : Side (A × Bool) V → Side (B × Bool) V}
    {y : V → Word B} {z : V → Word A} (h : (q.change f).Solves y)
    (he : ∀ s ∈ q.sides, ∀ t ∈ q.sides, interpret id y (f s) = interpret id y (f t) →
      interpret id z s = interpret id z t) : q.Solves z := by
  intro e hm
  exact he _ (both hm).1 _ (both hm).2 (h _ (List.mem_map_of_mem hm))

/-- A strict witness transfers through a change of sides whose evaluations agree with
a reducedness-preserving word map. The new images must be reduced and bounded by `j`. -/
theorem Strict.transfer {q : Equations A V} {z : V → Word A} {k j : ℕ} (h : q.Strict z k)
    (f : Side (A × Bool) V → Side (B × Bool) V) (y : V → Word B) (g : Word A → Word B)
    (hg : ∀ u, FreeGroup.IsReduced u → FreeGroup.IsReduced (g u))
    (he : ∀ s, interpret id y (f s) = g (interpret id z s))
    (hlen : ∀ i, (y i).length ≤ j) (hr : ∀ i, FreeGroup.IsReduced (y i)) :
    (q.change f).Strict y j := by
  refine ⟨?_, hlen, hr, ?_⟩
  · intro a ha
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp ha
    change interpret id y (f e.1) = interpret id y (f e.2)
    rw [he, he, h.solves e hm]
  · rw [sides_change]
    intro s hs
    obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hs
    rw [he]
    exact hg _ (h.sides_red _ hm)

/-- An explicit stretch is a contiguous part of its evaluated side. Thus every explicit
stretch of a strict solution is reduced. -/
theorem Strict.stretch_red {q : Equations A V} {z : V → Word A} {k : ℕ} (h : q.Strict z k)
    {w : Word A} (hw : w ∈ stretches q.sides) : FreeGroup.IsReduced w := by
  obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hw
  obtain ⟨s, hs, hm⟩ := List.mem_flatten.mp ha
  cases a with
  | inr => contradiction
  | inl w' =>
    obtain rfl : w' = w := Option.some.inj he
    apply (h.sides_red s hs).infix
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hm
    rw [interpret, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
    exact List.infix_append _ _ _

/-- Transform explicit stretches after exposing the variable ends. -/
def step (q : Equations A V) (e : Ends A V) (g : List (Piece A (Index V)) → Word B) :=
  q.change (mapSide g ∘ e.pop)

/-- The sides of a step are obtained by exposing the ends and then mapping the stretches. -/
theorem sides_step (q : Equations A V) (e : Ends A V) (g : List (Piece A (Index V)) → Word B) :
    (q.step e g).sides = (q.sides.map e.pop).map (mapSide g) := by
  rw [step, sides_change, List.map_map]

variable [AddCommMonoid W]

private lemma weight_runs [DecidableEq A] [Inhabited A] (wt : A → W)
    {w : Word A} (hw : FreeGroup.IsReduced w) :
    weight (runWeight wt) ((runPacking A).pack w) = weight wt w := by
  have h := (runPacking A).unpack_word hw
  conv_rhs => rw [← h]
  rw [weight_flatMap wt (runWeight wt)]
  intro a
  exact weight_replicate wt _ _

private lemma weight_pairs (wt : A → W) (c : A → Bool) (key : Word A → ℕ) (w : Word A) :
    weight (pairWeight wt) (packPairs key c w) = weight wt w := by
  conv_rhs => rw [← decode_pairs key c w]
  rw [weight_flatMap wt (pairWeight wt)]
  rintro ⟨a, b⟩
  cases b
  · exact (congrArg (weight wt) (decodePair_neg (a, true))).trans (weight_invRev wt _)
  · rfl

/-- Size bound for restoring a run assignment on systems with side and variable budgets
`n` and at most `32 * n` explicit letters. -/
def runCost (n k : ℕ) := (40 * n * runBound (40 * n) + 1) * k + 2 * runBound (40 * n)

/-- Assume a nonempty alphabet, finitely many variables and weights in a commutative
additive monoid killed by two. For a system fitting budget `n`, a run step takes a strict
witness of size at most `k + 1` to one of size at most `k`. The side, occurrence and
stretch bounds remain valid, and at most `34 * n` explicit letters remain, with distinct
atoms at adjacent positions within each stretch. Any literal solution of size at most `j`
with the new weights lifts with the old weights and size at most `runCost n j`. -/
theorem run_step [Nonempty A] [Finite V]
    (wt : A → W) (two : ∀ w : W, 2 • w = 0)
    {q : Equations A V} {z : V → Word A} {n k : ℕ} (fit : q.Fits n) (h : q.Strict z (k + 1)) :
    ∃ (t : Equations (A × ℕ) V) (y : V → Word (A × ℕ)), t.Strict y k ∧
      t.sides.length ≤ n ∧ t.occurrences ≤ n ∧ (stretches t.sides).length ≤ 2 * n ∧
      t.explicit ≤ 34 * n ∧ (∀ w ∈ stretches t.sides, w.IsChain fun a b => a.1 ≠ b.1) ∧
      ∀ j, t.Solution (runWeight wt) (weight (runWeight wt) ∘ y) j →
        q.Solution wt (weight wt ∘ z) (runCost n j) := by
  classical
  let : Inhabited A := ⟨Classical.arbitrary A⟩
  obtain ⟨e, x, m, hx, pos, he, hex, hm, hr⟩ := popRuns z h.size h.reduced
  let t := q.step e (packRuns x)
  let y := (runPacking A).pack ∘ m
  have ht : t.Strict y k := by
    apply h.transfer _ _ (runPacking A).pack (fun _ => (runPacking A).reduced)
    · intro s
      exact (forwardRuns e x hx pos m hex hr s).trans (by rw [he])
    · exact fun i => ((runPacking A).length_pack _).trans (hm i)
    · exact fun i => (runPacking A).reduced (hr i)
  have hs : t.sides = _ := sides_step q e (packRuns x)
  obtain ⟨pieces, letters, number, vars⟩ := run_budget e x q.sides
  have slots' : slots q.sides.flatten ≤ n := fit.vars_le
  have size : (stretches (q.sides.map e.pop)).flatten.length ≤ 34 * n := by
    have h₀ : (stretches q.sides).flatten.length ≤ 32 * n := fit.explicit_le
    omega
  refine ⟨t, y, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hs, List.length_map] using fit.sides_le
  · rw [occurrences, hs]
    exact vars.trans slots'
  · rw [hs]
    have := fit.sides_le
    omega
  · rw [explicit, hs]
    exact letters.trans size
  · intro w hw
    rw [hs, (map_account _ _).2] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    -- Reducedness is needed before packing to exclude opposite neighbors.
    have hp : FreeGroup.IsReduced (u.flatMap (expand x)) := by
      obtain ⟨a, ha, ha'⟩ := List.mem_filterMap.mp hu
      obtain ⟨s, hs₀, hm'⟩ := List.mem_flatten.mp ha
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs₀
      cases a with
      | inr => contradiction
      | inl u' =>
        obtain rfl : u' = u := Option.some.inj ha'
        have hside := h.sides_red s hs'
        rw [← he, ← e.interpret_pop x hx] at hside
        apply hside.infix
        obtain ⟨l, r, hsplit⟩ := List.mem_iff_append.mp hm'
        rw [hsplit, interpret, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
        exact List.infix_append _ _ _
    rw [packRuns_expand _ _ (fun _ _ => pos _)]
    exact different_runs hp
  · rintro j ⟨z', hsol, hlen, hw⟩
    have hw' (i) : weight (runWeight wt) (z' i) = weight wt (m i) :=
      (hw i).trans (weight_runs wt (hr i))
    obtain ⟨z'', hl, hw'', back⟩ := restoreRuns wt two e x hx m q.sides
      (n := 40 * n) (by omega) z' hlen hw'
    exact ⟨z'', unchange hsol back, hl, fun i => (hw'' i).trans (by rw [he]; rfl)⟩

/-- Weight of a pair tag over the run alphabet. -/
def roundWeight (wt : A → W) : Word (A × ℕ) → W := pairWeight (runWeight wt)

/-- If every weight is available originally, it remains available after a round. -/
theorem roundWeight_surjective {wt : A → W} (h : Function.Surjective wt) :
    Function.Surjective (roundWeight wt) := by
  intro w
  obtain ⟨a, rfl⟩ := h w
  exact ⟨[((a, 1), true)], by
    simp [roundWeight, pairWeight, decodePair, weight, runWeight, one_nsmul]⟩

/-- A full run and pair step for a nonempty countable alphabet, finitely many variables
and weights in a commutative additive monoid killed by two. Given a strict witness of size
at most `k + 1` with system budget `n`, it yields one of size at most `k` with the same
budget. A literal solution of size at most `j` preserving the new weights lifts with size
at most `runCost n (2 * j + 2)` and preserves the original weights. -/
theorem round [Countable A] [Nonempty A] [Finite V] (wt : A → W) (two : ∀ w : W, 2 • w = 0)
    {q : Equations A V} {z : V → Word A} {n k : ℕ} (fit : q.Fits n) (h : q.Strict z (k + 1)) :
    ∃ (r : Equations (Word (A × ℕ)) V) (b : V → Word (Word (A × ℕ))), r.Strict b k ∧
      r.Fits n ∧ ∀ j, r.Solution (roundWeight wt) (weight (roundWeight wt) ∘ b) j →
        q.Solution wt (weight wt ∘ z) (runCost n (2 * j + 2)) := by
  obtain ⟨t, y, ht, hs, hv, hn, hl, hd, back⟩ := run_step wt two fit h
  obtain ⟨c, hc⟩ := pair_budget t.sides hd
  obtain ⟨key, hk⟩ := Countable.exists_injective_nat (Word (A × ℕ))
  obtain ⟨e, m, he, hex, hm, hr⟩ := popPairs c key hk y ht.size ht.reduced
  let r := t.step e (pairStretch key c)
  let b := packPairs key c ∘ m
  let p := pairPacking c key hk
  refine ⟨r, b, ?_, ?_, ?_⟩
  · apply ht.transfer _ _ p.pack (fun _ => p.reduced)
    · intro s
      exact (forwardPairs e c key hk m hex hr s).trans (by rw [he]; rfl)
    · exact fun i => (p.length_pack _).trans (hm i)
    · exact fun i => p.reduced (hr i)
  · have hr' : r.sides = _ := sides_step t e (pairStretch key c)
    obtain ⟨exp, num⟩ := hc e key
    have hv' : slots t.sides.flatten ≤ n := hv
    have hl' : (stretches t.sides).flatten.length ≤ 34 * n := hl
    constructor
    · simpa only [hr', List.length_map] using hs
    · rw [occurrences, hr']
      exact num.trans hv
    · rw [hr', (map_account _ _).2, List.length_map]
      have hpop := pop_stretches e t.sides
      omega
    · rw [explicit, hr']
      omega
  · rintro j ⟨b', hb, len, hw⟩
    apply back
    have hw' (i) : weight (roundWeight wt) (b' i) = weight (runWeight wt) (m i) :=
      (hw i).trans (weight_pairs _ _ _ _)
    obtain ⟨y', hy, hw'', up⟩ := restorePairs (runWeight wt) key c e m b' len hw'
    exact ⟨y', unchange hb (fun s _ u _ => up s u), hy, fun i => (hw'' i).trans (by rw [he]; rfl)⟩

end Equations

end MathlibExt.GroupTheory.WordCompression
