/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Lanes

/-!
# Strips of equally spaced lanes

A strip has the same kind of interface at every lane. Interior rows pass
colors vertically, possibly imposing further equalities among the colors.
Consequently any stack of such rows is covered by its exposed interfaces.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes

open Patch

@[expose] public section

/-- Horizontal span of `n` lanes. -/
def span (n : ℕ) : ℤ := width * n

/-- Columns of an open (`true`) or closed (`false`) end of a strip. -/
def columns (b : Bool) (n : ℕ) : List ℤ :=
  if b then (List.range n).map fun i => span i + 2 else []

/-- A covered strip of `n` lanes with ends of the indicated kinds. -/
structure Fits (p : Patch) (n : ℕ) (i o : Bool) : Prop extends p.Covered where
  /-- Common lateral span. -/
  wide : p.w = span n
  /-- The input columns. -/
  top : p.ins = columns i n
  /-- The output columns. -/
  bottom : p.outs = columns o n

/-- An interior strip that transmits colors vertically. -/
structure Regular (p : Patch) (n : ℕ) : Prop extends Fits p n true true where
  /-- Every link trace agrees at top and bottom. -/
  same : ∀ {x y}, p.Rel .link x y → y = x

/-- Concatenate `n` copies of a patch. -/
def copies (p : Patch) : ℕ → Patch
  | 0 => ⟨0, p.h, [], [], [], []⟩
  | n + 1 => p.beside (copies p n)

/-- One pair operation, preceded and followed by banks of straight wires. -/
def layer (j k : ℕ) (s : Option Bool) : Patch :=
  (copies straight j).beside ((pair s).beside (copies straight k))

end

variable {i o : Bool} {p q : Patch} {j k n : ℕ} {m : Mode} {x y : List Bool}

/-- Spans add under concatenation. -/
public theorem span_add (a b : ℕ) : span (a + b) = span a + span b := by
  simp [span, mul_add]

private theorem cols (b : Bool) (a n : ℕ) :
    columns b a ++ offset (span a) (columns b n) = columns b (a + n) := by
  cases b
  · simp [columns, offset]
  simp [columns, List.range_add, offset, Function.comp_def, span_add, add_assoc]

/-- Place covered strips with the same kinds of ends side by side at equal height. -/
public theorem Fits.beside (hp : Fits p j i o) (hq : Fits q k i o) (h : p.h = q.h) :
    Fits (p.beside q) (j + k) i o := by
  refine ⟨hp.toCovered.beside hq.toCovered h, ?_, ?_, ?_⟩ <;>
    simp only [Patch.beside, hp.wide, hq.wide, hp.top, hq.top, hp.bottom, hq.bottom,
      span_add, cols]

/-- Place interior strips side by side at equal height. -/
public theorem Regular.beside (hp : Regular p j) (hq : Regular q k) (h : p.h = q.h) :
    Regular (p.beside q) (j + k) := by
  refine ⟨hp.toFits.beside hq.toFits h, ?_⟩
  intro x y hr
  obtain ⟨_, _, _, _, rfl, rfl, hl, ht⟩ := (rel_beside hp.toValid hq.toValid h).mp hr
  rw [hp.same hl, hq.same ht]

/-- Stacking interior strips of the same width composes their word relations
by `Patch.rel_stack`. -/
public theorem Regular.rel (hp : Regular p n) (hq : Regular q n) :
    (p.stack q).Rel m x y ↔ ∃ u, p.Rel m x u ∧ q.Rel m u y :=
  rel_stack hp.toValid hq.toValid (hp.bottom.trans hq.top.symm)

/-- Interior strips of the same width stack to form another interior strip. -/
public theorem Regular.stack (hp : Regular p n) (hq : Regular q n) :
    Regular (p.stack q) n := by
  have hc := hp.toCovered.stack hq.toCovered (hp.wide.trans hq.wide.symm)
    (hp.bottom.trans hq.top.symm) (fun ha _ _ hx _ => (hp.same ha).symm ▸ hx)
  refine ⟨⟨hc, hp.wide, hp.top, hq.bottom⟩, ?_⟩
  intro x y h
  obtain ⟨u, hu, hv⟩ := (hp.rel hq).mp h
  exact (hq.same hv).trans (hp.same hu)

/-- Repeating a patch horizontally preserves its height, even for zero copies. -/
public theorem copies_height (p : Patch) (n : ℕ) : (copies p n).h = p.h := by
  cases n <;> rfl

/-- Repeat a single lane to get a strip with the same kinds of ends. -/
public theorem Fits.copies (hp : Fits p 1 i o) (n : ℕ) : Fits (copies p n) n i o := by
  induction n with
  | zero =>
    refine ⟨⟨?_, by simp [Lanes.copies]⟩, by simp [Lanes.copies, span],
      by simp [Lanes.copies, columns], by simp [Lanes.copies, columns]⟩
    constructor
    · exact ⟨le_rfl, hp.dims.2.1, rfl, hp.dims.2.2.2⟩
    all_goals simp [Lanes.copies, cells, addresses, line]
  | succ n ih =>
    simpa only [Lanes.copies, Nat.add_comm 1 n] using hp.beside ih (copies_height _ _).symm

/-- Zero copies transmit the empty word. -/
public theorem copies_zero (p : Patch) : (copies p 0).Rel m x y ↔ x = [] ∧ y = [] := by
  simp [Patch.Rel, Trace, bits, copies, eq_comm]

/-- Split a nonempty repeated strip at its first lane. -/
public theorem Fits.copies_rel (hp : Fits p 1 i o) (n : ℕ) :
    (Lanes.copies p (n + 1)).Rel m x y ↔
      ∃ a b c d, x = a ++ b ∧ y = c ++ d ∧ p.Rel m a c ∧ (Lanes.copies p n).Rel m b d :=
  rel_beside hp.toValid (hp.copies n).toValid (copies_height _ _).symm

/-- The straight lane fits a strip with both ends open. -/
public theorem straight_fits : Fits straight 1 true true :=
  ⟨straight_covered, straight_size.1, straight_size.2.2.1, straight_size.2.2.2⟩

/-- A bank of straight wires transmits exactly the words of the given length. -/
public theorem bank_rel (n : ℕ) :
    (copies straight n).Rel m x y ↔ x.length = n ∧ y = x := by
  induction n generalizing x y with
  | zero => rw [copies_zero]; simp; grind
  | succ n ih =>
    rw [straight_fits.copies_rel]
    simp only [straight_rel, ih]
    constructor
    · rintro ⟨a, b, c, d, rfl, rfl, ⟨u, rfl, rfl⟩, hb, rfl⟩
      simp [hb]
    · rintro ⟨hx, rfl⟩
      obtain ⟨a, b, rfl, hb⟩ := List.length_eq_succ_iff.mp hx
      exact ⟨[a], b, [a], b, rfl, rfl, ⟨a, rfl, rfl⟩, hb, rfl⟩

/-- A bank of straight wires is a regular strip. -/
public theorem bank (n : ℕ) : Regular (copies straight n) n :=
  ⟨straight_fits.copies n, fun h => ((bank_rel n).mp h).2⟩

private theorem pair_regular (s : Option Bool) : Regular (pair s) 2 := by
  have ⟨hw, _, hi, ho⟩ := pair_size s
  refine ⟨⟨pair_covered s, hw, hi, ho⟩, ?_⟩
  intro x y h
  obtain ⟨_, rfl, rfl⟩ := (link_pair s).mp h
  rfl

/-- An operation at positions `j` and `j + 1`, with `k` wires after it,
gives a regular strip on all `j + 2 + k` lanes. -/
public theorem layer_regular (j k : ℕ) (s : Option Bool) : Regular (layer j k s) (j + k + 2) := by
  have e : j + k + 2 = j + (2 + k) := by omega
  rw [e]
  exact (bank j).beside ((pair_regular s).beside (bank k)
    (by rw [copies_height, straight_size.2.1, (pair_size s).2.1]))
    (by simp only [beside, copies_height, straight_size.2.1, (pair_size s).2.1])

/-- Update the accumulator for a computation or pass its color through
a connectivity test. -/
@[expose] public def feed (m : Mode) (s : Option Bool) (a b : Bool) : Bool :=
  if m = .logic then a || hit s b else a

private theorem pair_rel (s : Option Bool) :
    (pair s).Rel m x y ↔ ∃ a b, x = [a, b] ∧ y = [b, feed m s a b] ∧ (m = .link → a = b) := by
  cases m
  · simpa [feed] using (logic_pair (x := x) (y := y) s)
  rw [link_pair]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a, a, rfl, rfl, fun _ => rfl⟩
  · rintro ⟨a, b, rfl, rfl, h⟩
    rw [h rfl]
    exact ⟨b, rfl, rfl⟩

/-- A layer changes only its two active positions. In connectivity mode
their colors must agree. -/
public theorem layer_rel (j k : ℕ) (s : Option Bool) :
    (layer j k s).Rel m x y ↔ ∃ u v a b, u.length = j ∧ v.length = k ∧
      x = u ++ a :: b :: v ∧ y = u ++ b :: feed m s a b :: v ∧ (m = .link → a = b) := by
  have h : (pair s).h = (copies straight k).h := by
    rw [copies_height, straight_size.2.1, (pair_size s).2.1]
  have h' : (copies straight j).h = ((pair s).beside (copies straight k)).h := by
    simp only [beside, copies_height, straight_size.2.1, (pair_size s).2.1]
  rw [layer, rel_beside (bank j).toValid (pair_covered s |>.beside (bank k).toCovered h).toValid h']
  simp only [rel_beside (pair_covered s).toValid (bank k).toValid h, bank_rel, pair_rel]
  constructor
  · rintro ⟨u, _, _, _, rfl, rfl, ⟨hu, rfl⟩, l, v, r, _, rfl, rfl, ⟨a, b, rfl, rfl, he⟩, hv, rfl⟩
    exact ⟨_, _, a, b, hu, hv, rfl, rfl, he⟩
  · rintro ⟨u, v, a, b, hu, hv, rfl, rfl, he⟩
    exact ⟨u, _, u, _, rfl, rfl, ⟨hu, rfl⟩,
      [a, b], v, [b, feed m s a b], v, rfl, rfl, ⟨a, b, rfl, rfl, he⟩, hv, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Lanes
