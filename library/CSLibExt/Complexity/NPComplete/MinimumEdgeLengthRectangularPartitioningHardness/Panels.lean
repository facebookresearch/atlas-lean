/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BitstringSpan.Number
import Mathlib.Logic.Equiv.Fin.Basic
public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Board

/-!
# Composing rectangular arrays of switches

Use an edge variable for each horizontal or vertical link. A boundary word reads the
variables on one side of an array in increasing coordinate order, low bit first. Joining
arrays identifies just their common word; no information about the interior is required.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid

open Core Cslib.Complexity.BitstringSpan

@[expose] public section

/-- A rectangular array of empty sites, small cores (`some false`) and large cores
(`some true`). Only coordinates below the two dimensions are used. -/
structure Panel where
  /-- Horizontal extent. -/
  w : ℕ
  /-- Vertical extent. -/
  h : ℕ
  /-- Site type at horizontal and vertical coordinates. -/
  site : ℕ → ℕ → Option Bool

/-- Boundary words on the west, north, east and south sides, low coordinates first. -/
structure Profile where
  /-- Incoming horizontal bits. -/
  l : ℕ
  /-- Incoming vertical bits. -/
  u : ℕ
  /-- Outgoing horizontal bits. -/
  r : ℕ
  /-- Outgoing vertical bits. -/
  d : ℕ
  deriving DecidableEq

/-- The local rule on four Boolean link values. An empty site carries no bits. -/
def fits (a : Option Bool) (l u r d : Bool) : Prop :=
  match a with
  | none => l = false ∧ u = false ∧ r = false ∧ d = false
  | some false => l.toNat + u.toNat + r.toNat + d.toNat = 1
  | some true => l = r ∧ u = d ∧ ¬(l ∧ u)

/-- `Cslib.Complexity.BitstringSpan.bitsVal` with the boundary width first. -/
abbrev word (m : ℕ) (f : ℕ → Bool) : ℕ := bitsVal f m

/-- The sum `a + 2 ^ m * b`, concatenating the words when `a` fits in `m` bits. -/
def join (m a b : ℕ) : ℕ := a + 2 ^ m * b

/-- Horizontal composition of profiles with left width `w`. -/
def Profile.right (w : ℕ) (a b : Profile) : Profile :=
  ⟨a.l, join w a.u b.u, b.r, join w a.d b.d⟩

/-- Vertical composition of profiles with top height `h`. -/
def Profile.below (h : ℕ) (a b : Profile) : Profile :=
  ⟨join h a.l b.l, a.u, join h a.r b.r, b.d⟩

/-- Swap horizontal and vertical coordinates in a profile. -/
def Profile.swap (a : Profile) : Profile := ⟨a.u, a.l, a.d, a.r⟩

/-- Place `B` to the right of `A`, using `A`'s height. -/
def Panel.right (A B : Panel) : Panel :=
  ⟨A.w + B.w, A.h, fun x y => if x < A.w then A.site x y else B.site (x - A.w) y⟩

/-- Transpose a panel. -/
def Panel.swap (A : Panel) : Panel := ⟨A.h, A.w, fun x y => A.site y x⟩

/-- Place `B` below `A`, using `A`'s width. -/
def Panel.below (A B : Panel) : Panel := (A.swap.right B.swap).swap

/-- Horizontal and vertical link variables satisfy the site rules throughout a panel. -/
def Panel.Valid (A : Panel) (H V : ℕ → ℕ → Bool) : Prop :=
  ∀ x < A.w, ∀ y < A.h, fits (A.site x y) (H x y) (V x y) (H (x + 1) y) (V x (y + 1))

/-- Read the four sides of a panel from its link variables. -/
def Panel.trace (A : Panel) (H V : ℕ → ℕ → Bool) : Profile :=
  ⟨word A.h (H 0), word A.w (fun x => V x 0), word A.h (H A.w), word A.w (fun x => V x A.h)⟩

/-- The specified boundary profile extends to a valid assignment of link variables. -/
def Panel.Admits (A : Panel) (p : Profile) : Prop :=
  ∃ H V, A.Valid H V ∧ A.trace H V = p

/-- Net of the occupied sites, with `some true` denoting a large core. -/
def Panel.net (A : Panel) : Net where
  sites := (Finset.range A.w ×ˢ Finset.range A.h).filter fun p => (A.site p.1 p.2).isSome
  large := fun p => (A.site p.1 p.2).getD false

/-- Every occupied site has an odd coordinate, and every large site has two odd coordinates. -/
def Panel.Staggered (A : Panel) : Prop :=
  ∀ x < A.w, ∀ y < A.h, ((A.site x y).isSome → x % 2 = 1 ∨ y % 2 = 1) ∧
    (A.site x y = some true → x % 2 = 1 ∧ y % 2 = 1)

/-- Membership in the net is bounded occupancy. -/
@[simp] theorem Panel.mem_sites {A : Panel} {p : Cell} :
    p ∈ A.net.sites ↔ p.1 < A.w ∧ p.2 < A.h ∧ (A.site p.1 p.2).isSome := by
  simp [net, and_assoc]

private theorem word_lt (m : ℕ) (f : ℕ → Bool) : word m f < 2 ^ m := bitsVal_lt f m

private theorem test_word {m i : ℕ} (f : ℕ → Bool) (hi : i < m) : (word m f).testBit i = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [word, bitsVal, Nat.mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitsVal_lt f m)]
    split
    · next h => exact ih h
    · next h =>
      obtain rfl : i = m := by omega
      rw [Nat.sub_self]
      cases f i <;> rfl

/-- Joining adjacent ranges of bits packs the full word. -/
theorem word_join (m n : ℕ) (f : ℕ → Bool) :
    word (m + n) f = join m (word m f) (word n (fun x => f (m + x))) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [join, add_comm (word m f), Nat.testBit_two_pow_mul_add _ (word_lt m f)]
  split
  · next hi => rw [test_word _ (by omega), test_word _ hi]
  · by_cases h : i < m + n
    · rw [test_word _ h, test_word _ (by omega), Nat.add_sub_of_le (by omega)]
    · rw [Nat.testBit_lt_two_pow ((word_lt _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow ((word_lt _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem word_eq {m : ℕ} {f g : ℕ → Bool} (h : ∀ i < m, f i = g i) :
    word m f = word m g := bitsVal_congr h

/-- The zero word means that all in-range links are off. -/
theorem word_zero {m : ℕ} {f : ℕ → Bool} : word m f = 0 ↔ ∀ i < m, f i = false := by
  constructor
  · intro h i hi
    rw [← test_word f hi, h, Nat.zero_testBit]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < m
    · rw [test_word _ hi, h i hi]
    exact Nat.testBit_lt_two_pow ((word_lt _ _).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- By `Nat.divModEquiv`, splitting at a known width is unique for bounded low words. -/
theorem join_inj {m a b c d : ℕ} (ha : a < 2 ^ m) (hc : c < 2 ^ m) :
    join m a b = join m c d ↔ a = c ∧ b = d := by
  simpa only [join, Nat.divModEquiv_symm_apply, Nat.add_comm, Nat.mul_comm, Prod.mk.injEq,
    Fin.mk.injEq, and_comm] using
    ((Nat.divModEquiv (2 ^ m)).symm.injective.eq_iff (a := (b, ⟨a, ha⟩)) (b := (d, ⟨c, hc⟩)))

/-- The four words of any admitted profile fit the lengths of the corresponding sides. -/
theorem Panel.Admits.bounds {A : Panel} {p : Profile} (h : A.Admits p) :
    p.l < 2 ^ A.h ∧ p.u < 2 ^ A.w ∧ p.r < 2 ^ A.h ∧ p.d < 2 ^ A.w := by
  obtain ⟨H, V, _, rfl⟩ := h
  exact ⟨word_lt _ _, word_lt _ _, word_lt _ _, word_lt _ _⟩

end

namespace Panel

variable {A B : Panel} {p : Profile}

private theorem swap_one (h : A.Admits p) : A.swap.Admits p.swap := by
  obtain ⟨H, V, hv, rfl⟩ := h
  refine ⟨fun x y => V y x, fun x y => H y x, ?_, rfl⟩
  intro x hx y hy
  have hs := hv y hy x hx
  change fits (A.site y x) _ _ _ _
  rcases he : A.site y x with _ | b
  · rw [he] at hs
    exact ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
  · rw [he] at hs
    cases b
    · simp only [fits] at hs ⊢
      omega
    · exact ⟨hs.2.1, hs.1, fun h => hs.2.2 h.symm⟩

private theorem split (hh : A.h = B.h) (h : (A.right B).Admits p) :
    ∃ a b, A.Admits a ∧ B.Admits b ∧ a.r = b.l ∧ Profile.right A.w a b = p := by
  obtain ⟨H, V, hv, rfl⟩ := h
  let H' := fun x => H (A.w + x)
  let V' := fun x => V (A.w + x)
  refine ⟨A.trace H V, B.trace H' V', ⟨H, V, ?_, rfl⟩, ⟨H', V', ?_, rfl⟩, ?_, ?_⟩
  · intro x hx y hy
    have ht := hv x (Nat.lt_add_right B.w hx) y hy
    simpa only [right, ite_eq_left hx] using ht
  · intro x hx y hy
    have ht := hv (A.w + x) (Nat.add_lt_add_left hx A.w) y (hh.symm ▸ hy)
    simpa [right, H', V', add_assoc] using ht
  · simp [trace, H', hh]
  · simp only [trace, Profile.right, right, H', V', hh, word_join]

private theorem concat (hh : A.h = B.h) {a b : Profile} (ha : A.Admits a) (hb : B.Admits b)
    (he : a.r = b.l) : (A.right B).Admits (Profile.right A.w a b) := by
  obtain ⟨H, V, h₁, rfl⟩ := ha
  obtain ⟨H', V', h₂, rfl⟩ := hb
  let F (x y : ℕ) := if x < A.w then H x y else H' (x - A.w) y
  let U (x y : ℕ) := if x < A.w then V x y else V' (x - A.w) y
  have hf {x y} (hx : x ≤ A.w) (hy : y < A.h) : F x y = H x y := by
    rcases hx.eq_or_lt with rfl | h
    · change word A.h (H _) = word B.h (H' 0) at he
      rw [← hh] at he
      simpa only [F, lt_self_iff_false, ↓reduceIte, Nat.sub_self, test_word _ hy] using
        (congrArg (fun m : ℕ => m.testBit y) he.symm)
    exact ite_eq_left h
  have hu (y) : word (A.w + B.w) (fun x => U x y) =
      join A.w (word A.w (fun x => V x y)) (word B.w (fun x => V' x y)) := by
    rw [word_join]
    congr 1
    · exact word_eq fun i hi => ite_eq_left hi
    · apply word_eq
      intro i _
      simp [U]
  refine ⟨F, U, ?_, ?_⟩
  · intro x hx y hy
    change x < A.w + B.w at hx
    change y < A.h at hy
    by_cases h : x < A.w
    · rw [hf h.le hy, hf h hy]
      simpa only [right, U, ite_eq_left h] using h₁ x h y hy
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      simpa [right, F, U, add_assoc] using h₂ z (by omega) y (by omega)
  · simp only [trace, right, Profile.right, hu, Profile.mk.injEq]
    refine ⟨word_eq (fun _ hy => hf (Nat.zero_le _) hy), trivial, ?_, ?_⟩
    · simp [F, hh]
    · rw [hh]

/-- For panels of equal height, horizontal concatenation admits exactly the profiles
obtained by matching the facing words of two admitted profiles. -/
public theorem admits_right (hh : A.h = B.h) : (A.right B).Admits p ↔
    ∃ a b, A.Admits a ∧ B.Admits b ∧ a.r = b.l ∧ Profile.right A.w a b = p := by
  refine ⟨split hh, ?_⟩
  rintro ⟨a, b, ha, hb, he, rfl⟩
  exact concat hh ha hb he

/-- For panels of equal width, vertical concatenation admits exactly the profiles
obtained by matching the facing words of two admitted profiles. -/
public theorem admits_below (hw : A.w = B.w) : (A.below B).Admits p ↔
    ∃ a b, A.Admits a ∧ B.Admits b ∧ a.d = b.u ∧ Profile.below A.h a b = p := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, he, h'⟩ := (admits_right (A := A.swap) (B := B.swap) hw).mp (swap_one h)
    exact ⟨a.swap, b.swap, swap_one ha, swap_one hb, he, congrArg Profile.swap h'⟩
  · rintro ⟨a, b, ha, hb, he, rfl⟩
    exact swap_one (concat (A := A.swap) (B := B.swap) hw (swap_one ha) (swap_one hb) he)

/-- Staggering excludes transverse neighbors of large sites. -/
public theorem Staggered.spaced (h : A.Staggered) : A.net.Spaced := by
  intro p hp q hq hx hy
  obtain ⟨px, py, po⟩ := mem_sites.mp hp
  obtain ⟨qx, qy, qo⟩ := mem_sites.mp hq
  have hp' := (h _ px _ py).1 po
  have hq' := (h _ qx _ qy).1 qo
  have small {o : Option Bool} (hn : o ≠ some true) : o.getD false = false := by
    rcases o with _ | b
    · rfl
    cases b <;> simp_all
  refine ⟨small (fun he => ?_), small (fun he => ?_)⟩
  · have := (h _ px _ py).2 he
    omega
  · have := (h _ qx _ qy).2 he
    omega

/-- Horizontal concatenation preserves staggering when the first width is even and heights
agree. -/
public theorem Staggered.right (ha : A.Staggered) (hb : B.Staggered) (hh : A.h = B.h)
    (hw : A.w % 2 = 0) : (A.right B).Staggered := by
  intro x hx y hy
  change x < A.w + B.w at hx
  change y < A.h at hy
  by_cases h : x < A.w
  · simpa only [Panel.right, ite_eq_left h] using ha x h y hy
  · have hs := hb (x - A.w) (by omega) y (by omega)
    simp only [Panel.right, ite_eq_right h]
    rw [show x % 2 = (x - A.w) % 2 by omega]
    exact hs

/-- Vertical concatenation preserves staggering when the first height is even and widths
agree. -/
public theorem Staggered.below (ha : A.Staggered) (hb : B.Staggered) (hw : A.w = B.w)
    (hh : A.h % 2 = 0) : (A.below B).Staggered := by
  have symm {C : Panel} (hc : C.Staggered) : C.swap.Staggered := by
    intro x hx y hy
    have s := hc y hy x hx
    exact ⟨fun h => (s.1 h).symm, fun h => (s.2 h).symm⟩
  exact symm ((symm ha).right (symm hb) hw hh)

private theorem decode {H V : ℕ → ℕ → Bool} (hv : A.Valid H V)
    (hz : A.trace H V = ⟨0, 0, 0, 0⟩) : ∃ f, A.net.Flow f := by
  let f (p : Cell) (v b : Bool) := if v then V p.1 (p.2 + b.toNat) else H (p.1 + b.toNat) p.2
  obtain ⟨hl, hu, hr, hd⟩ := Profile.mk.inj hz
  have active (x y : ℕ) (v b : Bool) (hx : x < A.w) (hy : y < A.h) (h : f (x, y) v b) :
      (x, y) ∈ A.net.sites := by
    refine mem_sites.mpr ⟨hx, hy, ?_⟩
    have he := hv x hx y hy
    change (A.site x y).isSome = true
    cases ha : A.site x y
    · rw [ha] at he
      obtain ⟨h₁, h₂, h₃, h₄⟩ := he
      cases v <;> cases b <;> simp [f, h₁, h₂, h₃, h₄] at h
    · rfl
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hs⟩ := mem_sites.mp hp
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have h := hv _ hx _ hy
    cases b <;> simpa [allowed, net, hb, weight, f, fits] using h
  · rintro ⟨x, y⟩ hp v h
    obtain ⟨hx, hy, _⟩ := mem_sites.mp hp
    change x < A.w at hx
    change y < A.h at hy
    cases v
    · change H (x + 1) y = true at h
      have ne : x + 1 ≠ A.w := fun e => by rw [e, word_zero.mp hr y hy] at h; contradiction
      exact active (x + 1) y false false (by omega) hy h
    · change V x (y + 1) = true at h
      have ne : y + 1 ≠ A.h := fun e => by rw [e, word_zero.mp hd x hx] at h; contradiction
      exact active x (y + 1) true false hx (by omega) h
  · rintro ⟨x, y⟩ hp v h
    obtain ⟨hx, hy, _⟩ := mem_sites.mp hp
    change x < A.w at hx
    change y < A.h at hy
    cases v
    · change H x y = true at h
      cases x
      · rw [word_zero.mp hl y hy] at h
        contradiction
      · exact ⟨_, active _ y false true (by omega) hy h, rfl⟩
    · change V x y = true at h
      cases y
      · rw [word_zero.mp hu x hx] at h
        contradiction
      · exact ⟨_, active x _ true true hx (by omega) h, rfl⟩
  · intro p _ v _
    cases v <;> rfl

private theorem encode {f : Cell → Ports} (hf : A.net.Flow f) : A.Admits ⟨0, 0, 0, 0⟩ := by
  let g (p : Cell) v b := if p ∈ A.net.sites then f p v b else false
  have in_link (p : Cell) (v : Bool) (h : g p v false) : ∃ q, step q v = p := by
    unfold g at h
    split at h
    · next hp =>
      obtain ⟨q, _, e⟩ := hf.input p hp v h
      exact ⟨q, e⟩
    · contradiction
  have pass (p : Cell) (v : Bool) : g (step p v) v false = g p v true := by
    by_cases hp : p ∈ A.net.sites
    · by_cases hq : step p v ∈ A.net.sites
      · simp only [g, ite_eq_left hp, ite_eq_left hq, hf.agree _ hp v hq]
      · simp only [g, ite_eq_left hp, ite_eq_right hq,
          Bool.eq_false_iff.mpr (fun h => hq (hf.out _ hp v h))]
    · simp only [g, ite_eq_right hp]
      split
      · next hq =>
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨q, hq', he⟩ := hf.input _ hq v h
        have : q = p := by cases v <;> simpa [step, Prod.ext_iff] using he
        exact hp (this ▸ hq')
      · rfl
  refine ⟨fun x y => g (x, y) false false, fun x y => g (x, y) true false, ?_, ?_⟩
  · intro x hx y hy
    change fits _ _ _ (g (step (x, y) false) false false) (g (step (x, y) true) true false)
    rw [pass, pass]
    cases ha : A.site x y with
    | none => simp [fits, g, ha]
    | some b =>
      have hp : (x, y) ∈ A.net.sites := mem_sites.mpr ⟨hx, hy, by simp [ha]⟩
      have h := hf.rule _ hp
      simp only [g, ite_eq_left hp]
      cases b <;> simpa [fits, net, ha, allowed, weight] using h
  · simp only [trace, Profile.mk.injEq, word_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i _ <;> apply Bool.eq_false_iff.mpr <;> intro h
    · obtain ⟨q, hq⟩ := in_link (0, i) false h
      simp [step] at hq
    · obtain ⟨q, hq⟩ := in_link (i, 0) true h
      simp [step] at hq
    · simp [g] at h
    · simp [g] at h

/-- A staggered panel admits the empty boundary precisely when its translated tiles
have a partition within the cut budget. The list must enumerate the board without duplicates. -/
public theorem feasible (hs : A.Staggered) {P : List Cell} (hp : P.toFinset = board A.net.tiles)
    (hn : P.Nodup) : MinimumEdgeLengthRectangularPartitioningFeasible (P, budget A.net.tiles) ↔
      A.Admits ⟨0, 0, 0, 0⟩ := by
  rw [hs.spaced.feasible hp hn]
  refine ⟨fun ⟨_, hf⟩ => encode hf, ?_⟩
  rintro ⟨_, _, hv, hz⟩
  exact decode hv hz

end Panel

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Grid
