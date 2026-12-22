/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Certificate
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eight - element integer sets with more sums than differences

An eight - element integer set has more sums than differences exactly when it is a translate of a
nonzero integer multiple of Conway's set.

## References

* [P. V. Hegarty, *Some explicit constructions of sets with more sums than differences*
  (Theorem 1, §2)][hegarty2007explicit]
* [A. Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*
  (Theorem 1)][shettyShankar2024mptq]
-/

namespace MetaMathlibExt

open scoped Pointwise

private theorem cast_mstd_iff (A : Finset ℤ) :
    IsMSTDSet (A.image ((↑) : ℤ → ℝ)) ↔ (A - A).card < (A + A).card := by
  have hf : Function.Injective ((↑) : ℤ → ℝ) := Int.cast_injective
  have hs : (A - A).image ((↑) : ℤ → ℝ) = A.image ((↑) : ℤ → ℝ) - A.image ((↑) : ℤ → ℝ) :=
    Finset.image_image₂_distrib (fun x y => Int.cast_sub x y)
  have hp : (A + A).image ((↑) : ℤ → ℝ) = A.image ((↑) : ℤ → ℝ) + A.image ((↑) : ℤ → ℝ) :=
    Finset.image_image₂_distrib (fun x y => Int.cast_add x y)
  rw [IsMSTDSet, ← hs, ← hp, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf]

private theorem affine_mstd_iff (A : Finset ℤ) (a b : ℤ) (ha : a ≠ 0) :
    let B := A.image (fun s => a * s + b)
    (B - B).card < (B + B).card ↔ (A - A).card < (A + A).card := by
  intro B
  have add : (A + A).image (fun s => a * s + (b + b)) = B + B :=
    Finset.image_image₂_distrib (fun x y => by ring)
  have sub : (A - A).image (fun s => a * s) = B - B :=
    Finset.image_image₂_distrib (fun x y => by ring)
  have inj : Function.Injective (fun s : ℤ => a * s) := mul_right_injective₀ ha
  have inj' : Function.Injective (fun s : ℤ => a * s + (b + b)) :=
    (add_left_injective (b + b)).comp inj
  rw [← add, ← sub, Finset.card_image_of_injective _ inj, Finset.card_image_of_injective _ inj']

set_option maxRecDepth 8192 in
private theorem canonical_mstd (a b : ℤ) (ha : a ≠ 0) :
    IsMSTDSet ((({0, 2, 3, 4, 7, 11, 12, 14} : Finset ℤ).image
      (fun s => a * s + b)).image ((↑) : ℤ → ℝ)) := by
  rw [cast_mstd_iff]
  apply (affine_mstd_iff _ _ _ ha).2
  decide

-- Either set of six sum coincidences fixes all seven gaps up to a common factor.
private def shapeConditions (u : Fin 8 → ℤ) : Prop :=
  (u 0 + u 3 = u 1 + u 1 ∧ u 1 + u 3 = u 2 + u 2 ∧ u 0 + u 4 = u 2 + u 3 ∧
   u 0 + u 5 = u 3 + u 4 ∧ u 1 + u 6 = u 2 + u 5 ∧ u 0 + u 7 = u 1 + u 6) ∨
  (u 0 + u 4 = u 2 + u 3 ∧ u 1 + u 5 = u 2 + u 4 ∧ u 2 + u 5 = u 3 + u 3 ∧
   u 0 + u 6 = u 1 + u 4 ∧ u 1 + u 6 = u 2 + u 5 ∧ u 0 + u 7 = u 1 + u 6)

private theorem affine_of_shape {A : Finset ℤ} {hA : A.card = 8}
    (h : shapeConditions (A.orderEmbOfFin hA)) :
    ∃ a b : ℤ, a ≠ 0 ∧ A = ({0, 2, 3, 4, 7, 11, 12, 14} : Finset ℤ).image (fun s => a * s + b) := by
  let u := A.orderEmbOfFin hA
  have hl : u 1 < u 2 := u.strictMono (by decide : (1 : Fin 8) < 2)
  have he : A = {u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7} := by
    ext x
    constructor
    · intro hx
      rw [← Finset.image_orderEmbOfFin_univ A hA] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      fin_cases i <;> simp [u]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply Finset.orderEmbOfFin_mem
  change shapeConditions u at h
  rw [he]
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  · refine ⟨u 2 - u 1, u 0, by omega, ?_⟩
    ext x
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
    omega
  · refine ⟨u 1 - u 2, u 7, by omega, ?_⟩
    ext x
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
    omega

end MetaMathlibExt

namespace MetaMathlibExt.MSTDCardEight

private def holds (v : Nat → Prop) (m : Nat) : Prop := ∀ k, m.testBit k = true → v k

private def sat (v : Nat → Prop) (p n : Nat) : Prop := holds v p ∧ holds (fun k => ¬v k) n

private theorem holds_or {v : Nat → Prop} {a b : Nat} :
    holds v (a ||| b) ↔ holds v a ∧ holds v b := by
  simp only [holds, Nat.testBit_or, Bool.or_eq_true, or_imp, forall_and]

private theorem holds_single {v : Nat → Prop} {b : Nat} : holds v (1 <<< b) ↔ v b := by
  simp [holds, Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem without_eq_ldiff (a b : Nat) : without a b = Nat.ldiff a b := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [without, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_ldiff]
  cases a.testBit k <;> cases b.testBit k <;> rfl

private theorem holds_without {v : Nat → Prop} {a b : Nat} (h : holds v (without a b))
    (h' : holds v b) : holds v a := by
  intro k hk
  by_cases hbk : b.testBit k = true
  · exact h' k hbk
  · apply h k
    simp [without_eq_ldiff, Nat.testBit_ldiff, hk, hbk]

-- Bit k records vanishing of the k-th linear form on the seven strictly positive gaps.
private def zeroAt (d : Nat → ℤ) (k : Nat) : Prop := (∑ g ∈ Finset.range 7, coeff g k * d g) = 0

private theorem colour_ok : ∀ g < 7, (column g).pos &&& (column g).neg = 0 ∧
    (column g).zero &&& ((column g).pos ||| (column g).neg) = 0 := by
  decide +revert

private theorem zero_coeff {g t : Nat} (hg : g < 7) (hz : (column g).zero.testBit t = true) :
    coeff g t = 0 := by
  have h := congrArg (fun m : Nat => m.testBit t) (colour_ok g hg).2
  simp [Nat.testBit_and, Nat.testBit_or, hz] at h
  simp [coeff, h]

private theorem neg_coeff {g t : Nat} (hg : g < 7) (hn : (column g).neg.testBit t = true) :
    coeff g t = -1 := by
  have h := congrArg (fun m : Nat => m.testBit t) (colour_ok g hg).1
  simp [Nat.testBit_and, hn] at h
  simp [coeff, h, hn]

private theorem le_of_signMask {g t : Nat} (hg : g < 7) (z c : ℤ)
    (h : (signMask (column g) (z + c ≥ 0) (z ≥ 0) (z - c ≥ 0)).testBit t = true) :
    0 ≤ z + c * coeff g t := by
  simp only [signMask, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · split at h <;> simp_all [coeff]
  · split at h <;> simp_all [zero_coeff hg]
  · split at h <;> simp_all [neg_coeff hg]

private theorem eq_of_signMask {g t : Nat} (hg : g < 7) (z c : ℤ)
    (h : (signMask (column g) (z + c == 0) (z == 0) (z - c == 0)).testBit t = true) :
    z + c * coeff g t = 0 := by
  simp only [signMask, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · split at h <;> simp_all [coeff]
  · split at h <;> simp_all [zero_coeff hg]
  · split at h <;> simp_all [neg_coeff hg, sub_eq_add_neg]

private theorem colours_cover : ∀ g < 7, (column g).pos ||| (column g).zero ||| (column g).neg =
    2 ^ 126 - 1 := by decide +revert

private theorem eq_signMask_of {g t : Nat} (hg : g < 7) (ht : (2 ^ 126 - 1 : Nat).testBit t = true)
    (z c : ℤ) (he : z + c * coeff g t = 0) :
    (signMask (column g) (z + c == 0) (z == 0) (z - c == 0)).testBit t = true := by
  rw [← colours_cover g hg] at ht
  simp only [Nat.testBit_or, Bool.or_eq_true] at ht
  simp only [signMask, Nat.testBit_or, Bool.or_eq_true]
  rcases ht with (hp | hz) | hn
  · left; left
    simp only [coeff, hp, ↓reduceIte, mul_one] at he
    simp [he, hp]
  · left; right
    simp only [zero_coeff hg hz, mul_zero, add_zero] at he
    simp [he, hz]
  · right
    simp only [neg_coeff hg hn, mul_neg, mul_one, ← sub_eq_add_neg] at he
    simp [he, hn]

private def residual (w : Weight) (i j t g : Nat) : ℤ :=
  w.a * coeff g i + w.b * coeff g j + w.c * coeff g t

private theorem meet_eq_iff (i j t : Nat) (w : Weight) (gs : List Nat) (hs : ∀ g ∈ gs, g < 7) :
    (meetMasks i j w gs).1.testBit t = true ↔
      (2 ^ 126 - 1 : Nat).testBit t = true ∧ ∀ g ∈ gs, residual w i j t g = 0 := by
  induction gs with
  | nil => simp [meetMasks]
  | cons h l ih =>
    simp only [meetMasks, Nat.testBit_and, Bool.and_eq_true, List.forall_mem_cons]
    rw [ih (fun g hg => hs g (.tail _ hg))]
    have hh := hs h (.head _)
    constructor
    · rintro ⟨hr, ht, hl⟩
      exact ⟨ht, eq_of_signMask hh _ _ hr, hl⟩
    · rintro ⟨ht, h0, hl⟩
      exact ⟨eq_signMask_of hh ht _ _ h0, ht, hl⟩

private theorem meet_nonneg {i j t : Nat} {w : Weight} (gs : List Nat) (hs : ∀ g ∈ gs, g < 7)
    (h : (meetMasks i j w gs).2.testBit t = true) :
    (2 ^ 126 - 1 : Nat).testBit t = true ∧ ∀ g ∈ gs, 0 ≤ residual w i j t g := by
  induction gs with
  | nil => simpa [meetMasks] using h
  | cons x xs ih =>
    simp only [meetMasks, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨ht, hxs⟩ := ih (fun g hg => hs g (.tail _ hg)) h.2
    exact ⟨ht, List.forall_mem_cons.mpr ⟨le_of_signMask (hs x (.head _)) _ _ h.1, hxs⟩⟩

-- A linear combination with nonnegative coefficients on every gap can vanish only if all
-- coefficients vanish. One set of weights can certify many collision bits simultaneously.
private theorem weight_sound {i j : Nat} (d : Nat → ℤ) (hd : ∀ g < 7, 0 < d g)
    (hi : zeroAt d i) (hj : zeroAt d j) (w : Weight) :
    sat (zeroAt d) (weightMasks i j w).1 (weightMasks i j w).2 := by
  by_cases hc : w.c = 0
  · simp [weightMasks, hc, sat, holds]
  simp only [weightMasks, hc, ↓reduceIte]
  have rg : [0, 1, 2, 3, 4, 5, 6] = List.range 7 := rfl
  rw [rg]
  have hgs : ∀ g ∈ List.range 7, g < 7 := fun _ => List.mem_range.mp
  have factor (t : Nat) : ∑ g ∈ Finset.range 7, residual w i j t g * d g =
      w.c * ∑ g ∈ Finset.range 7, coeff g t * d g := by
    simp only [residual, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [zeroAt] at hi hj
    rw [hi, hj]; ring
  constructor
  · intro t ht
    have hh := ((meet_eq_iff i j t w _ hgs).mp ht).2
    apply (mul_eq_zero.mp (?_ : w.c * _ = 0)).resolve_left hc
    rw [← factor]
    exact Finset.sum_eq_zero fun g hg => by
      rw [hh g (List.mem_range.mpr (Finset.mem_range.mp hg)), zero_mul]
  · intro t ht h0
    have hboth : (meetMasks i j w (List.range 7)).2.testBit t = true ∧
        (meetMasks i j w (List.range 7)).1.testBit t = false := by
      simpa only [without_eq_ldiff, Nat.testBit_ldiff, Bool.and_eq_true,
        Bool.not_eq_true'] using ht
    obtain ⟨hb, hge⟩ := meet_nonneg _ hgs hboth.1
    have hall : ∀ g ∈ List.range 7, residual w i j t g = 0 := by
      have hsum := factor t
      rw [show (∑ g ∈ Finset.range 7, coeff g t * d g) = 0 from h0, mul_zero] at hsum
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun g (hg : g ∈ Finset.range 7) =>
        mul_nonneg (hge g (List.mem_range.mpr (Finset.mem_range.mp hg)))
          (hd g (Finset.mem_range.mp hg)).le)).mp hsum
      exact fun g hg =>
        (mul_eq_zero.mp (hz g (Finset.mem_range.mpr (List.mem_range.mp hg)))).resolve_right
        (hd g (List.mem_range.mp hg)).ne'
    have he := (meet_eq_iff i j t w _ hgs).mpr ⟨hb, hall⟩
    exact Bool.noConfusion (he.symm.trans hboth.2)

private theorem holds_subset {v : Nat → Prop} {p q : Nat} (he : p &&& q = p)
    (hq : holds v q) : holds v p := by
  intro k hk
  have h := congrArg (fun n : Nat => n.testBit k) he
  exact hq k (by simpa [Nat.testBit_and, hk] using h)

private theorem rule_sound {d : Nat → ℤ} (hd : ∀ g < 7, 0 < d g) {a y n : Nat}
    (r : Rule a y n) (h : holds (zeroAt d) a) : sat (zeroAt d) y n := by
  rw [← r.inputs, holds_or, holds_single, holds_single] at h
  have aux (ws : List Weight) :
      sat (zeroAt d) (ruleMasks r.i r.j ws).1 (ruleMasks r.i r.j ws).2 := by
    induction ws with
    | nil => simp [sat, holds, ruleMasks]
    | cons w ws ih =>
      have hw := weight_sound d hd h.1 h.2 w
      exact ⟨holds_or.mpr ⟨hw.1, ih.1⟩, holds_or.mpr ⟨hw.2, ih.2⟩⟩
  exact ⟨holds_subset r.equalities (aux _).1, holds_subset r.inequalities (aux _).2⟩

-- An inhabitant of `Cut p n` rules out a counterexample with all the bits of p true and
-- all the bits of n false. The empty pair imposes no constraints on the input set.
private theorem cut_sound {d : Nat → ℤ} (hd : ∀ g < 7, 0 < d g)
    (hmain : ¬ holds (zeroAt d) mainMask) (href : ¬ holds (zeroAt d) reflectedMask)
    (hcount : ∀ p n, cardinalityCut p n = true → ¬ sat (zeroAt d) p n) {p n : Nat}
    (proof : Cut p n) : ¬sat (zeroAt d) p n := by
  induction proof with
  | clash k => rintro ⟨h₁, h₂⟩; exact (holds_single.mp h₂) (holds_single.mp h₁)
  | conway => exact fun h => hmain h.1
  | reflected => exact fun h => href h.1
  | count p n h => exact hcount p n h
  | split k left right ih₁ ih₂ =>
    intro h
    have ⟨hp, hq⟩ := holds_or.mp h.1
    have ⟨hn, hm⟩ := holds_or.mp h.2
    by_cases hk : zeroAt d k
    · exact ih₁ ⟨holds_without hp (holds_single.mpr hk), hn⟩
    · exact ih₂ ⟨hq, holds_without hm (holds_single.mpr hk)⟩
  | infer rule tail ih =>
    intro h
    have ⟨hp, ha⟩ := holds_or.mp h.1
    have hr := rule_sound hd rule ha
    exact ih ⟨holds_without hp hr.1, holds_without h.2 hr.2⟩


-- Each row stores a pair i + 8*j followed by its comparisons with the subsequent rows.
-- Sum rows allow i = j; positive-difference rows require i < j.
private abbrev Rows := List (Nat × List Nat)

private def rowCoeff (sub : Bool) (r g : Nat) : ℤ :=
  let x : ℤ := if g < r % 8 then 1 else 0
  let y : ℤ := if g < r / 8 then 1 else 0
  if sub then y - x else x + y

private def val (d : Nat → ℤ) (sub : Bool) (r : Nat) : ℤ :=
  ∑ g ∈ Finset.range 7, rowCoeff sub r g * d g

private def cmpBit (c : Nat) : Nat := if c < 2 then 0 else 1 <<< ((c - 2) / 2)

-- Codes 0 and 1 certify a fixed strict sign. Codes 2 + 2*e and 3 + 2*e identify the
-- row difference with collision form e or its negative, respectively.
private def cmpOk (sub : Bool) (r s c : Nat) : Bool :=
  let f g := rowCoeff sub r g - rowCoeff sub s g
  let gs := List.range 7
  if c < 2 then
    let f' g := if c = 0 then f g else -f g
    gs.all (fun g => f' g ≥ 0) && gs.any (fun g => f' g > 0)
  else
    let e := (c - 2) / 2
    gs.all fun g => f g == (if c % 2 = 0 then coeff g e else -coeff g e)

private def lineOk (sub : Bool) (r : Nat) : List Nat → Rows → Bool
  | [], [] => true
  | c::cs, (s, _)::ss => cmpOk sub r s c && lineOk sub r cs ss
  | _, _ => false

private def rowsOk (sub : Bool) : Rows → Bool
  | [] => true
  | (r, cs)::ss => lineOk sub r cs ss && rowsOk sub ss

private def bits : List Nat → Nat
  | [] => 0
  | c::cs => cmpBit c ||| bits cs

private def prior (rs : Rows) := rs.map (fun p => bits p.2)

private def sumRows : Rows :=
  [(63, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0, 0]),
   (62, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0, 0, 0]),
   (54, [253, 0, 0, 251, 0, 0, 0, 243, 0, 0, 0, 0, 223, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 113,
         0, 0, 0, 0, 0, 0, 0]),
   (61, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
         0, 0]),
   (53, [0, 249, 0, 0, 0, 241, 0, 0, 0, 0, 221, 0, 0, 0, 0, 0, 181, 0, 0, 0, 0, 0, 0, 111, 0, 0,
         0, 0, 0, 0, 0]),
   (45, [247, 245, 0, 0, 239, 237, 0, 0, 0, 219, 217, 0, 0, 0, 0, 179, 177, 0, 0, 0, 0, 0, 109,
         107, 0, 0, 0, 0, 0, 0]),
   (60, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (52, [0, 0, 235, 0, 0, 0, 0, 215, 0, 0, 0, 0, 0, 175, 0, 0, 0, 0, 0, 0, 105, 0, 0, 0, 0, 0, 0,
         0]),
   (44, [0, 233, 231, 0, 0, 0, 213, 211, 0, 0, 0, 0, 173, 171, 0, 0, 0, 0, 0, 103, 101, 0, 0, 0,
         0, 0, 0]),
   (36, [229, 227, 225, 0, 0, 209, 207, 205, 0, 0, 0, 169, 167, 165, 0, 0, 0, 0, 99, 97, 95, 0, 0,
         0, 0, 0]),
   (59, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (51, [0, 0, 0, 203, 0, 0, 0, 0, 0, 163, 0, 0, 0, 0, 0, 0, 93, 0, 0, 0, 0, 0, 0, 0]),
   (43, [0, 0, 201, 199, 0, 0, 0, 0, 161, 159, 0, 0, 0, 0, 0, 91, 89, 0, 0, 0, 0, 0, 0]),
   (35, [0, 197, 195, 193, 0, 0, 0, 157, 155, 153, 0, 0, 0, 0, 87, 85, 83, 0, 0, 0, 0, 0]),
   (27, [191, 189, 187, 185, 0, 0, 151, 149, 147, 145, 0, 0, 0, 81, 79, 77, 75, 0, 0, 0, 0]),
   (58, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (50, [0, 0, 0, 0, 143, 0, 0, 0, 0, 0, 0, 73, 0, 0, 0, 0, 0, 0, 0]),
   (42, [0, 0, 0, 141, 139, 0, 0, 0, 0, 0, 71, 69, 0, 0, 0, 0, 0, 0]),
   (34, [0, 0, 137, 135, 133, 0, 0, 0, 0, 67, 65, 63, 0, 0, 0, 0, 0]),
   (26, [0, 131, 129, 127, 125, 0, 0, 0, 61, 59, 57, 55, 0, 0, 0, 0]),
   (18, [123, 121, 119, 117, 115, 0, 0, 53, 51, 49, 47, 45, 0, 0, 0]),
   (57, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (49, [0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0]),
   (41, [0, 0, 0, 0, 41, 39, 0, 0, 0, 0, 0, 0]),
   (33, [0, 0, 0, 37, 35, 33, 0, 0, 0, 0, 0]),
   (25, [0, 0, 31, 29, 27, 25, 0, 0, 0, 0]),
   (17, [0, 23, 21, 19, 17, 15, 0, 0, 0]),
   (9, [13, 11, 9, 7, 5, 3, 0, 0]),
   (56, [0, 0, 0, 0, 0, 0, 0]),
   (48, [0, 0, 0, 0, 0, 0]),
   (40, [0, 0, 0, 0, 0]),
   (32, [0, 0, 0, 0]),
   (24, [0, 0, 0]),
   (16, [0, 0]),
   (8, [0]),
   (0, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Check all pairwise comparisons of the 36 sum labels on seven gap coordinates.
private theorem sumRows_ok : rowsOk false sumRows = true := by decide +kernel

private theorem sumRows_prior : prior sumRows = sumPrior.reverse := by decide +kernel

private def diffRows : Rows :=
  [(62, [1, 252, 1, 250, 248, 1, 242, 240, 234, 1, 222, 220, 214, 202, 1, 182, 180, 174, 162, 142,
         1, 112, 110, 104, 92, 72, 42]),
   (61, [0, 1, 248, 246, 1, 240, 238, 232, 1, 220, 218, 212, 200, 1, 180, 178, 172, 160, 140, 1,
         110, 108, 102, 90, 70, 40]),
   (53, [1, 1, 244, 1, 1, 236, 230, 1, 1, 216, 210, 198, 1, 1, 176, 170, 158, 138, 1, 1, 106, 100,
         88, 68, 38]),
   (60, [0, 0, 1, 234, 232, 228, 1, 214, 212, 208, 196, 1, 174, 172, 168, 156, 136, 1, 104, 102,
         98, 86, 66, 36]),
   (52, [0, 1, 1, 230, 226, 1, 1, 210, 206, 194, 1, 1, 170, 166, 154, 134, 1, 1, 100, 96, 84, 64,
         34]),
   (44, [1, 1, 1, 224, 1, 1, 1, 204, 192, 1, 1, 1, 164, 152, 132, 1, 1, 1, 94, 82, 62, 32]),
   (59, [0, 0, 0, 1, 202, 200, 196, 190, 1, 162, 160, 156, 150, 130, 1, 92, 90, 86, 80, 60, 30]),
   (51, [0, 0, 1, 1, 198, 194, 188, 1, 1, 158, 154, 148, 128, 1, 1, 88, 84, 78, 58, 28]),
   (43, [0, 1, 1, 1, 192, 186, 1, 1, 1, 152, 146, 126, 1, 1, 1, 82, 76, 56, 26]),
   (35, [1, 1, 1, 1, 184, 1, 1, 1, 1, 144, 124, 1, 1, 1, 1, 74, 54, 24]),
   (58, [0, 0, 0, 0, 1, 142, 140, 136, 130, 122, 1, 72, 70, 66, 60, 52, 22]),
   (50, [0, 0, 0, 1, 1, 138, 134, 128, 120, 1, 1, 68, 64, 58, 50, 20]),
   (42, [0, 0, 1, 1, 1, 132, 126, 118, 1, 1, 1, 62, 56, 48, 18]),
   (34, [0, 1, 1, 1, 1, 124, 116, 1, 1, 1, 1, 54, 46, 16]),
   (26, [1, 1, 1, 1, 1, 114, 1, 1, 1, 1, 1, 44, 14]),
   (57, [0, 0, 0, 0, 0, 1, 42, 40, 36, 30, 22, 12]),
   (49, [0, 0, 0, 0, 1, 1, 38, 34, 28, 20, 10]),
   (41, [0, 0, 0, 1, 1, 1, 32, 26, 18, 8]),
   (33, [0, 0, 1, 1, 1, 1, 24, 16, 6]),
   (25, [0, 1, 1, 1, 1, 1, 14, 4]),
   (17, [1, 1, 1, 1, 1, 1, 2]),
   (56, [0, 0, 0, 0, 0, 0]),
   (48, [0, 0, 0, 0, 0]),
   (40, [0, 0, 0, 0]),
   (32, [0, 0, 0]),
   (24, [0, 0]),
   (16, [0]),
   (8, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Check all pairwise comparisons of the 28 positive differences on seven gap coordinates.
private theorem diffRows_ok : rowsOk true diffRows = true := by decide +kernel

private theorem diffRows_prior : prior diffRows = diffPrior.reverse := by decide +kernel

private theorem cmp_sound {d : Nat → ℤ} (hd : ∀ g < 7, 0 < d g) {sub : Bool} {r s c : Nat}
    (h : cmpOk sub r s c = true) :
    val d sub r = val d sub s ↔ ∃ t, (cmpBit c).testBit t = true ∧ zeroAt d t := by
  let f (g : Nat) := rowCoeff sub r g - rowCoeff sub s g
  have diff : val d sub r - val d sub s = ∑ g ∈ Finset.range 7, f g * d g := by
    simp [val, f, sub_mul, Finset.sum_sub_distrib]
  by_cases hc : c < 2
  · simp only [cmpBit, hc, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_and,
      exists_false, iff_false]
    let f' (g : Nat) := if c = 0 then f g else -f g
    change (if c < 2 then (List.range 7).all (fun g => decide (0 ≤ f' g)) &&
      (List.range 7).any (fun g => decide (0 < f' g)) else _) = true at h
    simp only [hc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.mem_range] at h
    obtain ⟨hn, k, hk, hp⟩ := h
    have hs : 0 < ∑ g ∈ Finset.range 7, f' g * d g :=
      Finset.sum_pos' (fun i hi => mul_nonneg (hn i (Finset.mem_range.mp hi))
        (hd i (Finset.mem_range.mp hi)).le) ⟨k, Finset.mem_range.mpr hk, mul_pos hp (hd k hk)⟩
    by_cases he : c = 0
    · simp only [f', he, ↓reduceIte] at hs; omega
    · simp only [f', he, ↓reduceIte, neg_mul, Finset.sum_neg_distrib] at hs; omega
  · let e := (c - 2) / 2
    change (if c < 2 then _ else (List.range 7).all (fun g => f g ==
      (if c % 2 = 0 then coeff g e else -coeff g e))) = true at h
    simp only [hc, ↓reduceIte, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    simp only [cmpBit, hc, ↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, exists_eq_left']
    change val d sub r = val d sub s ↔ zeroAt d e
    rw [← sub_eq_zero, diff, zeroAt]
    by_cases he : c % 2 = 0
    · apply Iff.of_eq; congr 1; apply Finset.sum_congr rfl
      intro g hg; rw [h g (Finset.mem_range.mp hg), ite_eq_left he]
    · have hh : (∑ g ∈ Finset.range 7, f g * d g) = -(∑ g ∈ Finset.range 7, coeff g e * d g) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl
        intro g hg; rw [h g (Finset.mem_range.mp hg), ite_eq_right he, neg_mul]
      rw [hh, neg_eq_zero]

private def values (d : Nat → ℤ) (s : Bool) (rs : Rows) := (rs.map fun p => val d s p.1).toFinset

private theorem values_cons (d : Nat → ℤ) (b : Bool) (r : Nat) (cs : List Nat) (rs : Rows) :
    values d b ((r, cs) :: rs) = insert (val d b r) (values d b rs) := by simp [values]

private theorem line_sound {d : Nat → ℤ} (hd : ∀ g < 7, 0 < d g) {sub : Bool} {r : Nat}
    (cs : List Nat) (rs : Rows) (h : lineOk sub r cs rs = true) :
    val d sub r ∈ values d sub rs ↔ ∃ t, (bits cs).testBit t = true ∧ zeroAt d t := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp_all [values, bits, lineOk]
  | cons c cs ih =>
    cases rs with
    | nil => simp [lineOk] at h
    | cons a tail =>
      rcases a with ⟨s, a⟩
      simp only [lineOk, Bool.and_eq_true] at h
      rw [values_cons]
      rw [Finset.mem_insert, cmp_sound hd h.1, ih tail h.2]
      simp only [bits, Nat.testBit_or, Bool.or_eq_true]
      grind

private theorem mem_of_hit {v : Nat → Prop} {p m : Nat} (hp : holds v p) (eq : m &&& p ≠ 0) :
    ∃ t, m.testBit t = true ∧ v t := by
  by_contra! hn
  apply eq
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases h₁ : m.testBit k <;> cases h₂ : p.testBit k <;> try rfl
  exact (hn k h₁ (hp k h₂)).elim

-- Count each value at its last occurrence in the displayed row order. Known equalities
-- exclude representatives; known inequalities certify them.
private theorem rows_card {d : Nat → ℤ} (hd : ∀ g < 7, 0 < d g) {sub : Bool} (rs : Rows)
    (hv : rowsOk sub rs = true) {p n : Nat} (h : sat (zeroAt d) p n) :
    (values d sub rs).card ≤ (prior rs).countP (fun m => m &&& p == 0) ∧
    (prior rs).countP (fun m => m &&& n == m) ≤ (values d sub rs).card := by
  induction rs with
  | nil => simp [values, prior]
  | cons a tail ih =>
    rcases a with ⟨r, cs⟩
    simp only [rowsOk, Bool.and_eq_true] at hv
    obtain ⟨hle, hge⟩ := ih hv.2
    have hr := line_sound hd cs tail hv.1
    rw [values_cons]
    change (insert _ (values d sub tail)).card ≤ (_ :: prior tail).countP _ ∧
      (_ :: prior tail).countP _ ≤ (insert _ (values d sub tail)).card
    simp only [List.countP_cons]
    constructor
    · by_cases he : bits cs &&& p = 0
      · simp only [he, beq_self_eq_true, ↓reduceIte]
        have := Finset.card_insert_le (val d sub r) (values d sub tail)
        omega
      · have hm := hr.mpr (mem_of_hit h.1 he)
        simpa [he, Finset.insert_eq_of_mem hm] using hle
    · by_cases he : bits cs &&& n = bits cs
      · have hnot : val d sub r ∉ values d sub tail := by
          intro hm
          obtain ⟨t, ht, hz⟩ := hr.mp hm
          exact holds_subset he h.2 t ht hz
        simpa [he, Finset.card_insert_of_notMem hnot] using hge
      · have hle' := Finset.card_le_card (Finset.subset_insert (val d sub r) (values d sub tail))
        simpa [he] using hge.trans hle'

open scoped Pointwise

private def gap (q : Nat → ℤ) (g : Nat) : ℤ := q (g + 1) - q g

private def coord (d : Nat → ℤ) (i : Nat) : ℤ :=
  ∑ g ∈ Finset.range 7, (if g < i then (1:ℤ) else 0) * d g

private theorem coord_gap (q : Nat → ℤ) {i : Nat} (hi : i ≤ 7) : coord (gap q) i = q i - q 0 := by
  interval_cases i <;> simp [coord, gap, Finset.sum_range_succ]

private theorem val_eq (d : Nat → ℤ) (sub : Bool) (r : Nat) : val d sub r =
    if sub then coord d (r / 8) - coord d (r % 8) else coord d (r % 8) + coord d (r / 8) := by
  cases sub <;> simp [val, rowCoeff, coord, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

private theorem mem_values {d : Nat → ℤ} {sub : Bool} {rs : Rows} {x : ℤ} :
    x ∈ values d sub rs ↔ ∃ r ∈ rs.map Prod.fst, val d sub r = x := by
  simp [values, List.mem_map]

private theorem sumCode_mem : ∀ i j : Fin 8, i ≤ j → i.val + 8 * j.val ∈ sumRows.map Prod.fst := by
  decide +kernel

private theorem diffCode_lt : ∀ r ∈ diffRows.map Prod.fst, r % 8 < r / 8 ∧ r / 8 < 8 := by
  decide +kernel

private theorem signed_card {D A : Finset ℤ} (hD : ∀ z ∈ D, 0 < z ∧ z ∈ A - A) (hne : A.Nonempty) :
    2 * D.card + 1 ≤ (A - A).card := by
  have hneg : -D ⊆ A - A := by
    intro x hx
    obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_sub.mp (hD _ (Finset.mem_neg'.mp hx)).2
    exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by omega⟩
  have hd : Disjoint D (-D) := Finset.disjoint_left.mpr fun z hz hn =>
    (neg_pos.mp (hD _ (Finset.mem_neg'.mp hn)).1).asymm (hD _ hz).1
  have hz : (0 : ℤ) ∉ D ∪ -D := by
    simp only [Finset.mem_union, Finset.mem_neg', neg_zero, or_self]
    exact fun h => (lt_irrefl 0) (hD _ h).1
  obtain ⟨a, ha⟩ := hne
  have h0 : (0 : ℤ) ∈ A - A := by simpa using Finset.sub_mem_sub ha ha
  have h := Finset.card_le_card (Finset.insert_subset h0
    (Finset.union_subset (fun z hz => (hD z hz).2) hneg))
  rw [Finset.card_insert_of_notMem hz, Finset.card_union_of_disjoint hd, Finset.card_neg] at h
  omega

-- Both signs of every distinct positive difference occur, as does zero. Only the sums
-- need a translation when the ordered list starts at q 0 rather than at zero.
private theorem reject_count {A : Finset ℤ} {q : Nat → ℤ}
    (hrep : ∀ x, x ∈ A ↔ ∃ i : Fin 8, q i = x)
    (hmono : ∀ i j, i < j → j < 8 → q i < q j) (hm : (A - A).card < (A + A).card)
    (p n : Nat) (hv : cardinalityCut p n = true) : ¬sat (zeroAt (gap q)) p n := by
  intro h
  have hd (g : Nat) (hg : g < 7) : 0 < gap q g :=
    sub_pos.mpr (hmono g (g + 1) (by omega) (by omega))
  have s := (rows_card hd sumRows sumRows_ok h).1
  have d := (rows_card hd diffRows diffRows_ok h).2
  rw [sumRows_prior, List.countP_reverse] at s
  rw [diffRows_prior, List.countP_reverse] at d
  have ub : (A + A).card ≤ (values (gap q) false sumRows).card := by
    let S := values (gap q) false sumRows
    have mem (i j : Fin 8) (hl : i ≤ j) : q i + q j ∈ S.image (fun z => z + (q 0 + q 0)) := by
      refine Finset.mem_image.mpr ⟨_, mem_values.mpr ⟨_, sumCode_mem i j hl, rfl⟩, ?_⟩
      rw [val_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h₁ : (i.val + 8 * j.val) % 8 = i := by omega
      have h₂ : (i.val + 8 * j.val) / 8 = j := by omega
      rw [h₁, h₂, coord_gap q (by omega), coord_gap q (by omega)]; omega
    have hsub : A + A ⊆ S.image (fun z => z + (q 0 + q 0)) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨i, rfl⟩ := (hrep a).mp ha
      obtain ⟨j, rfl⟩ := (hrep b).mp hb
      rcases le_total i j with hij | hji
      · exact mem i j hij
      · simpa only [add_comm (q i) (q j)] using mem j i hji
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have lb : 2 * (values (gap q) true diffRows).card + 1 ≤ (A - A).card := by
    refine signed_card (fun z hz => ?_) ⟨q 0, (hrep _).mpr ⟨0, rfl⟩⟩
    obtain ⟨r, hr, rfl⟩ := mem_values.mp hz
    obtain ⟨hlt, hb⟩ := diffCode_lt r hr
    rw [val_eq]; simp only [↓reduceIte]
    rw [coord_gap q (by omega), coord_gap q (by omega)]
    constructor
    · have := hmono _ _ hlt hb; omega
    · exact Finset.mem_sub.mpr ⟨_, (hrep _).mpr ⟨⟨_, hb⟩, rfl⟩,
        _, (hrep _).mpr ⟨⟨r % 8, by omega⟩, rfl⟩, by change q (r / 8) - q (r % 8) = _; omega⟩
  simp only [cardinalityCut, decide_eq_true_eq] at hv
  omega

private theorem at_pair (q : Nat → ℤ) (hd : ∀ g < 7, 0 < gap q g) {mask : Nat}
    (hm : holds (zeroAt (gap q)) mask) (i j k l : Fin 8) (e : Nat)
    (he : mask.testBit e = true)
    (hc : cmpOk false (i.val + 8 * j.val) (k.val + 8 * l.val) (2 + 2 * e) = true) :
    q i + q j = q k + q l := by
  have eb : (cmpBit (2 + 2 * e)).testBit e = true := by
    rw [cmpBit, ite_eq_right (by omega), show (2 + 2 * e - 2) / 2 = e by omega, Nat.one_shiftLeft,
      Nat.testBit_two_pow]; simp
  have h := (cmp_sound hd hc).mpr ⟨e, eb, hm e he⟩
  have row (a b : Fin 8) : val (gap q) false (a.val + 8 * b.val) = (q a - q 0) + (q b - q 0) := by
    rw [val_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (a.val + 8 * b.val) % 8 = a by omega, show (a.val + 8 * b.val) / 8 = b by omega,
      coord_gap q (by omega), coord_gap q (by omega)]
  rw [row, row] at h; omega

private theorem classify_from_certificate (proof : Cut 0 0) (A : Finset ℤ) (hA : A.card = 8)
    (hm : (A - A).card < (A + A).card) :
    ∃ a b : ℤ, a ≠ 0 ∧ A = ({0, 2, 3, 4, 7, 11, 12, 14} : Finset ℤ).image (fun s => a * s + b) := by
  let u := A.orderEmbOfFin hA
  let q (i : Nat) := u ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have qu (i : Fin 8) : q i = u i := congrArg u (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have mono (i j : Nat) (h : i < j) (hj : j < 8) : q i < q j := by
    apply u.strictMono
    change i % 8 < j % 8
    rwa [Nat.mod_eq_of_lt (h.trans hj), Nat.mod_eq_of_lt hj]
  have hd (g : Nat) (hg : g < 7) : 0 < gap q g := sub_pos.mpr (mono _ _ (by omega) (by omega))
  have rep (x : ℤ) : x ∈ A ↔ ∃ i : Fin 8, q i = x := by
    constructor
    · intro hx
      rw [← Finset.image_orderEmbOfFin_univ A hA] at hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, qu i⟩
    · rintro ⟨i, rfl⟩
      rw [qu]; exact Finset.orderEmbOfFin_mem A hA i
  apply MetaMathlibExt.affine_of_shape (hA := hA)
  by_contra hs
  have s₁ : ¬ holds (zeroAt (gap q)) mainMask := by
    intro h
    apply hs; left
    simpa only [qu, u] using And.intro (at_pair q hd h 0 3 1 1 1 (by decide) (by decide))
      ⟨at_pair q hd h 1 3 2 2 56 (by decide) (by decide),
       at_pair q hd h 0 4 2 3 26 (by decide) (by decide),
       at_pair q hd h 0 5 3 4 40 (by decide) (by decide),
       at_pair q hd h 1 6 2 5 68 (by decide) (by decide),
       at_pair q hd h 0 7 1 6 20 (by decide) (by decide)⟩
  have s₂ : ¬ holds (zeroAt (gap q)) reflectedMask := by
    intro h
    apply hs; right
    simpa only [qu, u] using And.intro (at_pair q hd h 0 4 2 3 26 (by decide) (by decide))
      ⟨at_pair q hd h 1 5 2 4 65 (by decide) (by decide),
       at_pair q hd h 2 5 3 3 92 (by decide) (by decide),
       at_pair q hd h 0 6 1 4 16 (by decide) (by decide),
       at_pair q hd h 1 6 2 5 68 (by decide) (by decide),
       at_pair q hd h 0 7 1 6 20 (by decide) (by decide)⟩
  exact cut_sound hd s₁ s₂ (reject_count rep mono hm) proof (by simp [sat, holds])

end MetaMathlibExt.MSTDCardEight

namespace MetaMathlibExt

/-- **Hegarty's classification of MSTD sets of size eight.** Let $A$ be a set of eight integers,
regarded as a set of real numbers, and let $S = \{0, 2, 3, 4, 7, 11, 12, 14\}$. Then $A$ is an
MSTD set if and only if $A = \{as + b : s \in S\}$ for some integers $a \neq 0$ and $b$.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 1 (`integers-2024-A96-thm-1`). -/
public theorem isMSTDSet_int_of_card_eq_eight_iff (A : Finset ℤ) (hA : A.card = 8) :
    IsMSTDSet (A.image ((↑) : ℤ → ℝ)) ↔
      ∃ a b : ℤ, a ≠ 0 ∧ A = ({0, 2, 3, 4, 7, 11, 12, 14} : Finset ℤ).image (fun s => a * s + b)
    := by
  constructor
  · intro h
    exact MSTDCardEight.classify_from_certificate MSTDCardEight.certificate A hA
      ((cast_mstd_iff A).mp h)
  · rintro ⟨a, b, ha, rfl⟩
    exact canonical_mstd a b ha

end MetaMathlibExt
