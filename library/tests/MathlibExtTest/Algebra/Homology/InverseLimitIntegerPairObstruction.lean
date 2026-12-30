/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.InverseLimitReadout
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

/-!
# An integral obstruction to coherent readout lifting

Each stage is the original group of integer pairs. The transition sends
`(z,t)` to `(z,3*t+z)`, and each readout is the first coordinate. Every finite
readout has its original split section. Coherent families have exactly the
even integers as readout values, with a nonzero obstruction at the integer one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace InverseLimitIntegerPairObstruction

open AdditiveInverseTower

/-- The original constant inverse-tower objects. -/
abbrev A (_ : ℕ) := ℤ × ℤ

/-- The original inverse transition, directed from stage n+1 to stage n. -/
def step (n : ℕ) : A (n + 1) →+ A n where
  toFun x := (x.1, 3 * x.2 + x.1)
  map_zero' := by
    apply Prod.ext <;> norm_num
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change 3 * (x.2 + y.2) + (x.1 + y.1) =
        (3 * x.2 + x.1) + (3 * y.2 + y.1)
      ring

/-- The original finite readout is the first integer coordinate. -/
def finiteReadout (n : ℕ) : A n →+ ℤ where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The original finite readouts retain compatibility with every transition. -/
def readouts : CompatibleReadout (A := A) step ℤ where
  component := finiteReadout
  compatible n := by
    ext x
    rfl

/-- The actual group of coherent integer-pair families. -/
abbrev Families := Coherent (A := A) step

/-- The actual readout on the coherent inverse-family group. -/
def readout : Families →+ ℤ := readouts.map

/-- Every finite readout retains its original split section. -/
def finiteSection (n : ℕ) : ℤ →+ A n where
  toFun z := (z, 0)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Each original finite readout is split surjective. -/
lemma finiteReadout_section (n : ℕ) :
    (finiteReadout n).comp (finiteSection n) = AddMonoidHom.id ℤ := by
  ext z
  rfl

/-- Every integer lies in the original image at every finite stage. -/
lemma mem_finiteReadout_range (n : ℕ) (z : ℤ) : z ∈ (finiteReadout n).range :=
  ⟨(z, 0), rfl⟩

/-- The first coordinate of every actual coherent family is constant. -/
lemma first_eq_zero (x : Families) (n : ℕ) : (x.1 n).1 = (x.1 0).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := congrArg Prod.fst (x.2 n)
    change (x.1 (n + 1)).1 = (x.1 n).1 at h
    exact h.trans ih

/-- The second coordinate retains the original affine transition equation. -/
lemma second_step (x : Families) (n : ℕ) :
    (x.1 n).2 = 3 * (x.1 (n + 1)).2 + (x.1 0).1 := by
  have h := congrArg Prod.snd (x.2 n)
  change 3 * (x.1 (n + 1)).2 + (x.1 (n + 1)).1 = (x.1 n).2 at h
  rw [first_eq_zero x (n + 1)] at h
  exact h.symm

/-- The original integer combination that is multiplied by three along coherence. -/
def weightedCoordinate (x : Families) (n : ℕ) : ℤ :=
  2 * (x.1 n).2 + (x.1 0).1

/-- The original affine transition gives the actual multiplication-by-three equation. -/
lemma weightedCoordinate_step (x : Families) (n : ℕ) :
    weightedCoordinate x n = 3 * weightedCoordinate x (n + 1) := by
  dsimp only [weightedCoordinate]
  rw [second_step x n]
  ring

/-- Every actual coherent family retains the original power-divisibility invariant. -/
lemma weightedCoordinate_pow (x : Families) (n : ℕ) :
    weightedCoordinate x 0 = (3 : ℤ) ^ n * weightedCoordinate x n := by
  induction n with
  | zero => simp only [pow_zero, one_mul]
  | succ n ih =>
    calc
      weightedCoordinate x 0 = (3 : ℤ) ^ n * weightedCoordinate x n := ih
      _ = (3 : ℤ) ^ n * (3 * weightedCoordinate x (n + 1)) :=
        congrArg (fun z : ℤ => (3 : ℤ) ^ n * z) (weightedCoordinate_step x n)
      _ = (3 : ℤ) ^ (n + 1) * weightedCoordinate x (n + 1) := by
        rw [pow_succ]
        ring

/-- The elementary natural-number bound needed for the integer obstruction. -/
lemma three_pow_gt (n : ℕ) : n < (3 : ℕ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

/-- An integer divisible by every displayed power of three is zero. -/
lemma eq_zero_of_power_multiples (c : ℤ) (w : ℕ → ℤ)
    (h : ∀ n, c = (3 : ℤ) ^ n * w n) : c = 0 := by
  let n := c.natAbs + 1
  have hNat : c.natAbs < (3 : ℕ) ^ n := by
    exact Nat.lt_trans (Nat.lt_succ_self c.natAbs) (three_pow_gt n)
  have hPow : (c.natAbs : ℤ) < (3 : ℤ) ^ n := by
    exact_mod_cast hNat
  have hNonneg : 0 ≤ (c.natAbs : ℤ) := by omega
  have hPos : 0 < (3 : ℤ) ^ n := lt_of_le_of_lt hNonneg hPow
  have hUpper : c ≤ (c.natAbs : ℤ) := by
    cases c <;> simp <;> omega
  have hLower : -(c.natAbs : ℤ) ≤ c := by
    cases c <;> simp <;> omega
  by_cases hw : w n = 0
  · calc
      c = (3 : ℤ) ^ n * w n := h n
      _ = 0 := by rw [hw, mul_zero]
  · have hw' : 1 ≤ w n ∨ w n ≤ -1 := by omega
    rcases hw' with hwPos | hwNeg
    · have hc : (3 : ℤ) ^ n ≤ c := by
        calc
          (3 : ℤ) ^ n = (3 : ℤ) ^ n * 1 := (mul_one _).symm
          _ ≤ (3 : ℤ) ^ n * w n :=
            mul_le_mul_of_nonneg_left hwPos (le_of_lt hPos)
          _ = c := (h n).symm
      omega
    · have hc : c ≤ -((3 : ℤ) ^ n) := by
        calc
          c = (3 : ℤ) ^ n * w n := h n
          _ ≤ (3 : ℤ) ^ n * (-1) :=
            mul_le_mul_of_nonneg_left hwNeg (le_of_lt hPos)
          _ = -((3 : ℤ) ^ n) := by ring
      omega

/-- The actual weighted coordinate of every coherent family vanishes. -/
lemma weightedCoordinate_zero (x : Families) : weightedCoordinate x 0 = 0 :=
  eq_zero_of_power_multiples (weightedCoordinate x 0)
    (weightedCoordinate x) (weightedCoordinate_pow x)

/-- The original doubling map whose image is the even-integer subgroup. -/
def doubling : ℤ →+ ℤ where
  toFun m := 2 * m
  map_zero' := by simp
  map_add' m n := by ring

/-- Every actual coherent readout value is an original even integer. -/
lemma readout_even (x : Families) : ∃ m : ℤ, readout x = doubling m := by
  refine ⟨-(x.1 0).2, ?_⟩
  have h := weightedCoordinate_zero x
  change 2 * (x.1 0).2 + (x.1 0).1 = 0 at h
  change (x.1 0).1 = 2 * (-(x.1 0).2)
  omega

/-- Every original even integer has its actual constant coherent lift. -/
def evenFamily (m : ℤ) : Families :=
  ⟨fun _ => (2 * m, -m), by
    intro n
    change (2 * m, 3 * (-m) + 2 * m) = (2 * m, -m)
    apply Prod.ext
    · rfl
    · ring⟩

/-- The actual coherent lift reads the original even integer. -/
lemma readout_evenFamily (m : ℤ) : readout (evenFamily m) = doubling m := rfl

/-- Actual coherent image membership is precisely original even-integer membership. -/
lemma mem_readout_range_iff_even (z : ℤ) :
    z ∈ readout.range ↔ ∃ m : ℤ, z = doubling m := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := readout_even x
    exact ⟨m, hx.symm.trans hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨evenFamily m, (readout_evenFamily m).trans hm.symm⟩

/-- The actual inverse-family readout image is exactly the original subgroup 2Z. -/
lemma readout_range_eq_doubling : readout.range = doubling.range := by
  ext z
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := (mem_readout_range_iff_even z).1 hz
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    exact (mem_readout_range_iff_even z).2 ⟨m, hm.symm⟩

/-- The original integer one has no coherent inverse-family lift. -/
lemma one_not_mem_readout_range : (1 : ℤ) ∉ readout.range := by
  intro h
  obtain ⟨m, hm⟩ := (mem_readout_range_iff_even 1).1 h
  change (1 : ℤ) = 2 * m at hm
  omega

/-- The same original integer one lies in every finite readout image. -/
lemma one_mem_finiteImageIntersection :
    (1 : ℤ) ∈ readouts.finiteImageIntersection :=
  fun n => mem_finiteReadout_range n 1

/-- The actual coherent image differs from the infimum of the original finite images. -/
lemma readout_range_ne_finiteImageIntersection :
    readout.range ≠ readouts.finiteImageIntersection := by
  intro h
  have hOne : (1 : ℤ) ∈ readout.range := by
    rw [h]
    exact one_mem_finiteImageIntersection
  exact one_not_mem_readout_range hOne

/-- A genuine nonzero obstruction to lifting the original finite-image value. -/
lemma exists_finite_image_value_without_coherent_lift :
    ∃ z : ℤ, (∀ n, z ∈ (finiteReadout n).range) ∧ z ∉ readout.range :=
  ⟨1, fun n => mem_finiteReadout_range n 1, one_not_mem_readout_range⟩

end InverseLimitIntegerPairObstruction
