/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Action
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.IntervalCases

/-!
# The normal coordinate flag
-/

@[expose] public section

namespace HeinekenWitness

/-- Agreement on the first `n` entries in the order: outer coordinate, reduced long coordinate,
three short coordinates, and full long coordinate. -/
def Same (n : ℕ) (x y : H) : Prop :=
  (1 ≤ n → x.right = y.right) ∧ (2 ≤ n → red x.left.t = red y.left.t) ∧
  (3 ≤ n → x.left.b = y.left.b) ∧ (4 ≤ n → x.left.d = y.left.d) ∧
  (5 ≤ n → x.left.e = y.left.e) ∧ (6 ≤ n → x.left.t = y.left.t)

/-- Agreement of the first `n` coordinates is preserved by multiplication in `H`. -/
theorem same_mul {n : ℕ} {x x' y y' : H} (hx : Same n x x') (hy : Same n y y') :
    Same n (x * y) (x' * y') := by
  obtain ⟨hq, hr, hb, hd, he, ht⟩ := hx
  obtain ⟨kq, kr, kb, kd, ke, kt⟩ := hy
  change Same n ⟨product x.left (scale x.right y.left), x.right * y.right⟩
    ⟨product x'.left (scale x'.right y'.left), x'.right * y'.right⟩
  dsimp [Same, product, scale, bump]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hq h, kq h]
  · simp only [map_add red, red_central, map_mul red, add_zero, hq (by omega), hr h, kr h]
  · rw [hq (by omega), hb h, kb h]
  · simp only [map_mul red, hq (by omega), kr (by omega), hb (by omega), hd h, kd h]
  · simp only [map_mul red, hq (by omega), kr (by omega), hb (by omega), hd (by omega), he h, ke h]
  · rw [ht h, hq (by omega), kt h, he (by omega), hd (by omega), hb (by omega)]

/-- The multiplicative congruence on `H` determined by coordinate-prefix agreement. -/
def prefixCon (n : ℕ) : Con H where
  r := Same n
  iseqv := ⟨fun _ => by simp [Same], fun h => by unfold Same at *; grind,
    fun h k => by unfold Same at *; grind⟩
  mul' := same_mul

/-- The ascending coordinate flag, obtained from the identity classes of the prefix congruences.
-/
def flag (i : ℕ) : Subgroup H := (prefixCon (6 - i)).subgroup

/-- Decide membership in `flag i` by checking prefix agreement with the identity of `H`. -/
instance instDecidableFlag (i : ℕ) (x : H) : Decidable (x ∈ flag i) := by
  change Decidable (Same (6 - i) x 1)
  unfold Same
  infer_instance

/-- The fifth flag subgroup is the kernel of projection onto the five-group. -/
theorem flag_five : flag 5 = (SemidirectProduct.rightHom : H →* Q).ker := by
  ext x
  change Same 1 x 1 ↔ x.right = 1
  simp [Same]

/-- Every term of the coordinate flag is normal in `H`. -/
theorem flag_normal (i : ℕ) : (flag i).Normal := inferInstanceAs (prefixCon (6 - i)).subgroup.Normal

/-- The flag begins at the trivial subgroup. -/
theorem flag_zero : flag 0 = ⊥ := by
  ext x
  change Same 6 x 1 ↔ x = 1
  constructor
  · rintro ⟨hq, _, hb, hd, he, ht⟩
    exact SemidirectProduct.ext (P.ext (hb (by decide)) (hd (by decide)) (he (by decide))
      (ht (by decide))) (hq (by decide))
  · rintro rfl; simp [Same]

/-- The sixth flag subgroup is all of `H`. -/
theorem flag_six : flag 6 = ⊤ := by ext x; change Same 0 x 1 ↔ True; simp [Same]

/-- Each flag subgroup is contained in the next. -/
theorem flag_le (i : ℕ) : flag i ≤ flag (i + 1) := by
  intro x hx
  change Same (6 - i) x 1 at hx
  change Same (6 - (i + 1)) x 1
  unfold Same at *
  grind

private def basis : ℕ → H
  | 0 => ⟨⟨0, 0, 0, 11⟩, 1⟩
  | 1 => ⟨⟨0, 0, 1, 0⟩, 1⟩
  | 2 => ⟨⟨0, 1, 0, 0⟩, 1⟩
  | 3 => ⟨⟨1, 0, 0, 0⟩, 1⟩
  | 4 => ⟨⟨0, 0, 0, 1⟩, 1⟩
  | _ => ⟨1, Multiplicative.ofAdd 1⟩

/-- Each of the first six inclusions in the flag is strict. -/
theorem flag_lt (i : ℕ) (hi : i < 6) : flag i < flag (i + 1) := by
  have hm : basis i ∈ flag (i + 1) ∧ basis i ∉ flag i := by
    change Same (6 - (i + 1)) (basis i) 1 ∧ ¬Same (6 - i) (basis i) 1
    unfold Same; interval_cases i <;> decide
  exact lt_of_le_not_ge (flag_le i) (fun h => hm.2 (h hm.1))

end HeinekenWitness
