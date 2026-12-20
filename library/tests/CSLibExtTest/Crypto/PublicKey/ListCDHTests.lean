/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.ListCDH

/-!
# Tests for list computational Diffie–Hellman

All in `G3 = Multiplicative (ZMod 3)` with `g = ofAdd 1` and `q = 3`, so that `gpow g x = ofAdd x`
and the CDH answer for `(g ^ x, g ^ y)` is `ofAdd (x y)`. Coins of the list adversaries are in
`Unit`, so the solver made from one with lists of at most `k` entries has `k!` coin values.
* `listAll` lists the three elements of `G3`, so it wins the list experiment with probability `1`.
  The solver `cdhOfList 3 listAll` outputs a uniformly random element of `G3` and wins with
  probability exactly `1/3`: the bound `Pr[L wins] ≤ k · Pr[cdhOfList k L wins]` holds with
  equality for `k = 3`, and no factor below `3` bounds `listAll` by its solver.
* For a list of two distinct entries and `k = 3`, the solver outputs each entry for `3 = 3! / 2`
  of its `6` coin values.
* The empty list never wins, and the solver made from it outputs `1`.
* `[X, X]`, with a repeated entry, wins exactly when `x y = x`, on `5` of the `9` pairs, and so does
  its solver for `k = 2`: the bound `5/9 ≤ 2 · 5/9` is strict.
* For the constant family `n ↦ G3`, with one description, the success probability of `listAll` is
  `1` at every `n`, which is not negligible: list CDH is not asymptotically secure against every
  family whose lists have at most `3` entries. So the conclusion of the asymptotic statement is not
  trivially true, and the stating theorem applies to this family.
-/

@[expose] public section

namespace Cslib.Crypto.ListCDHTests

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions Cslib.Crypto.Framework

/-- The group `ZMod 3`, written multiplicatively. -/
abbrev G3 := Multiplicative (ZMod 3)

/-- The generator `ofAdd 1`. -/
abbrev g : G3 := Multiplicative.ofAdd 1

/-- The list adversary that lists every element of `G3`. -/
def listAll : G3 → G3 → Unit → List G3 := fun _ _ _ =>
  [Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2]

theorem winProb_listAll : winProb (listCdhGame 3 g listAll) = 1 := by
  rw [listCdhGame, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : ZMod 3 × ZMod 3 × Unit =>
      decide (gpow g (ω.1 * ω.2.1) ∈ listAll (gpow g ω.1) (gpow g ω.2.1) ω.2.2) = true).card =
      9 := by decide
  rw [h]
  simp [ZMod.card]

/-- The solver made from `listAll` outputs a uniformly random element and wins on `18` of the
`3 * 3 * 3! = 54` samples. -/
theorem winProb_cdhOfList_listAll :
    winProb (cdhGame 3 g (cdhOfList 3 listAll)) = 1 / 3 := by
  rw [cdhGame, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : ZMod 3 × ZMod 3 × (Unit × Fin (Nat.factorial 3)) =>
      decide (cdhOfList 3 listAll (gpow g ω.1) (gpow g ω.2.1) ω.2.2 = gpow g (ω.1 * ω.2.1)) =
        true).card = 18 := by decide
  rw [h]
  simp [ZMod.card, Nat.factorial]
  norm_num

/-- The bound of `winProb_listCdhGame_le` holds with equality for `listAll` and `k = 3`. -/
example : winProb (listCdhGame 3 g listAll) =
    3 * winProb (cdhGame 3 g (cdhOfList 3 listAll)) := by
  rw [winProb_listAll, winProb_cdhOfList_listAll]
  norm_num

/-- No factor below `3` bounds the success of `listAll` by that of its solver. -/
example (c : ℝ) (hc : c < 3) :
    c * winProb (cdhGame 3 g (cdhOfList 3 listAll)) < winProb (listCdhGame 3 g listAll) := by
  rw [winProb_listAll, winProb_cdhOfList_listAll]
  linarith

/-- The bound itself, from the stating theorem applied to the constant family `n ↦ G3`. -/
example : winProb (listCdhGame 3 g listAll) ≤
    3 * winProb (cdhGame 3 g (cdhOfList 3 listAll)) :=
  (listCdh_hard_of_cdh (G := fun _ _ => G3) (fun _ => Unit) (fun _ _ => 3)
    (fun _ => PMF.pure ()) (fun _ _ => g)).1 0 () 3 listAll fun _ _ _ => by simp [listAll]

/-! ### Uniform positions, the empty list and repeated entries -/

/-- A list adversary with the two entries `X` and `Y`. -/
def listTwo : G3 → G3 → Unit → List G3 := fun X Y _ => [X, Y]

/-- For `k = 3`, the solver outputs the first entry for `3 = 3! / 2` of its six coin values... -/
example : (Finset.univ.filter fun r : Fin (Nat.factorial 3) =>
    cdhOfList 3 listTwo (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) ((), r) =
      Multiplicative.ofAdd 1).card = 3 := by decide

/-- ... and the second entry for the other three. -/
example : (Finset.univ.filter fun r : Fin (Nat.factorial 3) =>
    cdhOfList 3 listTwo (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) ((), r) =
      Multiplicative.ofAdd 2).card = 3 := by decide

/-- The list adversary whose list is always empty. -/
def listNone : G3 → G3 → Unit → List G3 := fun _ _ _ => []

/-- The solver made from the empty list outputs `1`. -/
example (X Y : G3) (r : Unit × Fin (Nat.factorial 0)) : cdhOfList 0 listNone X Y r = 1 := rfl

/-- The empty list never wins. -/
example : winProb (listCdhGame 3 g listNone) = 0 := by
  rw [listCdhGame, winProb_map_uniform]
  simp [listNone]

/-- A list adversary that repeats `X`. -/
def listRepeat : G3 → G3 → Unit → List G3 := fun X _ _ => [X, X]

/-- `[X, X]` contains `g ^ (x y)` exactly when `x y = x`, on `5` of the `9` exponent pairs. -/
theorem winProb_listRepeat : winProb (listCdhGame 3 g listRepeat) = 5 / 9 := by
  rw [listCdhGame, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : ZMod 3 × ZMod 3 × Unit =>
      decide (gpow g (ω.1 * ω.2.1) ∈ listRepeat (gpow g ω.1) (gpow g ω.2.1) ω.2.2) = true).card =
      5 := by decide
  rw [h]
  simp [ZMod.card]

/-- Its solver for `k = 2` always outputs `X`, and wins on the same pairs. -/
theorem winProb_cdhOfList_listRepeat :
    winProb (cdhGame 3 g (cdhOfList 2 listRepeat)) = 5 / 9 := by
  rw [cdhGame, winProb_map_uniform]
  have h : (Finset.univ.filter fun ω : ZMod 3 × ZMod 3 × (Unit × Fin (Nat.factorial 2)) =>
      decide (cdhOfList 2 listRepeat (gpow g ω.1) (gpow g ω.2.1) ω.2.2 = gpow g (ω.1 * ω.2.1)) =
        true).card = 10 := by decide
  rw [h]
  simp [ZMod.card, Nat.factorial]
  norm_num

/-- With the repeated entry the bound is strict. -/
example : winProb (listCdhGame 3 g listRepeat) <
    2 * winProb (cdhGame 3 g (cdhOfList 2 listRepeat)) := by
  rw [winProb_listRepeat, winProb_cdhOfList_listRepeat]
  norm_num

/-! ### The asymptotic conclusion is not trivially true -/

/-- For the constant family `n ↦ G3`, with one description, `listAll` has success probability `1`
at every `n`, so list CDH is not asymptotically secure against all families whose lists have at
most `3` entries. -/
example : ¬ AsymptoticallySecure
    (fun _ (L : Unit → G3 → G3 → Unit → List G3) =>
      winProb ((PMF.pure ()).bind fun d => listCdhGame 3 g (L d)))
    fun L => True ∧ ∀ n d X Y s, (L n d X Y s).length ≤ (Polynomial.C 3 : Polynomial ℕ).eval n := by
  intro h
  have hL := h (fun _ _ => listAll) ⟨trivial, fun _ _ _ _ _ => by simp [listAll]⟩
  simp only [PMF.pure_bind, winProb_listAll] at hL
  exact not_negligibleAdv_const one_pos hL

end Cslib.Crypto.ListCDHTests
