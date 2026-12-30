/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExplicitGameVerifier.Shared
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A bitstring language for explicit rational equilibrium verification

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/

@[expose] public section

open scoped BigOperators
open MetaMathlibExt.BitstringEncoding

namespace MathlibExt.GameTheory.ExplicitGame

/-- A profile table indexed by the mixed-radix digits of the players'
actions, with the first player's digit most significant. This is a bijection
onto the consecutive payoff-table positions of one player.

Derived here to specify the row-major binary input format.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §§1–2.
-/
def profileIndex : {n : ℕ} → (m : Fin n → ℕ) →
    ((i : Fin n) → Fin (m i)) ≃ Fin (∏ i, m i)
  | 0, _ => {
      toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := fun k => Fin.ext (by
        change 0 = k.val
        have h := k.isLt
        simp at h
        omega) }
  | n + 1, m =>
    (Fin.consEquiv (fun i => Fin (m i))).symm.trans
      (((Equiv.refl (Fin (m 0))).prodCongr (profileIndex (n := n) (m ∘ Fin.succ))).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ m).symm)))

/-- The encoded data use a sign bit, unsigned numerator magnitude and positive
unsigned denominator for every rational. The four lists give action counts
(one per player), all payoff entries grouped by player and then lexicographic
profile, all probabilities grouped by player and action, and a final list
with zero entries for exact Nash or one entry for additive approximation.

Derived here as an explicit binary package; the repository's pair and list
encodings provide the framing. The player count is the length of the header.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §§1–2, 8.
-/
abbrev VerificationPacket := List ℕ × List (Bool × ℕ × ℕ) ×
  List (Bool × ℕ × ℕ) × List (Bool × ℕ × ℕ)

/-- Decode a signed rational field. Packet validation checks that the
unsigned denominator is nonzero before relying on the result.

Derived here for the binary format of the explicit rational verifier.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §§1–2. -/
def ratOfFields (q : Bool × ℕ × ℕ) : ℚ :=
  Rat.divInt (if q.1 then -(q.2.1 : ℤ) else (q.2.1 : ℤ)) q.2.2

/-- Verified packet data, including the normalized rational probabilities.
The constraints rule out empty action sets and malformed table shapes.

Derived here as the typed input of the explicit-game verifier.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §§1–2, 8.
-/
structure VerificationInput where
  game : ExplicitGame
  weights : (i : Fin game.numPlayers) → game.Strategy i → ℚ
  nonnegative : ∀ i a, 0 ≤ weights i a
  normalized : ∀ i, ∑ a, weights i a = 1
  tolerance : ℚ

/-- Validate the dimensions and rational fields before evaluation. Zero
denominators, invalid profile probabilities, extra tolerances, and tables
of the wrong shape are rejected. An omitted tolerance means exactly zero.

Derived here to turn the bit language into a check on explicit payoff tables.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §§1–2, 8.
-/
def parsePacket : VerificationPacket → Option VerificationInput
  | (sizes, table, probs, tol) => do
    let ε ← match tol with
      | [] => some 0
      | [q] => if q.2.2 = 0 then none else some (ratOfFields q)
      | _ => none
    let n := sizes.length
    let m (i : Fin n) := sizes.getD i.val 0
    let P := ∏ i, m i
    if table.length ≠ n * P ∨ probs.length ≠ ∑ i, m i then none
    else if !(table ++ probs).all (fun q => decide (0 < q.2.2)) then none
    else if hm : ∀ i, 0 < m i then
      let u (i : Fin n) (s : (j : Fin n) → Fin (m j)) :=
        ratOfFields (table.getD (i.val * P + (profileIndex m s).val) (false, 0, 1))
      let w (i : Fin n) (a : Fin (m i)) :=
        ratOfFields (probs.getD ((sizes.take i.val).sum + a.val) (false, 0, 1))
      if h : (∀ i a, 0 ≤ w i a) ∧ (∀ i, ∑ a, w i a = 1) then
        some ⟨⟨n, m, hm, u⟩, w, h.1, h.2, ε⟩
      else none
    else none

/-- Decode the binary table and check every pure deviation by the shared
rational checker. Unparseable or ill-shaped strings are rejected.

Derived here as a decision language rather than a search problem.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/
def verifyBits (input : List Bool) : Bool :=
  match (bitDecode (α := VerificationPacket) input).bind parsePacket with
  | none => false
  | some d => d.game.checkShared d.weights d.tolerance

/-- The normalized decoded probabilities form a rational simplex for each player.

Derived here to use the pinned specification on decoded inputs.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §1. -/
noncomputable def VerificationInput.simplex (d : VerificationInput) (i : Fin d.game.numPlayers) :
    Convexity.StdSimplex ℚ (d.game.Strategy i) where
  weights := Finsupp.equivFunOnFinite.symm (d.weights i)
  nonneg := d.nonnegative i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact d.normalized i

/-- The bit-language accepts exactly the decoded valid inputs for which no
real unilateral mixed deviation gains more than the nonnegative tolerance.
The game and profile in the conclusion are the pinned real realizations.

Derived here by composing parsing, cached rational computation and the existing specification.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>,
§§1–2, 8. -/
theorem verifyBits_eq_true_iff (input : List Bool) : verifyBits input = true ↔
    ∃ d : VerificationInput, (bitDecode (α := VerificationPacket) input).bind parsePacket = some d ∧
      0 ≤ (d.tolerance : ℝ) ∧ ∀ i (τ : Convexity.StdSimplex ℝ (d.game.Strategy i)),
        MixedNashExistence.expectedPayoff d.game.toStrategicGame.payoff
            (Function.update (d.game.realizeProfile d.simplex) i τ) i ≤
          MixedNashExistence.expectedPayoff d.game.toStrategicGame.payoff
            (d.game.realizeProfile d.simplex) i + (d.tolerance : ℝ) := by
  unfold verifyBits
  generalize (bitDecode (α := VerificationPacket) input).bind parsePacket = out
  cases out with
  | none => simp
  | some d =>
    change d.game.checkShared (fun i a => (d.simplex i).weights a) d.tolerance = true ↔ _
    rw [checkShared_eq, isApproxNash_iff_forall_mixed]
    simp

end MathlibExt.GameTheory.ExplicitGame
