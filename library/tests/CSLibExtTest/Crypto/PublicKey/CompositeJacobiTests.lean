/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.CompositeJacobi
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the composite Jacobi symbol, pseudosquares and Blum integers

The key with primes `3` and `7` (modulus `21`) is a Blum key. The unit `20 = -1` modulo `21` has
Jacobi symbol `(20 / 3)(20 / 7) = (-1)(-1) = 1` but is not a square (`-1` is not a square
modulo `3`), so it is a pseudosquare. The residuosity experiment with this pseudosquare is
therefore, in its world `true`, a uniform pseudosquare: a non-vacuous instance of
`compositeJacobi`. The unit `2` has Jacobi symbol `(2 / 3)(2 / 7) = (-1) · 1 = -1`.

Modulo `21`, squaring permutes the three square units `1`, `4` and `16`, and of the four square
roots `2`, `5`, `16` and `19` of `4` only `16` is a square: an instance of
`bijOn_sq_quadraticResidues`.

The key with primes `2` and `3` (modulus `6`) has an even prime, so `compositeJacobi` does not
apply to it, but `compositeJacobi_key` does: the Jacobi symbol of the unit `5` modulo `6` is
`(5 / 2)(5 / 3) = 1 · (-1) = -1`. At `2` the symbols are Mathlib's: the Legendre symbol is the
quadratic character of `ZMod 2`, `1` at every odd number, not the Kronecker symbol (with which
`(5 / 2) = -1`).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeJacobiTests

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.CompositeJacobi
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)

/-- The RSA key with primes `3` and `7` (modulus `21`) and `e = d = 5`, so that `e * d = 25 ≡ 1`
modulo `2` and modulo `6`. -/
def key21 : RSA.Key where
  p := 3
  q := 7
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 5
  d := 5
  hed_p := by decide
  hed_q := by decide

/-- The RSA key with primes `2` and `3` (modulus `6`) and `e = d = 1`. -/
def key6 : RSA.Key where
  p := 2
  q := 3
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 1
  d := 1
  hed_p := by decide
  hed_q := by decide

instance instNeZeroKey21N : NeZero key21.n := ⟨by decide⟩

instance instNeZeroKey6N : NeZero key6.n := ⟨by decide⟩

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The unit `20 = -1` modulo `21`. -/
def y : (ZMod key21.n)ˣ := -1

/-- The unit `2` modulo `21`. -/
def two : (ZMod key21.n)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The unit `5` modulo `6`. -/
def five : (ZMod key6.n)ˣ := ZMod.unitOfCoprime 5 (by decide)

/-- `key21` is a Blum key. -/
example : IsBlum key21 := ⟨rfl, rfl⟩

/-- `key6` is not a Blum key. -/
example : ¬ IsBlum key6 := fun h => absurd h.1 (by decide)

/-- The Blum characterization of `compositeJacobi`, on `key21`. -/
example : key21.p ≡ 3 [MOD 4] ∧ key21.q ≡ 3 [MOD 4] :=
  (compositeJacobi.2.2 key21 (by decide) (by decide)).1.mp ⟨rfl, rfl⟩

/-- `2` has Jacobi symbol `-1` modulo `21`, the product of `(2 / 3) = -1` and `(2 / 7) = 1`. -/
example : jacobiSym ((two : ZMod key21.n).val : ℤ) key21.n = -1 ∧
    jacobiSym ((two : ZMod key21.n).val : ℤ) key21.n =
      @legendreSym key21.p ⟨key21.hp⟩ ((two : ZMod key21.n).val : ℤ) *
        @legendreSym key21.q ⟨key21.hq⟩ ((two : ZMod key21.n).val : ℤ) := by
  refine ⟨?_, (compositeJacobi.2.2 key21 (by decide) (by decide)).2.1 two⟩
  have h : ((two : ZMod key21.n).val : ℤ) = 2 := rfl
  rw [h, show key21.n = 21 from rfl]
  norm_num

/-- `20` has Jacobi symbol `1` modulo `21`. -/
theorem jacobiSym_y : jacobiSym ((y : ZMod key21.n).val : ℤ) key21.n = 1 := by
  have h : ((y : ZMod key21.n).val : ℤ) = 20 := rfl
  rw [h, show key21.n = 21 from rfl]
  norm_num

/-- `20 = -1` is not a square modulo `21`, by the Euler test modulo `3`. -/
theorem not_isSquare_y : ¬ IsSquare y :=
  (GoldwasserMicali.isSquare_iff_euler (p := 3) (q := 7) (by norm_num) y).not.mpr (by decide)

/-- `20` is a pseudosquare modulo `21`. -/
theorem y_mem_pseudosquares : y ∈ pseudosquares key21.n := by
  simp only [pseudosquares, jacobiPositive, quadraticResidues, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨jacobiSym_y, not_isSquare_y⟩

/-- The residuosity experiment with the pseudosquare `20`: in the world `true` the challenge is a
uniform pseudosquare, in the world `false` a uniform square. -/
example (b : Bool) :
    ∃ hs : (if b then pseudosquares key21.n else quadraticResidues key21.n).Nonempty,
      ∀ (D : (ZMod key21.n)ˣ → Unit → Bool),
        GoldwasserMicali.qrExp (PMF.pure (y, key21.p, key21.q)) (PMF.pure ())
            (fun _ z r => D z r) b =
          (uniformOfFinset (if b then pseudosquares key21.n else quadraticResidues key21.n)
            hs).map (fun z => D z ()) := by
  obtain ⟨hs, h⟩ := (compositeJacobi.2.2 key21 (by decide) (by decide)).2.2 y
    y_mem_pseudosquares b
  exact ⟨hs, fun D => by rw [h Unit (PMF.pure ()) D, PMF.pure_bind]⟩

/-- With the point key distribution on `key21`, the world `true` of `uniformModulusExp` samples
a uniform pseudosquare, which exists. -/
example (n m : ℕ) (D : List Bool × ℕ × ℕ × List Bool → Bool) :
    uniformModulusExp (PMF.pure key21) n m D true =
      (uniformOfFintype (Fin m → Bool)).bind fun r =>
        (uniformOfFinset (pseudosquares key21.n) ⟨y, y_mem_pseudosquares⟩).map fun z =>
          D (List.replicate n true, key21.n, (z : ZMod key21.n).val, List.ofFn r) := by
  simp only [uniformModulusExp, PMF.pure_bind, ↓reduceIte]
  rw [dite_eq_left ⟨y, y_mem_pseudosquares⟩]

/-- `bijOn_sq_quadraticResidues` on the Blum key `key21`: `-1 = 20` is a pseudosquare. -/
example : y ∈ pseudosquares key21.n := (bijOn_sq_quadraticResidues key21 ⟨rfl, rfl⟩).2.2.1

/-- Modulo the Blum integer `21`, there are `φ(21) / 4 = 3` square units and `3`
pseudosquares. -/
example : (quadraticResidues key21.n).card = 3 ∧ (pseudosquares key21.n).card = 3 := by
  obtain ⟨-, -, -, h1, h2⟩ := bijOn_sq_quadraticResidues key21 ⟨rfl, rfl⟩
  have ht : key21.n.totient = 12 := by
    rw [show key21.n = 21 from rfl]
    decide
  omega

/-- The square roots of `4` modulo `21` are `2`, `5`, `16` and `19`: four of them, of which only
`16 = 4 ^ 2` is a square. -/
example : (Finset.univ.filter fun r : ZMod key21.n => r ^ 2 = 4) = {2, 5, 16, 19} := by
  decide

/-- `compositeJacobi_key` applies to the even prime `2`: the Jacobi symbol of `5` modulo `6` is
`-1`, the product of `(5 / 2) = 1` and `(5 / 3) = -1`, where Mathlib's Legendre symbol at `2` is
`1` at every odd number. -/
example : ¬ Odd key6.p ∧ jacobiSym ((five : ZMod key6.n).val : ℤ) key6.n = -1 ∧
    jacobiSym ((five : ZMod key6.n).val : ℤ) key6.n =
      @legendreSym key6.p ⟨key6.hp⟩ ((five : ZMod key6.n).val : ℤ) *
        @legendreSym key6.q ⟨key6.hq⟩ ((five : ZMod key6.n).val : ℤ) := by
  refine ⟨by decide, ?_, (compositeJacobi_key key6).2.1 five⟩
  have h : ((five : ZMod key6.n).val : ℤ) = 5 := rfl
  rw [h, show key6.n = 6 from rfl]
  norm_num

end Cslib.Crypto.CompositeJacobiTests
