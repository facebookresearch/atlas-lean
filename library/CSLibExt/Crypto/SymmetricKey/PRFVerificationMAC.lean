/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.Framework.Advantage

/-! # PRF MACs with signing and verification queries

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6,
Attack Game 6.2 and Exercise 6.2.
-/

@[expose] public section

namespace Cslib.Crypto.PRF.VerificationMAC

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

variable {M T K S : Type*}

/-- A signing query receives a tag and a verification query receives only
an acceptance bit. The answer type depends on the query kind.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Attack Game 6.2. -/
def Signature (M T : Type*) : PFunctor where
  A := M ⊕ (M × T)
  B := Sum.elim (fun _ => T) (fun _ => ULift Bool)

/-- An adaptive signing-and-verification computation. Termination alone is
not a forgery; winning is an event on verification queries.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Attack Game 6.2. -/
abbrev Forger (M T : Type*) := (Signature M T).FreeM Unit

/-- Separate pathwise query caps for signing and verification. Every
verification query counts, including any replay of a signed pair.

Derived here as a two-counter restriction on the pinned free-monad computations.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
def QueryBounded (qs qv : ℕ) : Forger M T → Prop
  | .pure _ => True
  | .liftBind (.inl _) k => 0 < qs ∧ ∀ t, QueryBounded (qs - 1) qv (k t)
  | .liftBind (.inr _) k => 0 < qv ∧ ∀ b, QueryBounded qs (qv - 1) (k b)

variable [DecidableEq M] [DecidableEq T]

/-- The deterministic game with tag function `O`: signing returns `O m`,
verification checks equality, and a valid pair not previously signed wins
immediately. Known signed pairs can be verified but do not win. In the
source's interface those replays are prohibited; allowing them gives an
extension with the same rule on fresh attempts.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Attack Game 6.2. -/
def run (O : M → T) (signed : List (M × T)) : Forger M T → Bool
  | .pure _ => false
  | .liftBind (.inl m) k => run O ((m, O m) :: signed) (k (O m))
  | .liftBind (.inr p) k =>
    if O p.1 = p.2 ∧ p ∉ signed then true
    else run O signed (k ⟨decide (O p.1 = p.2)⟩)

/-- The wrapper answers both kinds of queries using one call to the
underlying function per request. It outputs true exactly at a successful
fresh verification, and looks only at completed signing queries for freshness.

Derived here as the distinguisher in the direct PRF hybrid.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
def reduction (signed : List (M × T)) : Forger M T → OracleComp M T Bool
  | .pure _ => .pure false
  | .liftBind (.inl m) k => .liftBind m fun y => reduction ((m, y) :: signed) (k y)
  | .liftBind (.inr p) k => .liftBind p.1 fun y =>
    if y = p.2 ∧ p ∉ signed then .pure true
    else reduction signed (k ⟨decide (y = p.2)⟩)

/-- Against any deterministic function the wrapper exactly runs the game,
including its replay behavior and the first successful fresh verification.

Derived here by induction on the forger computation.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
theorem run_reduction (O : M → T) (signed : List (M × T)) (c : Forger M T) :
    (reduction signed c).run O = run O signed c := by
  induction c generalizing signed with
  | pure _ => rfl
  | liftBind a k ih =>
    cases a with
    | inl m => exact ih (O m) _
    | inr p =>
      rw [reduction, OracleComp.run, run]
      split
      · rfl
      · exact ih _ _

/-- If the two separate forger caps are `qs` and `qv`, the wrapper makes
at most `qs + qv` calls on every path. It needs no additional final call.

Derived here by counting one oracle call at each query constructor.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
theorem reduction_bounded (signed : List (M × T)) (qs qv : ℕ) (c : Forger M T)
    (h : QueryBounded qs qv c) : FreeM.IsQueryBounded (qs + qv) (reduction signed c) := by
  induction c generalizing signed qs qv with
  | pure _ => trivial
  | liftBind a k ih =>
    cases a with
    | inl m =>
      cases qs with
      | zero => exact (Nat.lt_irrefl _ h.1).elim
      | succ qs =>
        rw [reduction, Nat.succ_add]
        exact FreeM.isQueryBounded_liftBind (fun y => ih y _ qs qv (h.2 y))
    | inr p =>
      cases qv with
      | zero => exact (Nat.lt_irrefl _ h.1).elim
      | succ qv =>
        rw [reduction, Nat.add_succ]
        apply FreeM.isQueryBounded_liftBind
        intro y
        split
        · trivial
        · exact ih _ _ qs qv (h.2 _)

variable [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]

/-- The real MAC game samples a uniform key and uniform forger coins.
The tag is `F k m`, and the verification query accepts exactly that tag.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6,
Attack Game 6.2, §6.3, and Exercise 6.2. -/
noncomputable def game (F : K → M → T) (A : S → Forger M T) : PMF Bool :=
  (uniformOfFintype (K × S)).map fun ω => run (F ω.1) [] (A ω.2)

/-- The real side of the PRF experiment is the verification-query MAC game.

Derived here by pointwise agreement under the shared uniform key and coins.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
theorem game_eq_prfReal (F : K → M → T) (A : S → Forger M T) :
    game F A = prfReal F (fun s => reduction [] (A s)) := by
  unfold game prfReal
  simp only [run_reduction]

end Cslib.Crypto.PRF.VerificationMAC
