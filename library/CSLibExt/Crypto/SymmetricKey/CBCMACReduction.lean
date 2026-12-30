/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CBCMAC

/-!
# Simulating raw CBC-MAC with a block oracle

For any algorithm on messages represented by lists of blocks with zero and addition, the
simulation uses one block query per block: at most `q * ℓ` for at most `q` queries of at most
`ℓ` blocks each. For an additive commutative group and any block function, it implements
`cbcMacList`, which agrees with `cbcMac` on fixed-length messages.
-/

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

universe u

variable {X α : Type u} {M : Type*}

/-- Given blocks `X` with zero and addition and a representation `blocks : M → List X`,
translate an adaptive algorithm `D` on messages into a block-oracle algorithm. Each query
starts a new chain at zero, queries the oracle on the sum of the accumulator and each next
block in order, and returns only the last accumulator. An empty list returns zero. -/
def cbcMacReduction [zero : Zero X] [add : Add X] (blocks : M → List X)
    (D : OracleComp M X α) : OracleComp X X α :=
  D.liftM (m := (OracleSig X X).FreeM) fun m =>
    (blocks m).foldlM (fun t x => PFunctor.FreeM.lift (P := OracleSig X X) (t + x)) 0

/-- For blocks in an additive commutative group, any message representation `blocks`,
function oracle `O` and adaptive algorithm `D`, running the simulation against `O` gives
exactly the output of `D` against raw CBC-MAC of the represented messages. -/
theorem run_cbcMacReduction [grp : AddCommGroup X] (blocks : M → List X) (O : X → X)
    (D : OracleComp M X α) :
    (cbcMacReduction blocks D).run O = D.run (fun m => cbcMacList O (blocks m)) := by
  have fold (xs : List X) (t : X) :
      OracleComp.run O (xs.foldlM (m := (OracleSig X X).FreeM)
        (fun a x => PFunctor.FreeM.lift (P := OracleSig X X) (a + x)) t) =
      xs.foldl (fun a x => O (a + x)) t := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih => exact ih (O (t + x))
  induction D using PFunctor.FreeM.rec with
  | pure => rfl
  | liftBind m k ih =>
    simp only [cbcMacReduction, PFunctor.FreeM.liftM, ← PFunctor.FreeM.bind_eq_bind,
      OracleComp.run_bind, fold, OracleComp.run, cbcMacList]
    exact ih _

/-- For blocks with zero and addition, if `blocks` represents every message by at most `ℓ`
blocks and `D` makes at most `q` queries on every path, its CBC-MAC simulation makes at most
`q * ℓ` block queries on every path. -/
theorem isQueryBounded_cbcMacReduction [zero : Zero X] [add : Add X] {q ℓ : ℕ}
    (blocks : M → List X) (hblocks : ∀ m, (blocks m).length ≤ ℓ)
    {D : OracleComp M X α} (hD : FreeM.IsQueryBounded q D) :
    FreeM.IsQueryBounded (q * ℓ) (cbcMacReduction blocks D) := by
  induction D using PFunctor.FreeM.rec generalizing q with
  | pure => exact FreeM.isQueryBounded_pure _ _
  | liftBind m k ih =>
    cases q with
    | zero => exact False.elim hD
    | succ q =>
      have step (xs : List X) (t : X) :
          FreeM.IsQueryBounded (q * ℓ + xs.length)
            ((xs.foldlM (m := (OracleSig X X).FreeM)
              (fun a x => PFunctor.FreeM.lift (P := OracleSig X X) (a + x)) t) >>=
              fun b => cbcMacReduction blocks (k b)) := by
        induction xs generalizing t with
        | nil => exact ih t (hD t)
        | cons x xs rest => exact FreeM.isQueryBounded_liftBind fun b => rest b
      rw [Nat.succ_mul]
      exact FreeM.IsQueryBounded.mono (Nat.add_le_add_left (hblocks m) _) (step (blocks m) 0)

/-- For an additive commutative group of blocks, any function `O` on blocks and any message
`m` of `d` blocks, raw CBC-MAC of the blocks in index order is fixed-length CBC-MAC of `m`.
This includes the empty message. -/
theorem cbcMacList_ofFn [grp : AddCommGroup X] (O : X → X) {d : ℕ} (m : Fin d → X) :
    cbcMacList O (List.ofFn m) = cbcMac O m := by
  suffices ∀ t : X, (List.ofFn m).foldl (fun a x => O (a + x)) t = cbcMacFrom O t d m from
    this 0
  induction d with
  | zero => intro t; rfl
  | succ d ih =>
    intro t
    rw [List.ofFn_succ, List.foldl_cons, cbcMacFrom]
    exact ih (Fin.tail m) _

end Cslib.Crypto.Modes
