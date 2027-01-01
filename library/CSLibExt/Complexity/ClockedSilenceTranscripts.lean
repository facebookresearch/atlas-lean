/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomKSat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-! # Scheduled silence as an observable transcript symbol -/

@[expose] public section
namespace SlotTranscript

/-- **The positions in which a scheduled sender transmits a bit.**
The clock runs for a fixed number of slots, even if nothing is sent in a given slot. A
present false bit is distinguished from a silent slot. Timing is therefore observable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, Remark 12.2, p. 222, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
remark treats silence as another symbol; this set records its complement. -/
def active {r : Nat} (w : Fin r → Option Bool) := Finset.univ.filter fun i => (w i).isSome

/-- **Exactly the binomial support count times the payload count messages are possible.**
With $r$ observable slots and exactly $k$ sent bits the alphabet of transcripts has size
$\binom rk2^k$. Thus an injective encoder of finite messages at this fixed weight cannot
carry more than that many messages. No prefix-free condition or variable stopping time is used.
The count goes through the active slots and their bits: such a transcript is a proper $k$-clause on
$r$ variables, and `Cslib.Combinatorics.RandomKSat.clauseEquiv` splits it into support and bits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §12.1, Remark 12.2, p. 222, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
remark motivates the timing convention; the fixed-weight capacity is proved here. -/
theorem capacity (r k : Nat) :
    Fintype.card {w : Fin r → Option Bool // (active w).card=k} = r.choose k*2^k ∧
    ∀ {M : Type} [Fintype M] (enc : M → {w : Fin r → Option Bool // (active w).card=k}),
      Function.Injective enc → Fintype.card M ≤ r.choose k*2^k := by
  have eq : Fintype.card {w : Fin r → Option Bool // (active w).card=k} = _ :=
    Fintype.card_congr (Cslib.Combinatorics.RandomKSat.clauseEquiv r k)
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at eq
  have common (s : {s : Finset (Fin r) // s.card=k}) : (2:Nat)^s.val.card = 2^k := by
    rw [s.property]
  simp only [common,Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin,
    nsmul_eq_mul] at eq
  exact ⟨eq,fun enc inj => eq ▸ Fintype.card_le_of_injective enc inj⟩

end SlotTranscript
