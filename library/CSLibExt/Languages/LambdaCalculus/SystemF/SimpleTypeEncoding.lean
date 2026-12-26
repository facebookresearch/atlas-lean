/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Unification.Basic
public import Mathlib.Computability.Primrec.Basic

/-!
# Numbering simple types

A simple type is represented by a unification term over the empty type of constants,
`Term Empty`: a type variable `var x` with `x : ℕ`, or an arrow `node σ τ` between two simple
types. This module numbers simple types by a bijection with `ℕ`, through which algorithms read
them: the type variable `x` has code `2 * x`, and the arrow between types of codes `a` and `b` has
code `2 * Nat.pair a b + 1`.

## Main definitions

* `Term.encodeSimple`, `Term.decodeSimple`: the code of a simple type, and the simple type of a
  natural number.
* `Term.instDenumerableEmpty`: the two are inverse bijections, so simple types are denumerable,
  and so `Primcodable`.

## Implementation notes

Every natural number codes exactly one simple type: even numbers code type variables and odd
numbers code arrows. The code of a type is also the code, for the encodings of sums and pairs, of
the type's unfolding into either a variable index or the pair of its two sides. The constructors
are primitive recursive (`Term.primrec_var`, `Term.primrec₂_node`), and the root and the sides of
a type are read off its code by arithmetic (its parity, its half and `Nat.unpair`), so the
numbering is effective in both directions.
-/

@[expose] public section

namespace Cslib.Unification.Term

/-- **Code of a simple type.** A simple type is a type variable $x \in \mathbb{N}$ or an arrow
$\sigma \to \tau$ between two simple types. The code of a simple type is the natural number
defined by recursion: the type variable $x$ has code $2x$, and the arrow $\sigma \to \tau$ has code
$2\langle a, b\rangle + 1$, where $a$ and $b$ are the codes of $\sigma$ and $\tau$ and
$\langle a, b\rangle$ is the pairing of natural numbers equal to $b^2 + a$ if $a < b$ and to
$a^2 + a + b$ otherwise.

Source: introduced here. -/
def encodeSimple : Term Empty → ℕ
  | var x => 2 * x
  | const c => c.elim
  | node l r => 2 * Nat.pair l.encodeSimple r.encodeSimple + 1

/-- **Simple type of a natural number.** A simple type is a type variable $x \in \mathbb{N}$ or an
arrow $\sigma \to \tau$ between two simple types. The simple type of a natural number $n$ is
defined by strong recursion: for even $n$ it is the type variable $n/2$, and for odd $n$ it is the
arrow $\sigma \to \tau$, where $\sigma$ and $\tau$ are the simple types of $a$ and $b$ and
$(a, b)$ is the unique pair of natural numbers with $\langle a, b\rangle = (n - 1)/2$, for the
pairing $\langle a, b\rangle$ equal to $b^2 + a$ if $a < b$ and to $a^2 + a + b$ otherwise.

Source: introduced here. -/
def decodeSimple (n : ℕ) : Term Empty :=
  if h : n % 2 = 0 then var (n / 2)
  else node (decodeSimple (n / 2).unpair.1) (decodeSimple (n / 2).unpair.2)
termination_by n
decreasing_by
  · exact (Nat.unpair_left_le _).trans_lt (by omega)
  · exact (Nat.unpair_right_le _).trans_lt (by omega)

-- Decoding the code of a simple type gives the type back.
theorem decodeSimple_encodeSimple : ∀ t : Term Empty, decodeSimple t.encodeSimple = t
  | var x => by
    rw [encodeSimple, decodeSimple, dite_eq_left (by omega)]
    congr 1
    omega
  | const c => c.elim
  | node l r => by
    have hhalf : (2 * Nat.pair l.encodeSimple r.encodeSimple + 1) / 2 =
        Nat.pair l.encodeSimple r.encodeSimple := by omega
    rw [encodeSimple, decodeSimple, dite_eq_right (by omega), hhalf, Nat.unpair_pair,
      decodeSimple_encodeSimple l, decodeSimple_encodeSimple r]

-- Every natural number is the code of the simple type it decodes to.
theorem encodeSimple_decodeSimple (n : ℕ) : (decodeSimple n).encodeSimple = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [decodeSimple]
    split_ifs with h
    · rw [encodeSimple]
      omega
    · have hn : n / 2 < n := by omega
      rw [encodeSimple, ih _ ((Nat.unpair_left_le _).trans_lt hn),
        ih _ ((Nat.unpair_right_le _).trans_lt hn), Nat.pair_unpair]
      omega

/-- **Simple types are numbered by the natural numbers.** A simple type is a type variable
$x \in \mathbb{N}$ or an arrow $\sigma \to \tau$ between two simple types. Taking each simple type
to its code is a bijection from the simple types to the natural numbers, whose inverse takes each
natural number to its simple type; algorithms read simple types through it.

Source: derived here. -/
instance instDenumerableEmpty : Denumerable (Term Empty) :=
  Denumerable.mk' ⟨encodeSimple, decodeSimple, decodeSimple_encodeSimple,
    encodeSimple_decodeSimple⟩

-- The encoding of simple types is their code.
theorem encode_eq_encodeSimple (t : Term Empty) : Encodable.encode t = t.encodeSimple := rfl

-- Type variables are primitive recursive in their index.
theorem primrec_var : Primrec (var : ℕ → Term Empty) :=
  Primrec.encode_iff.1 <| (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun _ ↦ rfl

-- The arrow is primitive recursive in its two sides.
theorem primrec₂_node : Primrec₂ (node : Term Empty → Term Empty → Term Empty) :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 1)).of_eq fun _ ↦ rfl

end Cslib.Unification.Term
