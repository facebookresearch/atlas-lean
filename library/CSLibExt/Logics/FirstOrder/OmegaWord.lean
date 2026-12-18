/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# First-order logic of order over infinite words
-/
module

public import CSLibExt.Logics.FirstOrder.OrderWordLanguage
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.ModelTheory.Semantics

/-!
# First-order logic of order over infinite words

An infinite word over a finite alphabet is a first-order structure on its natural-number
positions, with their usual strict order and a unary relation for each letter. Mathlib's
first-order semantics then interprets formulas in this structure under assignments of positions.

## References

- Alexander Rabinovich, *A proof of Kamp's theorem*, Logical Methods in Computer Science
  10(1):14 (2014), §2.1, https://doi.org/10.2168/LMCS-10(1:14)2014.
  The construction specializes the labelled chains of §2.1 to natural-number positions and
  interprets each unary predicate as the positions carrying its letter.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

variable {A : Type*}

/-- **First-order logic of order over infinite words.** For an infinite word $w$ over a finite
alphabet $\Sigma$, the carrier is the natural-number positions starting at $0$. There are no
function symbols. The binary symbol $<$ is interpreted as the usual strict order on positions,
and $P_a$ holds at $i$ exactly when $w(i) = a$. With this structure, `Formula.Realize` under any
assignment $\beta$ sends $x < y$ to $\beta(x) < \beta(y)$ and $P_a(x)$ to $w(\beta(x)) = a$;
it uses Mathlib's usual equality, Boolean connectives, and first-order quantification over
$\mathbb{N}$. This is the word case of Alexander Rabinovich, *A proof of Kamp's theorem*, §2.1. -/
@[instance_reducible]
def omegaWordStructure [Finite A] (w : ωSequence A) : (orderWordLanguage A).Structure ℕ where
  RelMap {n} (r : OrderWordRel A n) :=
    match r with
    | .lt => fun v => v 0 < v 1
    | .letter a => fun v => w (v 0) = a

/-- **Interpretation of strict order.** In the structure of a word $w$ over a finite alphabet,
the binary symbol $<$ holds on a pair of positions precisely when the first is strictly less
than the second. -/
@[simp]
theorem relMap_omegaWord_lt [Finite A] (w : ωSequence A) (v : Fin 2 → ℕ) :
    @Structure.RelMap (orderWordLanguage A) ℕ (omegaWordStructure w) 2 orderWordLt v ↔
      v 0 < v 1 := Iff.rfl

/-- **Interpretation of a letter predicate.** In the structure of a word $w$ over a finite
alphabet, the unary symbol $P_a$ holds at a position precisely when its letter is $a$. -/
@[simp]
theorem relMap_omegaWord_letter [Finite A] (w : ωSequence A) (a : A) (v : Fin 1 → ℕ) :
    @Structure.RelMap (orderWordLanguage A) ℕ (omegaWordStructure w) 1 (orderWordLetter a) v ↔
      w (v 0) = a := Iff.rfl

end Cslib.Logic.FOL
