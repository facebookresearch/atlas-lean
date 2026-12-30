/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Pi
import Mathlib.Basic.Unique

/-!
# Finite products of commutative rings

The factors can differ and need not be nontrivial. The tuple type uses the existing pointwise
ring structure and the coordinate maps are Mathlib's evaluation homomorphisms.
-/

namespace ProductRings

universe u v

/-- A tuple in a family of $t$ types has one entry in each $A_i$, indexed from zero by `Fin t`.
For commutative rings with identity this is the carrier of their product under `Pi.commRing`.
Addition and multiplication act coordinatewise, zero and one are the tuples of zeros and ones,
and `Pi.evalRingHom` selects the indicated entry. With no factors the only tuple is empty.

Source: [The Stacks Project Authors, *The Stacks Project* (2026 online edition,
Lemma 10.25.4, Tag 02LX)][stacks-project] (not read; unverified). -/
public abbrev Tuples {t : ℕ} (A : Fin t → Type u) := ∀ i, A i

/-- For any $t$ commutative rings with identity, addition, multiplication, zero and one in the
product are coordinatewise (`Pi.add_apply`, `Pi.mul_apply`, `Pi.zero_apply`, `Pi.one_apply`).
The projection to $A_i$ takes a tuple to its $i$th entry (`Pi.evalRingHom_apply`).

For every commutative ring $B$ with identity there is a unique unital ring homomorphism from
$B$ to the product with any prescribed family of unital ring homomorphisms $B → A_i$ as
components. This follows here from `RingHom.pi`, `RingHom.ext`, `funext` and `RingHom.congr_fun`.
If $t = 0$, the product is a singleton, $0 = 1$ and every tuple equals zero by `Fin.isEmpty`,
`Pi.uniqueOfIsEmpty`, `Unique.instSubsingleton` and `Subsingleton.elim`.

Source: [The Stacks Project Authors, *The Stacks Project* (2026 online edition, Lemma 10.25.4,
Tag 02LX, for the product and coordinate map)][stacks-project] (not read; unverified). -/
public theorem rules {t : ℕ} (A : Fin t → Type u) [∀ i, CommRing (A i)] :
    (∀ (a b : Tuples A) i, (a + b) i = a i + b i ∧ (a * b) i = a i * b i ∧
      (0 : Tuples A) i = 0 ∧ (1 : Tuples A) i = 1 ∧ Pi.evalRingHom A i a = a i) ∧
    (∀ (B : Type v) [CommRing B] (f : ∀ i, B →+* A i), ∃! g : B →+* Tuples A,
      ∀ i, (Pi.evalRingHom A i).comp g = f i) ∧
    (t = 0 → Subsingleton (Tuples A) ∧ (0 : Tuples A) = 1 ∧ ∀ x : Tuples A, x = 0) := by
  refine ⟨fun a b i ↦ ⟨Pi.add_apply a b i, Pi.mul_apply a b i, Pi.zero_apply i, Pi.one_apply i,
    Pi.evalRingHom_apply A i a⟩, ?_, ?_⟩
  · intro B _ f
    refine ⟨RingHom.pi f, fun _ ↦ rfl, ?_⟩
    intro g hg
    exact RingHom.ext fun b ↦ funext fun i ↦ RingHom.congr_fun (hg i) b
  · rintro rfl
    exact ⟨inferInstance, Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

end ProductRings
