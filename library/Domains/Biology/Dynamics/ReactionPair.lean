/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic

/-!
# Ordered sums of reactions

Multiplication denotes firing the left reaction first. Natural subtraction is the positive
part of the corresponding integer difference. The quotient by net gain, unlike the original
monoid, is a group.
-/

@[expose] public section

namespace ReactionNetworkAlgebra

/-- A reaction on species `S` is an ordered pair of nonnegative integer count vectors: the
input consumed and the output produced. Identity reactions are allowed in the monoid.

Sources: Hoessly, Wiuf and Xia, *On the sum of chemical reactions*, arXiv:2105.04353, §2. -/
@[ext] structure ReactionPair (S : Type*) where
  /-- The input count of each species.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.1. -/
  input : S → ℕ
  /-- The output count of each species.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.1. -/
  output : S → ℕ

namespace ReactionPair

/-- Ordered composition: the input of `r * s` is the input of `r` plus any deficit for `s`;
its output is the output of `s` plus the surplus left by `r`.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.1 and Proposition 2.2. -/
instance instMonoid {S : Type*} : Monoid (ReactionPair S) where
  one := ⟨0, 0⟩
  mul r s := ⟨fun i => r.input i + (s.input i - r.output i),
    fun i => s.output i + (r.output i - s.input i)⟩
  one_mul r := by
    apply ReactionPair.ext <;> funext i
    · change 0 + (r.input i - 0) = r.input i
      omega
    · change r.output i + (0 - r.input i) = r.output i
      omega
  mul_one r := by
    apply ReactionPair.ext <;> funext i
    · change r.input i + (0 - r.output i) = r.input i
      omega
    · change 0 + (r.output i - 0) = r.output i
      omega
  mul_assoc r s t := by
    apply ReactionPair.ext <;> funext i
    · change r.input i + (s.input i - r.output i) +
        (t.input i - (s.output i + (r.output i - s.input i))) =
        r.input i + (s.input i + (t.input i - s.output i) - r.output i)
      omega
    · change t.output i + (s.output i + (r.output i - s.input i) - t.input i) =
        t.output i + (s.output i - t.input i) +
          (r.output i - (s.input i + (t.input i - s.output i)))
      omega

/-- With at least one species, production followed by consumption need not equal consumption
followed by production.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 2.2 (`n` positive). -/
theorem exists_mul_ne_mul {S : Type*} [Nonempty S] : ∃ r s : ReactionPair S, r * s ≠ s * r := by
  obtain ⟨i⟩ := ‹Nonempty S›
  refine ⟨⟨0, fun _ => 1⟩, ⟨fun _ => 1, 0⟩, fun h => ?_⟩
  have : (0 : ℕ) = 1 := congrArg (fun (r : ReactionPair S) => r.input i) h
  contradiction

/-- Net gain is output minus input in each integer coordinate. It sends ordered composition
to addition and the empty reaction to zero (written multiplicatively in the codomain).

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 2.4(i). -/
def gain {S : Type*} : ReactionPair S →* Multiplicative (S → ℤ) where
  toFun r := Multiplicative.ofAdd fun i => (r.output i : ℤ) - r.input i
  map_one' := rfl
  map_mul' r s := by
    apply funext
    intro i
    change ((s.output i + (r.output i - s.input i) : ℕ) : ℤ) -
      (r.input i + (s.input i - r.output i) : ℕ) = _ + _
    change _ = ((r.output i : ℤ) - r.input i) + ((s.output i : ℤ) - s.input i)
    omega

/-- A state covers the input of a composite iff it covers the first input and its integer
count vector after the first net gain covers the second input.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 2.4(ii). -/
theorem input_mul_le_iff {S : Type*} (r s : ReactionPair S) (x : S → ℕ) :
    (r * s).input ≤ x ↔ r.input ≤ x ∧ ∀ i, (s.input i : ℤ) ≤ x i + (gain r).toAdd i := by
  change (∀ i, r.input i + (s.input i - r.output i) ≤ x i) ↔
    (∀ i, r.input i ≤ x i) ∧ ∀ i, (s.input i : ℤ) ≤ x i + ((r.output i : ℤ) - r.input i)
  constructor
  · intro h
    exact ⟨fun i => by have := h i; omega, fun i => by have := h i; omega⟩
  · rintro ⟨h, h'⟩ i
    have := h i
    have := h' i
    omega

/-- The input threshold in a coordinate is the larger of the first input and the two input
counts added together less the first output (using truncated subtraction).

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, proof of Proposition 2.4(ii). -/
theorem input_mul_eq_max {S : Type*} (r s : ReactionPair S) (i : S) :
    (r * s).input i = max (r.input i) (r.input i + s.input i - r.output i) := by
  change r.input i + (s.input i - r.output i) = _
  omega

/-- A pair without catalytic species is componentwise least among all pairs having its net
gain: in each coordinate at least one of its input and output counts is zero.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, proof of Theorem 3.5. -/
theorem le_of_gain_eq_of_no_catalysts {S : Type*} (r s : ReactionPair S)
    (hc : ∀ i, r.input i = 0 ∨ r.output i = 0) (hg : gain r = gain s) :
    r.input ≤ s.input ∧ r.output ≤ s.output := by
  change (∀ i, r.input i ≤ s.input i) ∧ (∀ i, r.output i ≤ s.output i)
  constructor <;> intro i <;>
    have e := congrArg (fun (z : Multiplicative (S → ℤ)) => z.toAdd i) hg <;>
    change (r.output i : ℤ) - r.input i = (s.output i : ℤ) - s.input i at e <;>
    rcases hc i with h | h <;> omega

/-- The net gain and the set of possible initial states determine the ordered sum uniquely:
any pair satisfying the additive gain and two-step enabling conditions is the composite.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Proposition 2.4. -/
theorem eq_mul_of_gain_of_enabled {S : Type*} (r s t : ReactionPair S)
    (hg : gain t = gain r * gain s)
    (he : ∀ x : S → ℕ, t.input ≤ x ↔ r.input ≤ x ∧
      ∀ i, (s.input i : ℤ) ≤ x i + (gain r).toAdd i) : t = r * s := by
  have e (x) : t.input ≤ x ↔ (r * s).input ≤ x := (he x).trans (input_mul_le_iff r s x).symm
  have hi : t.input = (r * s).input := le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
  apply ReactionPair.ext hi
  funext i
  rw [← map_mul] at hg
  have h := congrArg (fun (z : Multiplicative (S → ℤ)) => z.toAdd i) hg
  change (t.output i : ℤ) - t.input i = ((r * s).output i : ℤ) - (r * s).input i at h
  have := congrFun hi i
  omega

/-- The quotient identifying two reactions exactly when their net gains agree is isomorphic,
with its induced product, to the additive group of integer vectors on the species.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Definition 2.5 identifies reactions with equal
net gain, and Theorem 2.6 proves that the quotient is a commutative group. The explicit
isomorphism with integer vectors, sending each reaction class to its net gain, is derived here. -/
def gainQuotientEquiv {S : Type*} : (Con.ker (gain (S := S))).Quotient ≃* Multiplicative (S → ℤ) :=
  Con.quotientKerEquivOfRightInverse gain
    (fun g => ⟨fun i => (-g.toAdd i).toNat, fun i => (g.toAdd i).toNat⟩) (by
      intro g
      apply funext
      intro i
      change ((g.toAdd i).toNat : ℤ) - (-g.toAdd i).toNat = g.toAdd i
      omega)

/-- The product inherited from ordered reaction composition gives the net-gain quotient a
commutative group structure, with inversion corresponding to negation of integer vectors.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, Theorem 2.6. -/
instance instCommGroupGainQuotient {S : Type*} : CommGroup (Con.ker (gain (S := S))).Quotient where
  inv x := gainQuotientEquiv.symm ((gainQuotientEquiv x)⁻¹)
  inv_mul_cancel x := by apply gainQuotientEquiv.injective; simp
  mul_comm x y := by apply gainQuotientEquiv.injective; simp [mul_comm]

/-- Reverse a reaction by exchanging its input and output. This is not a group inverse in
the reaction monoid.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §2, immediately before Corollary 2.8. -/
def reverse {S : Type*} (r : ReactionPair S) : ReactionPair S := ⟨r.output, r.input⟩

/-- For a reaction `r` followed by its reverse, the composite has input and output both equal to
`r.input`, so it fixes every state that enables it.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §2, immediately before Corollary 2.8. -/
theorem mul_reverse {S : Type*} (r : ReactionPair S) : r * r.reverse = ⟨r.input, r.input⟩ := by
  apply ReactionPair.ext <;> funext i <;> change _ + (_ - _) = _ <;> simp [reverse]

/-- Reversing the composite is the same as firing the two reverses in opposite order.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §2, immediately before Corollary 2.8. -/
theorem reverse_mul {S : Type*}
    (r s : ReactionPair S) : (r * s).reverse = s.reverse * r.reverse := rfl

/-- Reversal of a finite ordered sum reverses the order and swaps every input and output.
This includes the empty list.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §2, immediately before Corollary 2.8. -/
theorem reverse_prod {S : Type*} (l : List (ReactionPair S)) :
    l.prod.reverse = (l.map reverse).reverse.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.prod_cons, reverse_mul, ih, List.prod_append]

end ReactionPair

end ReactionNetworkAlgebra
