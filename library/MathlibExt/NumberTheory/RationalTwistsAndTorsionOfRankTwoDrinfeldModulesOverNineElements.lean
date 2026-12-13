/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Rational twists and torsion of rank-two Drinfeld modules over nine elements -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def rep : Fin 3 → Fin 9 :=
  ![0, 1, 4]

private def phi {K : Type} [_i : Field K] (a b z : K) : K :=
  z + a * z ^ 3 + b * z ^ 9

private def orbit {K : Type} [_i : Field K] (e : Fin 9 → K) (r : Fin 3) (t : Fin 9) : Prop :=
  ∃ u : Fin 9, u ≠ 0 ∧ e t = (e u) ^ 2 * e (rep r)

private def invJ {K : Type} [_i : Field K] (e : Fin 9 → K) (h : Fin 3 × Fin 8) : K :=
  (e (rep h.1)) ^ 4 / e h.2.succ

private def ker {K : Type} [_i : Field K] [_j : DecidableEq K] (e : Fin 9 → K)
    (h : Fin 3 × Fin 8) : ℕ :=
  (univ.filter (fun t : Fin 9 ↦ phi (e (rep h.1)) (e h.2.succ) (e t) = 0)).card

private structure E where
  v : Fin 9
  deriving DecidableEq, Fintype

private def en : Fin 9 ≃ E :=
  ⟨E.mk, E.v, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance zE : Zero E :=
  ⟨⟨0⟩⟩

private instance oE : One E :=
  ⟨⟨1⟩⟩

private def sums : Fin 9 → Fin 9 → Fin 9 := fun i j ↦
  Fin.ofNat 9
    ((((![36344967696, 28038217761, 31814013186, 8867243331, 560493396, 4336288821,
              22601074806, 14294324871, 18070120296] :
            Fin 9 → ℕ)
          i) >>>
        (4 * j.val)) %
      16)

private def prods : Fin 9 → Fin 9 → Fin 9 := fun i j ↦
  Fin.ofNat 9
    ((((![0, 36344967696, 18580267296, 31164016176, 13540677696, 10270902096, 23660532576,
              5240931696, 26124448896] :
            Fin 9 → ℕ)
          i) >>>
        (4 * j.val)) %
      16)

private def negs : Fin 9 → Fin 9 :=
  ![0, 2, 1, 6, 8, 7, 3, 5, 4]

private def invs : Fin 9 → Fin 9 :=
  ![0, 1, 2, 6, 5, 4, 3, 8, 7]

private instance aE : Add E :=
  ⟨fun a b ↦ ⟨sums a.v b.v⟩⟩

private instance mE : Mul E :=
  ⟨fun a b ↦ ⟨prods a.v b.v⟩⟩

private instance nE : Neg E :=
  ⟨fun a ↦ ⟨negs a.v⟩⟩

private instance iE : Inv E :=
  ⟨fun a ↦ ⟨invs a.v⟩⟩

private instance fieldE : Field E := by
  apply Field.ofMinimalAxioms
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩; revert a b; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · exact ⟨0, 1, by decide⟩

private theorem realize (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 9) :
    Nonempty (E ≃+* K) :=
  ⟨FiniteField.ringEquivOfCardEq (K := E) (K' := K) (by rw [h]; decide)⟩

private theorem resultE :
    en 0 = 0 ∧
      en 1 = 1 ∧
        (en 3) ^ 2 = -1 ∧
          en 4 = 1 + en 3 ∧
            (∀ u : Fin 9, u ≠ 0 → (en u) ^ 8 = 1) ∧
              (∀ t : Fin 9, ∃! r : Fin 3, orbit en r t) ∧
                (∀ r : Fin 3,
                    (univ.filter
                          (fun t : Fin 9 ↦
                            (∃ u : Fin 9, u ≠ 0 ∧ en t = (en u) ^ 2 * en (rep r)))).card =
                      (![1, 4, 4] : Fin 3 → ℕ) r) ∧
                  (∀ r : Fin 3,
                      (univ.filter
                            (fun u : Fin 9 ↦
                              u ≠ 0 ∧ en (rep r) = (en u) ^ 2 * en (rep r))).card =
                        (![8, 2, 2] : Fin 3 → ℕ) r) ∧
                    (∀ i : Fin 9,
                        (univ.filter (fun h : Fin 3 × Fin 8 ↦ invJ en h = en i)).card =
                          if i = 0 then 8 else 2) ∧
                      (∀ i : Fin 3,
                          (univ.filter
                                (fun h : Fin 3 × Fin 8 ↦
                                  ker en h = (![1, 3, 9] : Fin 3 → ℕ) i)).card =
                            (![16, 7, 1] : Fin 3 → ℕ) i) ∧
                        (∀ h : Fin 3 × Fin 8,
                          ker en h = 9 ↔ en (rep h.1) = 0 ∧ en h.2.succ = -1) := by
  exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, by unfold ExistsUnique orbit; decide +kernel, by decide +kernel, by
      decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Rational twists and torsion of rank-two Drinfeld modules over nine elements**

Over the field of nine elements write $i^2=-1$. For a rank-two Drinfeld module for
$\mathbb F_3[T]$ over $\mathbb F_9$ with characteristic map $T\mapsto1$, the element $T$
acts by $P(X)=X+aX^3+bX^9$, where $b\ne0$. Scaling by $u\ne0$ takes
$(a,b)$ to $(u^2a,u^8b)$. For each of the eight values of $b$, the representatives
have $a=0,1,1+i$; their orbit sizes are $1,4,4$ and stabilizer sizes $8,2,2$.
There are eight rational classes above $j=a^4/b=0$ and two above every other value.
In the 24 classes the equation $P(z)=0$ has one, three, or nine rational solutions
with respective multiplicities $16,7,1$. Only $(a,b)=(0,-1)$ has nine solutions.

Source: Bjorn Poonen, [Introduction to Drinfeld modules](https://math.mit.edu/~poonen/papers/drinfeld.pdf#page=17),
Example 4.1, p. 9, and §7.2, p. 17, on scaling and the invariant. The rational classes
and torsion counts over nine elements are derived here. -/
public theorem rational_twists_and_torsion_of_rank_two_drinfeld_modules_over_nine_elements :
    let rep : Fin 3 → Fin 9 := ![0, 1, 4]
    let phi {K : Type} [_i : Field K] (a b z : K) : K := z + a * z ^ 3 + b * z ^ 9
    let orbit {K : Type} [_i : Field K] (e : Fin 9 → K) (r : Fin 3) (t : Fin 9) : Prop :=
      ∃ u : Fin 9, u ≠ 0 ∧ e t = (e u) ^ 2 * e (rep r)
    let invJ {K : Type} [_i : Field K] (e : Fin 9 → K) (h : Fin 3 × Fin 8) : K :=
      (e (rep h.1)) ^ 4 / e h.2.succ
    let ker {K : Type} [_i : Field K] [_j : DecidableEq K] (e : Fin 9 → K)
      (h : Fin 3 × Fin 8) : ℕ :=
      (univ.filter (fun t : Fin 9 ↦ phi (e (rep h.1)) (e h.2.succ) (e t) = 0)).card
    ∀ (K : Type) [_i : Field K] [_j : Fintype K] [_d : DecidableEq K],
      Fintype.card K = 9 →
        ∃ e : Fin 9 ≃ K,
          e 0 = 0 ∧
            e 1 = 1 ∧
              (e 3) ^ 2 = -1 ∧
                e 4 = 1 + e 3 ∧
                  (∀ u : Fin 9, u ≠ 0 → (e u) ^ 8 = 1) ∧
                    (∀ t : Fin 9, ∃! r : Fin 3, orbit e r t) ∧
                      (∀ r : Fin 3,
                          (univ.filter
                                (fun t : Fin 9 ↦
                                  (∃ u : Fin 9, u ≠ 0 ∧ e t = (e u) ^ 2 * e (rep r)))).card =
                            (![1, 4, 4] : Fin 3 → ℕ) r) ∧
                        (∀ r : Fin 3,
                            (univ.filter
                                  (fun u : Fin 9 ↦
                                    u ≠ 0 ∧ e (rep r) = (e u) ^ 2 * e (rep r))).card =
                              (![8, 2, 2] : Fin 3 → ℕ) r) ∧
                          (∀ i : Fin 9,
                              (univ.filter (fun h : Fin 3 × Fin 8 ↦ invJ e h = e i)).card =
                                if i = 0 then 8 else 2) ∧
                            (∀ i : Fin 3,
                                (univ.filter
                                      (fun h : Fin 3 × Fin 8 ↦
                                        ker e h = (![1, 3, 9] : Fin 3 → ℕ) i)).card =
                                  (![16, 7, 1] : Fin 3 → ℕ) i) ∧
                              (∀ h : Fin 3 × Fin 8,
                                ker e h = 9 ↔ e (rep h.1) = 0 ∧ e h.2.succ = -1) := by
  intro rep phi orbit invJ ker K _ _ _ hK; obtain ⟨f⟩ := realize K hK;
  refine ⟨en.trans f.toEquiv, ?_⟩
  have negOne (x : E) : f x = -1 ↔ x = -1 := by
    rw [← map_one f, ← map_neg, f.injective.eq_iff]
  have plusOne (x y : E) : f x = 1 + f y ↔ x = 1 + y := by
    rw [← map_one f, ← map_add, f.injective.eq_iff]
  dsimp only [rep, orbit, phi, invJ, ker]
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, phi, invJ,
    ker, ← map_pow, ← map_div₀, ← map_mul, ← map_add, map_eq_zero,
    EmbeddingLike.apply_eq_iff_eq, f.map_eq_one_iff, negOne, plusOne]
  have hh := resultE
  simp only [MetaMathlibExt.orbit, MetaMathlibExt.ker, MetaMathlibExt.phi,
    MetaMathlibExt.invJ, MetaMathlibExt.rep] at hh
  convert! hh using 45

end MetaMathlibExt
