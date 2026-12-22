/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Quantifying the new pair-sum relations of a binary cube modulo two

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §4.2.
-/

namespace Finset

private lemma cubeCount (n : ℕ) (P : (Fin 4 → Fin 2) → Prop) [DecidablePred P] :
    Nat.card {x : Fin 4 → Fin n → Fin 2 // ∀ i, P (fun j => x j i)} =
      (Fintype.card {b : Fin 4 → Fin 2 // P b}) ^ n := by
  let e : {x : Fin 4 → Fin n → Fin 2 // ∀ i, P (fun j => x j i)} ≃
      (Fin n → {b : Fin 4 → Fin 2 // P b}) := {
    toFun := fun x i => ⟨fun j => x.1 j i,x.2 i⟩
    invFun := fun g => ⟨fun j i => (g i).1 j, fun i => (g i).2⟩
    left_inv := by intro; rfl
    right_inv := by intro; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; simp

/-- **Pair-sum relations in the Boolean cube before and after reduction.**
Let $n\ge0$ be an integer. Consider ordered quadruples of length-$n$ words on the alphabet
$\{0,1\}$. There are $6^n$ quadruples for which the sum of the first two words equals that
of the last two in $\mathbb Z^n$, and $8^n$ if the sums are compared in $\mathbb F_2^n$.
Thus reduction modulo two, though one-to-one on words and preserving all integer sum
relations, creates additional relations whenever $n>0$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §4.2, p. 18, example before Lemma 4.3. The two exact counts are derived here. -/
public theorem boolean_cube_reduction_relation_counts (n : ℕ) :
    Nat.card {x : Fin 4 → Fin n → Fin 2 // ∀ i, ((x 0 i).val : ℤ) + (x 1 i).val =
      (x 2 i).val + (x 3 i).val} = 6 ^ n ∧
    Nat.card {x : Fin 4 → Fin n → Fin 2 // ∀ i, ((x 0 i).val : ZMod 2) + (x 1 i).val =
      (x 2 i).val + (x 3 i).val} = 8 ^ n := by
  let P (b : Fin 4 → Fin 2) := ((b 0).val : ℤ) + (b 1).val = (b 2).val + (b 3).val
  let Q (b : Fin 4 → Fin 2) := ((b 0).val : ZMod 2) + (b 1).val = (b 2).val + (b 3).val
  have hP := cubeCount n P
  have hQ := cubeCount n Q
  have hp : Fintype.card {b // P b} = 6 := by decide
  have hq : Fintype.card {b // Q b} = 8 := by decide
  exact ⟨hP.trans (congrArg (· ^ n) hp),hQ.trans (congrArg (· ^ n) hq)⟩

/-- **Reduction modulo two does not reflect pair sums on a nonempty binary cube.**
For $n>0$, the map from integer words of length $n$ with entries zero or one to all words
in $\mathbb F_2^n$ given by reduction modulo two is a Freiman homomorphism of order two, but
not a Freiman isomorphism of order two. The latter would also have to reflect pair sums.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §4.2, p. 18, example before Lemma 4.3. -/
public theorem boolean_cube_reduction_not_freiman_iso (n : ℕ) (hn : 0 < n) :
    let A := {x : Fin n → ℤ | ∀ i, x i = 0 ∨ x i = 1}
    let f := fun (x : Fin n → ℤ) (i : Fin n) => (x i : ZMod 2)
    IsAddFreimanHom 2 A Set.univ f ∧ ¬ IsAddFreimanIso 2 A Set.univ f := by
  intro A f; constructor
  · apply isAddFreimanHom_two.mpr; refine ⟨Set.mapsTo_univ ..,?_⟩
    intro a _ b _ c _ d _ he; funext i
    have hi := congrFun he i
    change a i + b i = c i + d i at hi
    simpa only [f, Pi.add_apply, Int.cast_add] using congrArg (Int.cast : ℤ → ZMod 2) hi
  · intro iso
    have oneA : (fun _ : Fin n => (1 : ℤ)) ∈ A := fun _ => Or.inr rfl
    have zeroA : (fun _ : Fin n => (0 : ℤ)) ∈ A := fun _ => Or.inl rfl
    have h := (isAddFreimanIso_two.mp iso).2 _ oneA _ oneA _ zeroA _ zeroA
    have e := h.mp (by funext _; change ((1 : ℤ) : ZMod 2) + 1 = 0+0; decide)
    have he := congrFun e ⟨0,hn⟩
    exact (by decide : ¬(1+1 : ℤ) = 0+0) he

end Finset
