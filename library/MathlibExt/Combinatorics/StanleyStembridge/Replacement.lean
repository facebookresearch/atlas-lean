/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Relabel
public import Mathlib.Algebra.Module.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Replacing a bicolored graph by unions of complete rows

For a modular invariant unchanged by separate permutations of the two classes, the matching
probabilities give its coordinates in terms of the values on unions of complete rows.

## References

* [M. Guay-Paquet, *A modular relation for the chromatic symmetric functions of (3+1)-free
  posets* (Proposition 4.1)][guayPaquet2013modular].
-/

namespace StanleyStembridge.Bicolored

variable {m n : ℕ}

/-- The first `k` vertices in a class of size `m`, for `0 ≤ k ≤ m`. -/
public def firstRows (k : Fin (m + 1)) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb (Nat.le_of_lt_succ k.isLt))

private theorem card_firstRows (k : Fin (m + 1)) : (firstRows k).card = k := by simp [firstRows]

private def diagonal (h : m ≤ n) (k : Fin (m + 1)) : Finset (Fin m × Fin n) :=
  (firstRows k).image fun i => (i, Fin.castLE h i)

private theorem diagonal_spec (h : m ≤ n) (k : Fin (m + 1)) :
    Set.InjOn Prod.fst (diagonal h k : Set (Fin m × Fin n)) ∧
    Set.InjOn Prod.snd (diagonal h k : Set (Fin m × Fin n)) ∧ (diagonal h k).card = k := by
  have form {a : Fin m × Fin n} (ha : a ∈ diagonal h k) : a.2 = Fin.castLE h a.1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
  refine ⟨fun a ha b hb he => Prod.ext he (by rw [form ha, form hb, he]), ?_, ?_⟩
  · intro a ha b hb he
    have hx := (form ha).symm.trans (he.trans (form hb))
    exact Prod.ext ((Fin.castLEEmb h).injective hx) he
  · exact (Finset.card_image_of_injective _ fun _ _ h' => congrArg Prod.fst h').trans
      (card_firstRows k)

private def Symmetric {A : Type*} (F : Finset (Fin m × Fin n) → A) : Prop :=
  ∀ r s G, F (relabel r s G) = F G

private theorem determined_by_diagonal {A : Type*} [Add A] [IsRightCancelAdd A] (h : m ≤ n)
    {F H : Finset (Fin m × Fin n) → A} (hF : IsModular F) (hH : IsModular H)
    (sF : Symmetric F) (sH : Symmetric H) (he : ∀ k, F (diagonal h k) = H (diagonal h k)) :
    F = H := by
  apply eq_of_agree_on_matchings hF hH
  intro G h₁ h₂
  have hcard : G.card ≤ m := by
    rw [← Finset.card_image_of_injOn h₁]
    simpa using Finset.card_le_univ (G.image Prod.fst)
  let k : Fin (m + 1) := ⟨G.card, by omega⟩
  obtain ⟨hd₁, hd₂, hd⟩ := diagonal_spec h k
  obtain ⟨r, s, hrs⟩ := exists_relabel_of_matching_card_eq h₁ h₂ hd₁ hd₂ hd.symm
  rw [← sF r s G, ← sH r s G, hrs, he k]

private noncomputable def interpolate (x : Fin (m + 1) → ℚ) (G : Finset (Fin m × Fin n)) : ℚ :=
  ∑ k : Fin (m + 1), matchingProbability G k * x k

private theorem interpolate_symmetric (x : Fin (m + 1) → ℚ) :
    Symmetric (interpolate (n := n) x) := by
  intro r s G
  simp only [interpolate, matchingProbability_relabel]

private theorem interpolate_modular (x : Fin (m + 1) → ℚ) : IsModular (interpolate (n := n) x) := by
  rw [IsModular]
  intro G a _ b _ hab hs
  simp only [interpolate, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← add_mul, ← add_mul, matchingProbability_modular G hab hs]

private theorem interpolate_rows (h : m ≤ n) (x : Fin (m + 1) → ℚ) (j : Fin (m + 1)) :
    interpolate x (firstRows j ×ˢ (Finset.univ : Finset (Fin n))) = x j := by
  classical
  simp [interpolate, matchingProbability_rows h, card_firstRows, ← Fin.ext_iff, ite_mul]

private noncomputable def sampleDiagonal (h : m ≤ n) :
    (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun x j := interpolate x (diagonal h j)
  map_add' x y := by ext; simp [interpolate, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [interpolate, Finset.mul_sum, mul_left_comm]

private theorem sampleDiagonal_surjective (h : m ≤ n) : Function.Surjective (sampleDiagonal h) := by
  apply LinearMap.injective_iff_surjective.mp
  intro x y he
  have hxy := determined_by_diagonal h (interpolate_modular x) (interpolate_modular y)
    (interpolate_symmetric x) (interpolate_symmetric y) (congrFun he)
  funext j
  simpa only [interpolate_rows h] using congrFun hxy (firstRows j ×ˢ (Finset.univ : Finset (Fin n)))

private theorem scalar_replacement (h : m ≤ n) (F : Finset (Fin m × Fin n) → ℚ)
    (hm : IsModular F) (hs : Symmetric F) (G : Finset (Fin m × Fin n)) :
    F G = ∑ k : Fin (m + 1), matchingProbability G k * F (firstRows k ×ˢ Finset.univ) := by
  obtain ⟨x, hx⟩ := sampleDiagonal_surjective h fun k => F (diagonal h k)
  have hF := determined_by_diagonal h (interpolate_modular x) hm (interpolate_symmetric x) hs
    (congrFun hx)
  have hrows (k : Fin (m + 1)) : x k = F (firstRows k ×ˢ Finset.univ) := by
    simpa only [interpolate_rows h] using congrFun hF (firstRows k ×ˢ Finset.univ)
  simpa only [interpolate, hrows] using (congrFun hF G).symm

/-- For `m ≤ n`, any modular invariant of bicolored graphs with values in a rational vector
space, unchanged by relabeling the two classes separately, is the convex combination of its
values on unions of complete rows with the uniform maximum-matching probabilities as weights. -/
public theorem convex_replacement {A : Type*} [AddCommGroup A] [Module ℚ A] (h : m ≤ n)
    (F : Finset (Fin m × Fin n) → A) (hm : IsModular F) (hs : ∀ r s G, F (relabel r s G) = F G)
    (G : Finset (Fin m × Fin n)) :
    F G = ∑ k : Fin (m + 1), matchingProbability G k • F (firstRows k ×ˢ Finset.univ) := by
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro L
  change L (F G) = L _
  have hmL : IsModular (L ∘ F) := by
    intro S a ha b hb hab hh
    simpa only [Function.comp_apply, map_add] using congrArg L (hm S a ha b hb hab hh)
  simpa only [map_sum, map_smul, smul_eq_mul, Function.comp_apply] using
    scalar_replacement h (L ∘ F) hmL (fun r s S => congrArg L (hs r s S)) G

end StanleyStembridge.Bicolored
