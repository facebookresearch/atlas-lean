/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.PowersetCard
public import MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

/-!
# Complementary shuffles

For a simplicial commutative `k`-algebra over a commutative ring `k`, the shuffle product is
graded-commutative. Exchanging blocks of lengths `p` and `q` switches the two projections
and reverses the order of each of the `p * q` pairs of unlike steps.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

/-- The number of steps outside `s` which precede steps inside `s`, counted in pairs. -/
def inversionCount {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 ∉ s ∧ ij.2 ∈ s ∧ ij.1 < ij.2).card

/-- Complementary inversion counts partition all pairs of unlike steps. -/
lemma inversionCount_add_compl {n : ℕ} (s : Finset (Fin n)) :
    inversionCount s + inversionCount sᶜ = s.card * sᶜ.card := by
  let pairs := s ×ˢ sᶜ
  have h₁ : inversionCount s = (pairs.filter fun ij ↦ ij.2 < ij.1).card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    intro ij
    simp [pairs, and_assoc, and_left_comm]
  have h₂ : inversionCount sᶜ = (pairs.filter fun ij ↦ ¬ ij.2 < ij.1).card := by
    apply congrArg Finset.card
    ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not,
      pairs, Finset.mem_product, not_lt]
    by_cases h : ij.1 = ij.2
    · simp [h]
    · simp [le_iff_lt_or_eq, h, and_assoc]
  rw [h₁, h₂, Finset.card_filter_add_card_filter_not, Finset.card_product]

variable {k : Type*} [CommRing k] (A : SAlg k)

/-- The shuffle formula with a separately specified total degree. -/
def shuffleAt {p q n : ℕ} (h : p + q = n)
    (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) : A.obj (.op (.mk n)) :=
  h ▸ rawShuffle A p q x y

/-- With the canonical total degree, `shuffleAt` is the prescribed product. -/
lemma shuffleAt_rfl {p q : ℕ} (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    shuffleAt A rfl x y = rawShuffle A p q x y := rfl

private lemma shuffleAt_sum {p q n : ℕ} (h : p + q = n)
    (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    shuffleAt A h x y = ∑ s : {s : Finset (Fin n) // s.card = p}, (-1 : k) ^ inversionCount s.val •
      (A.map (countProjection s.val s.property).op x *
        A.map (countProjection s.valᶜ (by simp [Finset.card_compl, s.property, ← h])).op y) := by
  subst n
  rfl

/-- Reversing the factors of the shuffle product introduces the Koszul sign. -/
lemma shuffleAt_comm {p q n : ℕ} (h : p + q = n)
    (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    shuffleAt A h x y = (-1 : k) ^ (p * q) • shuffleAt A ((Nat.add_comm q p).trans h) y x := by
  let e : {s : Finset (Fin n) // s.card = p} ≃ {s : Finset (Fin n) // s.card = q} :=
    Set.powersetCard.compl (by simp [← h, Nat.add_comm])
  rw [shuffleAt_sum, shuffleAt_sum, Finset.smul_sum]
  apply Fintype.sum_equiv e
  intro s
  have he : (e s).val = s.valᶜ := rfl
  have hpq : p * q = inversionCount s.val + inversionCount s.valᶜ := by
    simp [inversionCount_add_compl, Finset.card_compl, s.property, ← h]
  have hsign : (-1 : k) ^ (p * q) * (-1) ^ inversionCount (e s).val =
      (-1) ^ inversionCount s.val := by
    rw [hpq, he, pow_add, mul_assoc, ← mul_pow]
    simp
  rw [smul_smul, hsign]
  congr 1
  rw [mul_comm]
  congr 2
  congr 3
  simp [he]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
