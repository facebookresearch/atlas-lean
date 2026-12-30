/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Cuts
public import Mathlib.Data.Matrix.Mul

/-!
# Shuffle multiplication as matrix multiplication

For an input of degree `p`, the entry indexed by `S, T` is zero unless `S ⊆ T` and
`|(T ∖ S)| = p`. When these conditions hold, the entry pulls the input back along the projection
counting `T ∖ S`. Its sign is `(-1)` raised to the number of ordered pairs `(s, d)` with
`s ∈ S`, `d ∈ T ∖ S`, and `d < s`. Matrix multiplication sums over intermediate subsets,
retaining each shuffle, its sign and its composite simplex projections.
-/

public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

variable {k : Type*} [CommRing k] (A : SAlg k)

/-- The matrix of all signed pullbacks of a homogeneous simplex in total degree `n`. -/
def shuffleMatrix (n : ℕ) {p : ℕ} (x : A.obj (.op (.mk p))) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) (A.obj (.op (.mk n))) :=
  fun S T ↦ if h : S ⊆ T ∧ (T \ S).card = p then
    (-1) ^ crossings S (T \ S) * A.map (countProjection (T \ S) h.2).op x else 0

private lemma crossing_cut {m n : ℕ} (S T : Finset (Fin n)) (h : (T \ S).card = m)
    (hst : S ⊆ T) (s : Finset (Fin m)) :
    crossings S (T \ S) + inversionCount s =
      crossings S (cut S T h s \ S) + crossings (cut S T h s) (T \ cut S T h s) := by
  let U := cut S T h s
  obtain ⟨hsu, hut⟩ := cut_subsets S T h hst s
  have hab : Disjoint (U \ S) (T \ U) := Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
  have h₁ := crossings_union_right S hab.symm
  rw [Finset.sdiff_union_sdiff_cancel hut hsu] at h₁
  have h₂ := crossings_union_left (T \ U) (Finset.disjoint_sdiff (s := S) (t := U))
  rw [Finset.union_sdiff_of_subset hsu] at h₂
  have h₃ : crossings (U \ S) (T \ U) = inversionCount s := by
    dsimp only [U]
    rw [cut_sdiff_left, right_sdiff_cut, crossings_map, crossings_compl]
  dsimp only [U] at *
  omega

private lemma map_refine {m n p : ℕ} (t : Finset (Fin n)) (h : t.card = m)
    (s : Finset (Fin m)) (hs : s.card = p) (x : A.obj (.op (.mk p))) :
    A.map (countProjection t h).op (A.map (countProjection s hs).op x) =
      A.map (countProjection (s.map (t.orderEmbOfFin h).toEmbedding) (by simpa using hs)).op x := by
  have he := congrArg (fun f ↦ A.map f.op) (countProjection_refine t h s hs)
  rw [op_comp, A.map_comp] at he
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x

private lemma matrix_cut {p q n : ℕ} (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q)))
    (S T : Finset (Fin n)) (hst : S ⊆ T) (h : (T \ S).card = p + q) (s : Shuffle p q) :
    (-1) ^ crossings S (T \ S) * A.map (countProjection (T \ S) h).op
        ((-1 : k) ^ inversions s •
          (A.map (leftProjection s).op x * A.map (rightProjection s).op y)) =
      shuffleMatrix A n x S (cut S T h s.val) * shuffleMatrix A n y (cut S T h s.val) T := by
  obtain ⟨hsu, hut⟩ := cut_subsets S T h hst s.val
  have hleft : (cut S T h s.val \ S).card = p := by simp [cut_sdiff_left, s.property]
  have hright : (T \ cut S T h s.val).card = q := by
    simp [right_sdiff_cut, Finset.card_compl, s.property]
  have hl := map_refine A (T \ S) h s.val s.property x
  have hr := map_refine A (T \ S) h s.valᶜ (show s.valᶜ.card = q by
    simp [Finset.card_compl, s.property]) y
  have hs := crossing_cut S T h hst s.val
  change crossings S (T \ S) + inversions s = _ at hs
  simp only [shuffleMatrix, dite_eq_left (And.intro hsu hleft), dite_eq_left (And.intro hut hright)]
  change _ * (A.map _).hom (_ • (_ * _)) = _
  rw [map_smul, map_mul, Algebra.smul_def]
  simp only [map_pow, map_neg, map_one]
  change _ * ((-1) ^ inversions s *
    (A.map (countProjection (T \ S) h).op (A.map (countProjection s.val s.property).op x) *
      A.map (countProjection (T \ S) h).op (A.map (countProjection s.valᶜ _).op y))) = _
  rw [hl, hr]
  have hp (a b c d : ℕ) (hab : a + b = c + d) (X Y : A.obj (.op (.mk n))) :
      (-1) ^ a * ((-1) ^ b * (X * Y)) = (-1) ^ c * X * ((-1) ^ d * Y) := by
    rw [← mul_assoc, ← pow_add, hab, pow_add]
    ring
  convert hp _ _ _ _ hs _ _ using 1
  simp only [cut_sdiff_left, right_sdiff_cut]

/-- The shuffle product acts by matrix multiplication on all step intervals. -/
lemma shuffleMatrix_mul {p q m : ℕ} (h : p + q = m) (n : ℕ)
    (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    shuffleMatrix A n (shuffleAt A h x y) = shuffleMatrix A n x * shuffleMatrix A n y := by
  subst m
  ext S T
  rw [Matrix.mul_apply, shuffleAt_rfl]
  by_cases hv : S ⊆ T ∧ (T \ S).card = p + q
  · rw [shuffleMatrix, dite_eq_left hv, rawShuffle, map_sum, Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun s _ ↦ matrix_cut A x y S T hv.1 hv.2 s)).trans ?_
    apply sum_cuts S T hv.2 p (fun U ↦ shuffleMatrix A n x S U * shuffleMatrix A n y U T)
    intro U hn
    dsimp only [shuffleMatrix]
    split_ifs <;> grind
  · rw [shuffleMatrix, dite_eq_right hv]
    symm
    apply Finset.sum_eq_zero
    intro U _
    dsimp only [shuffleMatrix]
    split_ifs with h₁ h₂
    · exfalso
      apply hv
      refine ⟨h₁.1.trans h₂.1, ?_⟩
      have hcard := congrArg Finset.card (Finset.sdiff_union_sdiff_cancel h₂.1 h₁.1)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.symm.mono_right
        (Finset.sdiff_subset : U \ S ⊆ U)), h₁.2, h₂.2] at hcard
      omega
    all_goals simp

private lemma corner {p : ℕ} (x : A.obj (.op (.mk p))) :
    shuffleMatrix A p x ∅ Finset.univ = x := by
  have h : countProjection (Finset.univ : Finset (Fin p)) (by simp : Finset.univ.card = p) =
      𝟙 _ := by
    ext i
    change (Finset.univ.filter (fun t : Fin p ↦ t.val < i.val)).card = i.val
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ i.isLt)]
  simp [shuffleMatrix, crossings, h]

/-- Rebracketing an iterated shuffle preserves its sign and its three simplex projections. -/
lemma shuffleAt_assoc {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr)
    (hl : pq + r = n) (hr : p + qr = n) (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q)))
    (z : A.obj (.op (.mk r))) :
    shuffleAt A hl (shuffleAt A hpq x y) z = shuffleAt A hr x (shuffleAt A hqr y z) := by
  rw [← corner A (shuffleAt A hl _ _), ← corner A (shuffleAt A hr _ _)]
  simp only [shuffleMatrix_mul, Matrix.mul_assoc]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
