/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Forty points in a five-dimensional kissing configuration

The `D₅` root system, normalized to the unit sphere in `ℝ⁵`, gives forty unit vectors with
pairwise inner products at most `1/2` for distinct vectors: for each unordered pair of distinct
coordinates and each choice of signs, the vector with those signed entries scaled by `√2/2` and
zeros elsewhere. The construction is formalized as the image of a forty-element index Finset
into `EuclideanSpace ℝ (Fin 5)`, with injectivity from coordinate supports, unit norms from
orthogonality of the two single-basis components, and the inner-product bound from an integer
score verified by `decide`. The main theorem is the lower bound
`40 ≤ sphericalCodeMaximum 5 (1/2)`.

## References

* P. Boyvalenkov, S. Dodunekov and O. Musin, *A survey on the kissing numbers*, Serdica Math. J.
  **38** (2012), 507–522. <https://arxiv.org/abs/1507.03631>
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Geometry.SphericalCode

/-- Normalization factor `√2/2` shared by all `D₅` vectors. -/
private noncomputable def c : ℝ := Real.sqrt 2 / 2

/-- Real sign of a Boolean: `1` for `true`, `-1` for `false`. -/
private def sgnR : Bool → ℝ := fun b => if b then 1 else -1

/-- Integer sign of a Boolean, parallel to `sgnR` for the score. -/
private def sgnI : Bool → Int := fun b => if b then 1 else -1

/-- `D₅` vector for indices `i`, `j` with signs `a`, `b`: signed multiples of `c` on the two
coordinates, zero elsewhere. -/
private noncomputable def vec (i j : Fin 5) (a b : Bool) : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.single i (sgnR a * c) + EuclideanSpace.single j (sgnR b * c)

/-- Integer inner-product score of two `D₅` vectors: signed agreements on overlapping
coordinates, so the real inner product equals the score divided by two. -/
private def score (i j : Fin 5) (a b : Bool) (i' j' : Fin 5) (a' b' : Bool) : Int :=
  (if i = i' then sgnI a * sgnI a' else 0)
  + (if i = j' then sgnI a * sgnI b' else 0)
  + (if j = i' then sgnI b * sgnI a' else 0)
  + (if j = j' then sgnI b * sgnI b' else 0)

/-- The normalization factor squares to `1/2`. -/
private lemma c_sq : c ^ 2 = 1 / 2 := by
  simp only [c]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The normalization factor is nonzero. -/
private lemma c_ne_zero : c ≠ 0 := by
  simp only [c]
  positivity

/-- Real signs are nonzero. -/
private lemma sgnR_ne_zero (a : Bool) : sgnR a ≠ 0 := by
  cases a <;> simp [sgnR]

/-- Distinct Booleans give distinct real signs. -/
private lemma sgnR_inj : Function.Injective sgnR := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [sgnR] at h; norm_num at h
  · simp [sgnR] at h; norm_num at h
  · rfl

/-- Coordinate formula for `vec`: signed `c` on `i` and `j`, zero elsewhere. -/
private lemma coord (i j k : Fin 5) (a b : Bool) :
    (vec i j a b) k
      = (if k = i then sgnR a * c else 0) + (if k = j then sgnR b * c else 0) := by
  simp [vec, PiLp.single_apply]

/-- Inner product of two single-basis vectors: the entry product on agreement, else zero. -/
private lemma inner_single_single (p q : Fin 5) (u v : ℝ) :
    ⟪EuclideanSpace.single p u, EuclideanSpace.single q v⟫_ℝ
      = if p = q then u * v else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply]
  by_cases h : p = q
  · subst h
    simp
  · simp [h]

/-- For `i ≠ j`, coordinate `k` of `vec i j a b` is nonzero exactly when `k` equals `i` or `j`. -/
private lemma coord_ne_zero_iff (i j k : Fin 5) (a b : Bool) (hij : i ≠ j) :
    (vec i j a b) k ≠ 0 ↔ (k = i ∨ k = j) := by
  rw [coord]
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    simp [hc.1, hc.2] at h
  · rintro (rfl | rfl)
    · simpa [hij] using mul_ne_zero (sgnR_ne_zero a) c_ne_zero
    · simpa [hij.symm] using mul_ne_zero (sgnR_ne_zero b) c_ne_zero

/-- For `i ≠ j`, `vec i j a b` has norm one by orthogonality of its two components. -/
private lemma norm_vec (i j : Fin 5) (a b : Bool) (hij : i ≠ j) :
    ‖vec i j a b‖ = 1 := by
  have hinner : ⟪EuclideanSpace.single i (sgnR a * c),
      EuclideanSpace.single j (sgnR b * c)⟫_ℝ = 0 := by
    rw [inner_single_single]
    simp [hij]
  have hn1 : ‖EuclideanSpace.single i (sgnR a * c)‖ ^ 2 = 1 / 2 := by
    rw [PiLp.norm_single]
    simp only [Real.norm_eq_abs, sq_abs]
    have hs : (sgnR a) ^ 2 = 1 := by cases a <;> simp [sgnR]
    calc (sgnR a * c) ^ 2 = (sgnR a) ^ 2 * c ^ 2 := by ring
      _ = 1 / 2 := by rw [hs, c_sq, one_mul]
  have hn2 : ‖EuclideanSpace.single j (sgnR b * c)‖ ^ 2 = 1 / 2 := by
    rw [PiLp.norm_single]
    simp only [Real.norm_eq_abs, sq_abs]
    have hs : (sgnR b) ^ 2 = 1 := by cases b <;> simp [sgnR]
    calc (sgnR b * c) ^ 2 = (sgnR b) ^ 2 * c ^ 2 := by ring
      _ = 1 / 2 := by rw [hs, c_sq, one_mul]
  have hsq : ‖vec i j a b‖ ^ 2 = 1 := by
    simp only [vec]
    rw [norm_add_sq_real, hinner]
    linarith
  nlinarith [norm_nonneg (vec i j a b)]

/-- Real sign products agree with the integer sign products cast to `ℝ`. -/
private lemma sgn_mul (a b : Bool) : sgnR a * sgnR b = ((sgnI a * sgnI b : Int) : ℝ) := by
  cases a <;> cases b <;> simp [sgnR, sgnI]

/-- Each single-pair inner term equals its integer score contribution divided by two. -/
private lemma term_eq (p q : Fin 5) (a b : Bool) :
    (if p = q then (sgnR a * c) * (sgnR b * c) else (0 : ℝ))
      = (((if p = q then sgnI a * sgnI b else 0 : Int)) : ℝ) / 2 := by
  by_cases h : p = q
  · subst h
    simp only [ite_true]
    have hc : (sgnR a * c) * (sgnR b * c) = (sgnR a * sgnR b) * (c ^ 2) := by ring
    rw [hc, sgn_mul, c_sq]
    ring
  · simp [h]

/-- The inner product of two `D₅` vectors is the integer score divided by two. -/
private lemma inner_eq_score (i j i' j' : Fin 5) (a b a' b' : Bool) :
    ⟪vec i j a b, vec i' j' a' b'⟫_ℝ
      = ((score i j a b i' j' a' b' : Int) : ℝ) / 2 := by
  simp only [vec, inner_add_left, inner_add_right]
  rw [inner_single_single, inner_single_single, inner_single_single, inner_single_single]
  rw [term_eq, term_eq, term_eq, term_eq]
  simp only [score]
  push_cast
  ring

/-- For `i < j`, `i' < j'` and distinct index-sign tuples, the score is at most one, by `decide`. -/
private lemma score_le_one (i j : Fin 5) (a b : Bool) (i' j' : Fin 5) (a' b' : Bool)
    (hij : i < j) (hij' : i' < j')
    (hne : ((i, j), (a, b)) ≠ ((i', j'), (a', b'))) :
    score i j a b i' j' a' b' ≤ 1 := by
  have hdec : ∀ (p q : Fin 5) (r s : Bool) (p' q' : Fin 5) (r' s' : Bool),
      p < q → p' < q' → ((p, q), (r, s)) ≠ ((p', q'), (r', s')) →
        score p q r s p' q' r' s' ≤ 1 := by decide
  exact hdec i j a b i' j' a' b' hij hij' hne

/-- For `i < j` and `i' < j'`, equal vectors imply equal index-sign tuples, via coordinate
supports for the indices and evaluation for the signs. -/
private lemma vec_inj (i j i' j' : Fin 5) (a b a' b' : Bool)
    (hij : i < j) (hij' : i' < j')
    (h : vec i j a b = vec i' j' a' b') :
    ((i, j), (a, b)) = ((i', j'), (a', b')) := by
  have hij_ne : i ≠ j := ne_of_lt hij
  have hij'_ne : i' ≠ j' := ne_of_lt hij'
  have hi : i = i' ∨ i = j' := by
    have hne : (vec i' j' a' b') i ≠ 0 := by
      rw [← h]
      simpa [coord, hij_ne] using mul_ne_zero (sgnR_ne_zero a) c_ne_zero
    rwa [coord_ne_zero_iff _ _ _ _ _ hij'_ne] at hne
  have hj : j = i' ∨ j = j' := by
    have hne : (vec i' j' a' b') j ≠ 0 := by
      rw [← h]
      simpa [coord, hij_ne.symm] using mul_ne_zero (sgnR_ne_zero b) c_ne_zero
    rwa [coord_ne_zero_iff _ _ _ _ _ hij'_ne] at hne
  have hij_eq : i = i' ∧ j = j' := by
    rcases hi with hi1 | hi1 <;> rcases hj with hj1 | hj1
    · exfalso; exact hij_ne (hi1.trans hj1.symm)
    · exact ⟨hi1, hj1⟩
    · exfalso
      have h1 : i.val < j.val := hij
      have h2 : i'.val < j'.val := hij'
      rw [hi1, hj1] at h1
      omega
    · exfalso; exact hij_ne (hi1.trans hj1.symm)
  obtain ⟨rfl, rfl⟩ := hij_eq
  have ha : sgnR a = sgnR a' := by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) h
    simp only [coord, ↓reduceIte, hij_ne, add_zero, mul_eq_mul_right_iff] at hcoord
    rcases hcoord with h' | h0
    · exact h'
    · exact absurd h0 c_ne_zero
  have hb : sgnR b = sgnR b' := by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) h
    simp only [coord, hij_ne.symm, ↓reduceIte, zero_add, mul_eq_mul_right_iff] at hcoord
    rcases hcoord with h' | h0
    · exact h'
    · exact absurd h0 c_ne_zero
  have ha' : a = a' := sgnR_inj ha
  have hb' : b = b' := sgnR_inj hb
  subst ha'; subst hb'
  rfl

/-- Index pairs `i < j` in `Fin 5`. -/
private def P : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Sign pairs. -/
private def Q : Finset (Bool × Bool) := Finset.univ

/-- Full forty-element index set of coordinate pairs with signs. -/
private def S : Finset ((Fin 5 × Fin 5) × (Bool × Bool)) := P.product Q

/-- The forty `D₅` vectors as a Finset image of the index set. -/
private noncomputable def C : Finset (EuclideanSpace ℝ (Fin 5)) :=
  S.image (fun p => vec p.1.1 p.1.2 p.2.1 p.2.2)

/-- There are ten index pairs, by `decide`. -/
private lemma card_P : P.card = 10 := by decide

/-- There are four sign pairs, by `decide`. -/
private lemma card_Q : Q.card = 4 := by decide

/-- The index set has forty elements. -/
private lemma card_S : S.card = 40 := by
  simp [S, Finset.card_product, card_P, card_Q]

/-- The vector map is injective on the index set. -/
private lemma injOn_vec : Set.InjOn (fun p : (Fin 5 × Fin 5) × (Bool × Bool) =>
    vec p.1.1 p.1.2 p.2.1 p.2.2) (S : Set _) := by
  intro p hp q hq h
  obtain ⟨⟨i, j⟩, ⟨a, b⟩⟩ := p
  obtain ⟨⟨i', j'⟩, ⟨a', b'⟩⟩ := q
  simp only [S, P, Q, Finset.product_eq_sprod, Finset.coe_product, Finset.coe_filter,
    Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq,
    Set.mem_univ, and_true] at hp hq
  simp only at h ⊢
  exact vec_inj i j i' j' a b a' b' hp hq h

/-- The `D₅` Finset has forty elements. -/
private lemma card_C : C.card = 40 := by
  rw [C, Finset.card_image_of_injOn injOn_vec, card_S]

/-- Every vector in `C` has norm one. -/
private lemma norm_C (x : EuclideanSpace ℝ (Fin 5)) (hx : x ∈ C) : ‖x‖ = 1 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨i, j⟩, ⟨a, b⟩⟩ := p
  simp only [S, P, Q, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true] at hp
  exact norm_vec i j a b (ne_of_lt hp)

/-- Distinct vectors in `C` have inner product at most `1/2`. -/
private lemma inner_C (x : EuclideanSpace ℝ (Fin 5)) (hx : x ∈ (C : Set _))
    (y : EuclideanSpace ℝ (Fin 5)) (hy : y ∈ (C : Set _)) (hxy : x ≠ y) :
    ⟪x, y⟫_ℝ ≤ 1 / 2 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨⟨i, j⟩, ⟨a, b⟩⟩ := p
  obtain ⟨⟨i', j'⟩, ⟨a', b'⟩⟩ := q
  simp only [S, P, Q, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true] at hp hq
  simp only at hxy ⊢
  have hne : ((i, j), (a, b)) ≠ ((i', j'), (a', b')) := by
    intro heq
    cases heq
    exact (hxy rfl).elim
  have hscore := score_le_one i j a b i' j' a' b' hp hq hne
  rw [inner_eq_score]
  have hcast : ((score i j a b i' j' a' b' : Int) : ℝ) ≤ 1 := by
    exact_mod_cast hscore
  linarith

/-- `C` is a spherical code at cutoff `1/2`. -/
private lemma code : IsSphericalCode (1 / 2) C :=
  isSphericalCode_iff.2 ⟨norm_C, inner_C⟩

/-- **Forty points in a five-dimensional kissing configuration.** Let $A(5, 1/2)$ be the
supremum, in the extended natural numbers, of the sizes $|C|$ of finite sets $C$ of unit
vectors of $\mathbb{R}^5$ (standard inner product) with $\langle x, y \rangle \le 1/2$ for all
distinct $x, y \in C$. Then $A(5, 1/2) \ge 40$.

Source: Boyvalenkov, Dodunekov and Musin, *A survey on the kissing numbers*, dimension five;
Serdica Math. J. 38 (2012), 507–522; §2 and the table in §4 of arXiv:1507.03631v1. -/
public theorem forty_le_sphericalCodeMaximum_five_half :
    40 ≤ sphericalCodeMaximum 5 (1 / 2) := by
  have h := sphericalCodeMaximum_le_iff.mp le_rfl C code
  simpa [card_C] using h

end MathlibExt.Geometry.SphericalCode
