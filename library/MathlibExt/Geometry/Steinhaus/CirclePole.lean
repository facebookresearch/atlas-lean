/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.Support

/-!
# Circle equations and comparable supports

If a point is transcendental over a field containing a circle's data, we can
treat that point as an indeterminate. Substituting the circle equation for its
conjugate into an algebraic relation over a smaller field then forces the
center to be algebraic over the smaller field. This controls the supports of
points at rational squared distance.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ
local notation "ev" => Polynomial.aeval
local notation "C" => Polynomial.C
local notation "X" => Polynomial.X

private theorem pole {E : Subfield ℂ} {x y : ℂ} (hx : Transcendental E x) (hy : y ∈ E)
    (hc : cj y ∈ E) (hr : (x - y) * cj (x - y) ∈ E)
    (n : ℕ) (p : ℕ → Polynomial E)
    (h : ∑ j ∈ Finset.range (n + 1), ev x (p j) * (cj x) ^ j = 0) :
    ev y (p n) = 0 := by
  let r := (x - y) * cj (x - y)
  have hr0 : r ≠ 0 := by
    have hne : x ≠ y := by
      rintro rfl
      exact hx (isAlgebraic_algebraMap (A := ℂ) (⟨_, hy⟩ : E))
    exact mul_ne_zero (sub_ne_zero.mpr hne) ((map_ne_zero _).mpr (sub_ne_zero.mpr hne))
  let D := X - C (⟨y, hy⟩ : E)
  let N := C (⟨cj y, hc⟩ : E) * D + C (⟨r, hr⟩ : E)
  let Q := ∑ j ∈ Finset.range (n + 1), p j * N ^ j * D ^ (n - j)
  have hd (t : ℂ) : ev t D = t - y := by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  have hn (t : ℂ) : ev t N = cj y * (t - y) + r := by
    rw [map_add, map_mul, hd, Polynomial.aeval_C, Polynomial.aeval_C]
    rfl
  have hz : ev x Q = 0 := by
    have he : ev x N = cj x * (x - y) := by
      rw [hn]
      dsimp [r]
      rw [map_sub]
      ring
    rw [← zero_mul ((x - y) ^ n), ← h, Finset.sum_mul]
    unfold Q
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, map_mul, map_pow, map_pow, he, hd, mul_pow, ← mul_assoc, mul_assoc,
      ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hQ : Q = 0 := by by_contra hne; exact hx ⟨Q, hne, hz⟩
  have ho : ev y Q = 0 := by rw [hQ, map_zero]
  unfold Q at ho
  simp only [map_sum, map_mul, map_pow, hn, hd, sub_self, mul_zero, zero_add] at ho
  rw [Finset.sum_eq_single n] at ho
  · simpa [hr0] using ho
  · intro j hj hjn
    have hlt : j < n := by simp at hj; omega
    simp [Nat.sub_ne_zero_of_lt hlt]
  · simp

private theorem center_algebraic {F E : Subfield ℂ} {x y : ℂ} (hle : F ≤ E)
    (hx : Transcendental E x) (hy : y ∈ E) (hc : cj y ∈ E) (hr : (x - y) * cj (x - y) ∈ E)
    (ha : IsAlgebraic (Algebra.adjoin F ({x} : Set ℂ)) (cj x)) : IsAlgebraic F y := by
  obtain ⟨q, hq, h⟩ := ha
  have hcoeff (j : ℕ) : ∃ p : Polynomial F, ev x p = (q.coeff j : ℂ) := by
    have hmem := (q.coeff j).property
    exact (show Algebra.adjoin F ({x} : Set ℂ) ≤ (Polynomial.aeval (R := F) x).range from
      (Algebra.adjoin_singleton_eq_range_aeval F x).le) hmem
  choose p hp using hcoeff
  let : Algebra F E := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower F E ℂ := .of_algebraMap_eq fun _ => rfl
  have hvan := pole hx hy hc hr q.natDegree (fun j => (p j).map (algebraMap F E))
  simp only [Polynomial.aeval_map_algebraMap] at hvan
  refine ⟨p q.natDegree, ?_, hvan ?_⟩
  · intro hz
    have he := hp q.natDegree
    rw [hz, map_zero, Polynomial.coeff_natDegree] at he
    exact Polynomial.leadingCoeff_ne_zero.mpr hq (Subtype.ext he.symm)
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [hp]
    exact h

/-- If the squared distance of two complex points belongs to the rational
grid field, one of their supports is contained in the other. -/
public theorem comparable_supports {x y : ℂ} (h : (x - y) * cj (x - y) ∈ rationalGrid) :
    support x ⊆ support y ∨ support y ⊆ support x := by
  by_cases hxy : support x ⊆ support y
  · exact Or.inl hxy
  obtain ⟨b, hbx, hby⟩ := Finset.not_subset.mp hxy
  let t : Set ℂ := {b}ᶜ
  let s := (support x : Set ℂ) ∩ t
  have hle : supportField s ≤ supportField t := fun _ hm =>
    mem_supportField.mpr ((mem_supportField.mp hm).trans Set.inter_subset_right)
  have hxt : x ∉ supportField t := fun hx => mem_supportField.mp hx hbx rfl
  have hyt : y ∈ supportField t := by
    apply mem_supportField.mpr
    rintro z hz (rfl : z = b)
    exact hby hz
  have hxs : x ∈ supportField (insert b s) := by
    apply mem_supportField.mpr
    intro z hz
    by_cases he : z = b
    · exact Or.inl he
    · exact Or.inr ⟨hz, he⟩
  have ha := center_algebraic hle (transcendental_of_notMem hxt) hyt
    (conj_mem_supportField hyt) (rationalGrid_le_supportField t h)
    (conj_algebraic hxs (fun hx => hxt (hle hx)))
  have hy : y ∈ supportField s :=
    Classical.byContradiction fun hn => transcendental_of_notMem hn ha
  exact Or.inr (Finset.coe_subset.mp ((mem_supportField.mp hy).trans Set.inter_subset_left))

/-- For a point outside a support field, at most one center in the field
has squared distance to the point in the field. -/
public theorem center_unique {s : Set ℂ} {x y z : ℂ} (hx : x ∉ supportField s)
    (hy : y ∈ supportField s) (hz : z ∈ supportField s)
    (hr : (x - y) * cj (x - y) ∈ supportField s)
    (ht : (x - z) * cj (x - z) ∈ supportField s) : y = z := by
  let E := supportField s
  let D := X - C (⟨z, hz⟩ : E)
  let N := C (⟨cj z, conj_mem_supportField hz⟩ : E) * D +
    C (⟨(x - z) * cj (x - z), ht⟩ : E)
  have hd (v : ℂ) : ev v D = v - z := by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
  have hn : ev x N = cj z * (x - z) + (x - z) * cj (x - z) := by
    rw [map_add, map_mul, hd, Polynomial.aeval_C, Polynomial.aeval_C]
    rfl
  have he := pole (transcendental_of_notMem hx) hy (conj_mem_supportField hy) hr 1
    (fun i => if i = 0 then -N else D)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte, map_neg,
    pow_zero, mul_one, one_ne_zero, pow_one, hd, hn, map_sub] at he
  exact sub_eq_zero.mp (he (by ring))

end MathlibExt.Geometry.Steinhaus
