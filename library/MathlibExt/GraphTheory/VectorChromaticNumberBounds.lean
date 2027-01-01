/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

/-!
# Bounds on the vector chromatic numbers

For a finite simple graph with an edge, the clique number, the vector and strict vector
chromatic numbers, and the chromatic number satisfy `ω(G) ≤ χ_v(G) ≤ χ_sv(G) ≤ χ(G)`.

## Main results

* `SimpleGraph.vectorChromaticNumber_bounds`: for a finite simple graph with at least one
  edge, `(G.cliqueNum : ℝ) ≤ G.vectorChromaticNumber ∧ G.vectorChromaticNumber ≤
  G.strictVectorChromaticNumber ∧ G.strictVectorChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ)`.

## References

* D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
  Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008.
-/

@[expose] public section

namespace SimpleGraph

open scoped Classical in
private theorem exists_strictVectorColoring_of_coloring {V : Type*} [Fintype V]
    (G : SimpleGraph V) {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ Fintype.card V)
    (C : G.Coloring (Fin n)) :
    ∃ u, G.IsStrictVectorColoring (n : ℝ) u := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn2)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hnR)
  have hn1 : (n : ℝ) ≠ 1 := ne_of_gt hnR
  set ι : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hnN
  set e : Fin n → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun c => EuclideanSpace.single (ι c) 1 with he
  have hortho : ∀ c d : Fin n, inner ℝ (e c) (e d) = if c = d then (1 : ℝ) else 0 := by
    intro c d
    have h := (orthonormal_iff_ite.mp
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (Fintype.card V)))) (ι c) (ι d)
    simp only [he]
    rw [h]
    by_cases hcd : c = d
    · subst hcd
      simp
    · have hne : ι c ≠ ι d := fun heq => hcd (ι.injective heq)
      simp [hcd, hne]
  set s : EuclideanSpace ℝ (Fin (Fintype.card V)) := ∑ c, e c with hs
  have hes : ∀ c, inner ℝ (e c) s = 1 := by
    intro c
    rw [hs, inner_sum]
    simp only [hortho, Fintype.sum_ite_eq]
  have h2 : ∀ d, inner ℝ s (e d) = 1 := by
    intro d
    rw [hs, sum_inner]
    simp only [hortho, Fintype.sum_ite_eq']
  have hss : inner ℝ s s = n := by
    rw [hs, sum_inner]
    simp only [inner_sum, hortho, Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  set w : Fin n → EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    fun c => e c - (n : ℝ)⁻¹ • s with hw
  have hww : ∀ c d, inner ℝ (w c) (w d) = (if c = d then (1 : ℝ) else 0) - (n : ℝ)⁻¹ := by
    intro c d
    simp only [hw]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hortho c d, hes c,
      h2 d, hss]
    have han : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn0
    linear_combination (n : ℝ)⁻¹ * han
  set t : ℝ := ((n : ℝ) - 1) / n with ht
  have htpos : 0 < t := by
    rw [ht]
    exact div_pos (sub_pos.mpr hnR) (lt_trans zero_lt_one hnR)
  have hnorm2 : ∀ c, ‖w c‖ ^ 2 = t := by
    intro c
    rw [← real_inner_self_eq_norm_sq, hww c c, ite_eq_left rfl, ht, eq_div_iff hn0, sub_mul,
      one_mul, inv_mul_cancel₀ hn0]
  have hwnorm : ∀ c, ‖w c‖ = Real.sqrt t := by
    intro c
    rw [← Real.sqrt_sq (norm_nonneg (w c)), hnorm2 c]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_pos
  have hinv : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt htpos)]
  refine ⟨fun v => (Real.sqrt t)⁻¹ • w (C v), hnR, ?_, ?_⟩
  · intro v
    change ‖(Real.sqrt t)⁻¹ • w (C v)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), hwnorm]
    exact inv_mul_cancel₀ hsqrt_ne
  · intro i j hij
    have hCij : C i ≠ C j := C.valid hij
    change inner ℝ ((Real.sqrt t)⁻¹ • w (C i)) ((Real.sqrt t)⁻¹ • w (C j)) = -1 / (↑n - 1)
    rw [real_inner_smul_left, real_inner_smul_right, hww (C i) (C j), ite_eq_right hCij,
      ← mul_assoc, hinv, ht, inv_div]
    have h1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hn1
    field_simp
    ring

open scoped Classical in
private theorem cliqueNum_le_of_isVectorColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) {k : ℝ}
    {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))} (h : G.IsVectorColoring k u) :
    (G.cliqueNum : ℝ) ≤ k := by
  obtain ⟨hk1, hnorm, hadj⟩ := h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have : Nonempty V := ⟨hE.choose⟩
  have hω : 0 < G.cliqueNum := G.cliqueNum_ne_zero_of_finite.pos
  have hsne : s.Nonempty := Finset.card_pos.mp (hω.trans_eq hs.card_eq.symm)
  by_contra! hlt
  -- If the clique is larger than k, each row of its Gram matrix has negative sum.
  have hsum := real_inner_self_nonneg (x := ∑ i ∈ s, u i)
  rw [sum_inner] at hsum
  refine hsum.not_gt (Finset.sum_neg (fun i hi => ?_) hsne)
  rw [inner_sum, ← Finset.add_sum_erase _ _ hi, real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hoff := Finset.sum_le_card_nsmul (s.erase i) (fun j => inner ℝ (u i) (u j))
    (-1 / (k - 1)) fun j hj =>
      hadj i j (hs.isClique hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
  refine (add_le_add_right hoff 1).trans_lt ?_
  rw [Finset.card_erase_of_mem hi, hs.card_eq, nsmul_eq_mul, Nat.cast_sub hω, Nat.cast_one,
    ← mul_div_assoc, mul_neg_one, neg_div, ← sub_eq_add_neg, sub_neg]
  exact (one_lt_div (sub_pos.mpr hk1)).mpr (sub_lt_sub_right hlt 1)

/-- For a finite simple graph with at least one edge, the clique number, the vector and
strict vector chromatic numbers, and the chromatic number satisfy
`ω(G) ≤ χ_v(G) ≤ χ_sv(G) ≤ χ(G)`. The chromatic number is Mathlib's `chromaticNumber`
(in `ℕ∞`), finite for a finite graph, read here via `ENat.toNat`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008. -/
public theorem vectorChromaticNumber_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    (G.cliqueNum : ℝ) ≤ G.vectorChromaticNumber ∧
      G.vectorChromaticNumber ≤ G.strictVectorChromaticNumber ∧
      G.strictVectorChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hχne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, SimpleGraph.colorable_of_fintype G⟩
  obtain ⟨i0, j0, h0adj⟩ := hE
  have h2χ : (2 : ℕ∞) ≤ G.chromaticNumber :=
    SimpleGraph.two_le_chromaticNumber_of_adj h0adj
  have hn2 : 2 ≤ G.chromaticNumber.toNat := by
    have h := ENat.toNat_le_toNat h2χ hχne
    simpa using h
  have hnN : G.chromaticNumber.toNat ≤ Fintype.card V := by
    have hle : G.chromaticNumber ≤ ((Fintype.card V : ℕ) : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_card
    have h := ENat.toNat_le_toNat hle (by simp)
    simpa using h
  obtain ⟨C⟩ := SimpleGraph.colorable_of_chromaticNumber_ne_top hχne
  obtain ⟨uS, huS⟩ := exists_strictVectorColoring_of_coloring G hn2 hnN C
  have huV : G.IsVectorColoring (G.chromaticNumber.toNat : ℝ) uS := by
    obtain ⟨hk1, hnorm, hadj⟩ := huS
    exact ⟨hk1, hnorm, fun i j h => (hadj i j h).le⟩
  have hVne : {k : ℝ | ∃ u, G.IsVectorColoring k u}.Nonempty := ⟨_, uS, huV⟩
  have hSne : {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}.Nonempty := ⟨_, uS, huS⟩
  have hVb : BddBelow {k : ℝ | ∃ u, G.IsVectorColoring k u} := by
    refine ⟨1, ?_⟩
    rintro k ⟨u, hk1, _, _⟩
    exact le_of_lt hk1
  have hSb : BddBelow {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} := by
    refine ⟨1, ?_⟩
    rintro k ⟨u, hk1, _, _⟩
    exact le_of_lt hk1
  refine ⟨?_, ?_, ?_⟩
  · exact le_csInf hVne
      (fun k ⟨u, hku⟩ => cliqueNum_le_of_isVectorColoring G ⟨i0, j0, h0adj⟩ hku)
  · exact csInf_le_csInf hVb hSne (fun k ⟨u, hk1, hnorm, hadj⟩ =>
      ⟨u, hk1, hnorm, fun i j h => (hadj i j h).le⟩)
  · exact csInf_le hSb ⟨uS, huS⟩

end SimpleGraph
