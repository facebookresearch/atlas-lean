/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Slide

/-!
# Truncated points near a given point of a levelled simplicial set

Let `z` be a point of the open star of a simplex `σ` whose vertices have distinct levels, with small
level coordinates at the other levels. The truncation of a point which is close to `z` in the level
coordinates and lies in the same open stars belongs to `σ`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity

namespace SSet.Levelling

open BasePullback Realization

variable {B : SSet.{u}} (L : Levelling B)

/-- Let `τ` be a simplex of a levelled simplicial set and `c` a point of the standard simplex. For
every strictly increasing sequence `s` of levels which have positive total weight at `c`, some
simplicial operator sends the vertices, in order, to vertices of `τ` of levels `s`. -/
private lemma exists_face_of_levels {n k : ℕ} (τ : B _⦋k⦌) (c : StdSimplex ℝ (Fin (k + 1)))
    {s : Fin (n + 1) → ℕ} (hs : StrictMono s) (h : ∀ j, 0 < vec (L.lv τ) c (s j)) :
    ∃ θ : ⦋n⦌ ⟶ ⦋k⦌, ∀ j, L.lv τ (θ j) = s j := by
  choose i hi _ using fun j => exists_of_vec_pos _ _ (h j)
  have hmono : Monotone i := fun j j' hjj' => by
    by_contra! hlt
    have h1 := L.lv_mono τ hlt.le
    rw [hi, hi] at h1
    obtain rfl := le_antisymm hjj' (hs.le_iff_le.mp h1)
    exact lt_irrefl _ hlt
  exact ⟨SimplexCategory.mkHom ⟨i, hmono⟩, hi⟩

/-- Let `ρ` be a simplex whose vertices have distinct levels. A point whose level coordinates at the
levels of the vertices of `ρ` are positive lies in the open star of some simplex whose vertices have
the same levels as those of `ρ`. -/
lemma exists_mem_star {n : ℕ} {ρ : B _⦋n⦌} (hρ : StrictMono (L.lv ρ)) {z : toTop.obj B}
    (hz : ∀ j, 0 < L.coord z (L.lv ρ j)) :
    ∃ (ρ' : B _⦋n⦌) (hρ' : StrictMono (L.lv ρ')), L.lv ρ' = L.lv ρ ∧ z ∈ L.star ρ' hρ' := by
  obtain ⟨⟨k⟩, τ, c, rfl⟩ := exists_point z
  simp only [coord_point] at hz
  obtain ⟨θ, hθ⟩ := L.exists_face_of_levels τ c hρ hz
  have h1 : L.lv (B.map θ.op τ) = L.lv ρ := funext fun j => by rw [L.lv_map, hθ]
  have h2 : StrictMono (L.lv (B.map θ.op τ)) := by rw [h1]; exact hρ
  exact ⟨_, h2, h1, (L.point_mem_star h2).mpr ⟨⟨θ, rfl⟩, fun j => by rw [h1]; exact hz j⟩⟩

/-- Two simplices whose vertices have the same distinct levels are equal if their open stars
meet. -/
lemma eq_of_mem_star {n : ℕ} {ρ ρ' : B _⦋n⦌} (hρ : StrictMono (L.lv ρ))
    (hρ' : StrictMono (L.lv ρ')) (h : L.lv ρ' = L.lv ρ) {z : toTop.obj B}
    (hz : z ∈ L.star ρ hρ) (hz' : z ∈ L.star ρ' hρ') : ρ = ρ' := by
  obtain ⟨⟨k⟩, τ, c, rfl⟩ := exists_point z
  obtain ⟨⟨θ, rfl⟩, -⟩ := (L.point_mem_star hρ).mp hz
  obtain ⟨⟨θ', rfl⟩, -⟩ := (L.point_mem_star hρ').mp hz'
  refine L.map_eq_of_lv τ θ θ' fun j => ?_
  rw [← L.lv_map, ← L.lv_map, h]

/-- **Connected sets stay in a star.** Let `ρ` be a simplex whose vertices have distinct levels. A
preconnected set of points whose level coordinates at the levels of the vertices of `ρ` are positive
is contained in the open star of `ρ` as soon as it meets this star. -/
lemma subset_star_of_isPreconnected {n : ℕ} {ρ : B _⦋n⦌} (hρ : StrictMono (L.lv ρ))
    {P : Set (toTop.obj B)} (hP : IsPreconnected P)
    (hpos : ∀ z ∈ P, ∀ j, 0 < L.coord z (L.lv ρ j)) (hne : (P ∩ L.star ρ hρ).Nonempty) :
    P ⊆ L.star ρ hρ := by
  let V : Set (toTop.obj B) := ⋃ (ρ' : B _⦋n⦌) (hρ' : StrictMono (L.lv ρ'))
    (_ : L.lv ρ' = L.lv ρ ∧ ρ' ≠ ρ), L.star ρ' hρ'
  have hV : IsOpen V := isOpen_iUnion fun ρ' => isOpen_iUnion fun hρ' => isOpen_iUnion fun _ =>
    L.isOpen_star ρ' hρ'
  refine IsPreconnected.subset_left_of_subset_union (L.isOpen_star ρ hρ) hV ?_ ?_ hne hP
  · rw [Set.disjoint_left]
    intro z hz hz'
    simp only [V, Set.mem_iUnion] at hz'
    obtain ⟨ρ', hρ', ⟨h, hne'⟩, hz'⟩ := hz'
    exact hne' (L.eq_of_mem_star hρ hρ' h hz hz').symm
  · intro z hz
    obtain ⟨ρ', hρ', h, hz'⟩ := L.exists_mem_star hρ (hpos z hz)
    by_cases e : ρ' = ρ
    · subst e; exact .inl hz'
    · refine .inr ?_
      simp only [V, Set.mem_iUnion]
      exact ⟨ρ', hρ', ⟨h, e⟩, hz'⟩

/-- **Truncated points near a point of a simplex.** Let `σ` be a simplex whose vertices have
distinct levels, `η` a real number, `z` a point of the open star of `σ` whose level coordinates at
the other levels are less than `η`, and `z'` a point such that the distance between the level
coordinates of `z` and `z'` is at most half the norm of those of `z'` minus `η`. Suppose that `z`
lies in the open star of every simplex, with vertices of distinct levels, whose open star contains
`z'` and at whose levels the coordinates of `z'` exceed half of their norm. Then the truncation of
`z'` at time one lies in `σ`. -/
lemma truncMap_mem {n : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ)) {η : ℝ}
    {z z' : toTop.obj B} (hz : z ∈ L.star σ hσ)
    (hη : ∀ m, m ∉ Set.range (L.lv σ) → L.coord z m < η)
    (hzz' : ‖L.coord z - L.coord z'‖ ≤ ‖L.coord z'‖ / 2 - η)
    (hstar : ∀ (r : ℕ) (ρ : B _⦋r⦌) (hρ : StrictMono (L.lv ρ)), z' ∈ L.star ρ hρ →
      (∀ j, ‖L.coord z'‖ / 2 < L.coord z' (L.lv ρ j)) → z ∈ L.star ρ hρ) :
    ∃ b, L.truncMap z' 1 = point σ b := by
  obtain ⟨k, τ', b', hτ', -, rfl⟩ := L.exists_strict_point z'
  obtain ⟨r, ρ, c₀, hρ, hc₀, e⟩ := L.exists_strict_point (L.truncMap (point τ' b') 1)
  rw [truncMap_point] at e
  obtain ⟨θ, hθ⟩ := L.exists_face hρ hc₀ e
  have hbig : ∀ j, ‖L.coord (point τ' b')‖ / 2 < L.coord (point τ' b') (L.lv ρ j) := fun j => by
    have h1 : 0 < L.coord (point ρ c₀) (L.lv ρ j) := by rw [L.coord_point_lv hρ]; exact hc₀ j
    rw [e, coord_point] at h1
    obtain ⟨i, hi, hpos⟩ := exists_of_vec_pos _ _ h1
    rw [coord_point, ← hi]
    exact lt_of_trunc_pos _ hpos
  have hz'ρ : point τ' b' ∈ L.star ρ hρ := (L.point_mem_star hρ).mpr ⟨⟨θ, hθ⟩, fun j => by
    rw [← coord_point]
    exact (by positivity : 0 ≤ ‖L.coord (point τ' b')‖ / 2).trans_lt (hbig j)⟩
  have hzρ := hstar r ρ hρ hz'ρ hbig
  have hmem (j) : L.lv ρ j ∈ Set.range (L.lv σ) := by
    by_contra h
    have h1 := hη _ h
    have h2 := (L.coord z - L.coord (point τ' b')).norm_coe_le_norm (L.lv ρ j)
    rw [Real.norm_eq_abs, sub_apply] at h2
    have h3 := (abs_le.mp (h2.trans hzz')).1
    linarith [hbig j]
  choose i hi using hmem
  have hmono : Monotone i := fun j j' hjj' => by
    rw [← hσ.le_iff_le, hi, hi]; exact hρ.monotone hjj'
  let ψ : ⦋r⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨i, hmono⟩
  have hψ : B.map ψ.op σ = ρ := by
    obtain ⟨⟨m⟩, τ, c, rfl⟩ := exists_point z
    obtain ⟨⟨θ₁, h₁⟩, -⟩ := (L.point_mem_star hσ).mp hz
    obtain ⟨⟨θ₂, h₂⟩, -⟩ := (L.point_mem_star hρ).mp hzρ
    rw [← h₁, ← Functor.map_comp_apply, ← op_comp, ← h₂]
    refine L.map_eq_of_lv τ _ _ fun j => ?_
    have h3 : L.lv τ (θ₁ (i j)) = L.lv σ (i j) := by rw [← h₁, L.lv_map]
    have h4 : L.lv τ (θ₂ j) = L.lv ρ j := by rw [← h₂, L.lv_map]
    exact h3.trans ((hi j).trans h4.symm)
  refine ⟨c₀.map ψ, ?_⟩
  rw [truncMap_point, ← e, ← point_map, hψ]

end SSet.Levelling
