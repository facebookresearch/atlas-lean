/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.GaugeRescale
public import MathlibExt.Analysis.Normed.Module.BallCollar
public import MathlibExt.Topology.Configuration.IntervalSimplex

/-!
# The collared ordered simplex is a closed ball

The boundary `unitInterval.OrderedSimplex.boundary n` of the ordered simplex of monotone
`n`-tuples in the unit interval consists of the tuples with a coordinate equal to `0` or `1` or
two equal coordinates. For `n = 3` these are the four faces `x = 0`, `x = y`, `y = z` and
`z = 1` of the simplex `0 ≤ x ≤ y ≤ z ≤ 1`.

* `unitInterval.OrderedSimplex.exists_homeomorph_closedBall`: the ordered simplex is
  homeomorphic to the closed unit ball of `Fin n → ℝ`, its boundary going to the unit sphere.
* `unitInterval.OrderedSimplex.collared n` is the ordered simplex with the collar
  `boundary × [0, 1]` attached along its boundary, as a subspace of `OrderedSimplex n × [0, 1]`.
  For `n = 3` it is the space `E³ = C₃⟨I⟩ ∪ (∂C₃⟨I⟩ × [0, 1])` of Budney and Gabai's
  Definition 12.11. `exists_homeomorph_collared` identifies it with the closed ball of radius
  two, the outer face at height one going to the sphere of radius two.
* `exists_homeomorph_collared_prod`: the product `collared n × [0, 1] × [0, 1]`, which for
  `n = 3` is their `E⁵ = E³ × I²`, is homeomorphic to a closed unit ball, its outer boundary
  (height one, or a square coordinate equal to `0` or `1`) going to the unit sphere.

The source calls `E³` a 3-ball without proof; the homeomorphisms here are derived here.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Notation 12.4 and Definition 12.11, https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Bornology Function Metric Set
open scoped unitInterval

namespace unitInterval.OrderedSimplex

variable {n : ℕ}

variable (n) in
/-- The boundary of the ordered simplex: the monotone tuples with a coordinate equal to `0` or
`1`, or with two equal coordinates. -/
def boundary : Set (OrderedSimplex n) :=
  {p | (∃ i, p.1 i = 0) ∨ (∃ i, p.1 i = 1) ∨ ¬Injective p.1}

/-- For `n = 3` the boundary of the ordered simplex `0 ≤ x ≤ y ≤ z ≤ 1` is the union of its four
faces `x = 0`, `x = y`, `y = z` and `z = 1`. -/
lemma mem_boundary_three_iff (p : OrderedSimplex 3) :
    p ∈ boundary 3 ↔ p.1 0 = 0 ∨ p.1 0 = p.1 1 ∨ p.1 1 = p.1 2 ∨ p.1 2 = 1 := by
  have h01 : p.1 0 ≤ p.1 1 := p.2 (by decide)
  have h12 : p.1 1 ≤ p.1 2 := p.2 (by decide)
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | hi)
    · refine Or.inl (le_antisymm ?_ (p.1 0).2.1)
      exact hi ▸ p.2 (Fin.zero_le i)
    · refine Or.inr (Or.inr (Or.inr (le_antisymm (p.1 2).2.2 ?_)))
      exact hi ▸ p.2 (Fin.le_last i)
    · by_contra hne
      simp only [not_or] at hne
      exact hi (p.2.strictMono_iff_injective.mp
        (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
          fin_cases i
          exacts [lt_of_le_of_ne h01 hne.2.1, lt_of_le_of_ne h12 hne.2.2.1]))
  · rintro (h | h | h | h)
    · exact Or.inl ⟨0, h⟩
    · exact Or.inr (Or.inr fun hi ↦ absurd (hi h) (by decide))
    · exact Or.inr (Or.inr fun hi ↦ absurd (hi h) (by decide))
    · exact Or.inr (Or.inl ⟨2, h⟩)

variable (n) in
/-- The ordered simplex in real coordinates: monotone tuples with coordinates in `[0, 1]`. -/
def body : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ ∀ i, x i ∈ Icc 0 1}

variable (n) in
/-- The tuples in the interior of `body n`: strictly increasing with coordinates in `(0, 1)`. -/
def strictBody : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo 0 1}

lemma isClosed_body : IsClosed (body n) := by
  simp only [body, Monotone, ofPred_and, ofPred_forall, mem_Icc]
  refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)).inter
    (isClosed_iInter fun i ↦ ?_)
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

lemma convex_body : Convex ℝ (body n) := by
  rintro x ⟨hxm, hx⟩ y ⟨hym, hy⟩ a b ha hb hab
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    gcongr
    exacts [hxm hij, hym hij]
  · exact (convex_Icc 0 1) (hx i) (hy i) ha hb hab

lemma isBounded_body : IsBounded (body n) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hx.2 i).1], (hx.2 i).2⟩

lemma isOpen_strictBody : IsOpen (strictBody n) := by
  have h : strictBody n = (⋂ i, ⋂ j, {x : Fin n → ℝ | i < j → x i < x j}) ∩
      ⋂ i, {x | 0 < x i} ∩ {x | x i < 1} := by
    ext x
    simp [strictBody, StrictMono, forall_and]
  rw [h]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_).inter
    (isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const))
  by_cases hij : i < j
  · simpa [hij] using isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp [hij]

lemma strictBody_subset_body : strictBody n ⊆ body n :=
  fun _ hx ↦ ⟨hx.1.monotone, fun i ↦ Ioo_subset_Icc_self (hx.2 i)⟩

lemma interior_body : interior (body n) = strictBody n := by
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal strictBody_subset_body isOpen_strictBody)
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem (c : ℝ) (hc : |c| < ε) (i : Fin n) : x + Pi.single i c ∈ body n := by
    apply interior_subset (hball _)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
    exact hc
  have hpos : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  have hneg : |-(ε / 2)| < ε := by rwa [abs_neg]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have h := (hmem _ hpos i).1 hij.le
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'] at h
    linarith
  · have h := ((hmem _ hneg i).2 i).1
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    linarith
  · have h := ((hmem _ hpos i).2 i).2
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    linarith

/-- The ordered simplex is homeomorphic to its real coordinate body. -/
def coordHomeomorph : OrderedSimplex n ≃ₜ body n where
  toFun p := ⟨fun i ↦ p.1 i, fun _ _ hij ↦ p.2 hij, fun i ↦ (p.1 i).2⟩
  invFun x := ⟨fun i ↦ ⟨x.1 i, x.2.2 i⟩, fun _ _ hij ↦ x.2.1 hij⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i ↦ continuous_subtype_val.comp <|
    (continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

lemma coe_coordHomeomorph_mem_frontier_iff (p : OrderedSimplex n) :
    (coordHomeomorph p : Fin n → ℝ) ∈ frontier (body n) ↔ p ∈ boundary n := by
  rw [← closure_sdiff_interior, isClosed_body.closure_eq, interior_body, mem_sdiff,
    and_iff_right (coordHomeomorph p).2]
  change ¬(StrictMono (fun i ↦ (p.1 i : ℝ)) ∧ ∀ i, (p.1 i : ℝ) ∈ Ioo 0 1) ↔ _
  have hsm : StrictMono (fun i ↦ (p.1 i : ℝ)) ↔ Injective p.1 :=
    p.2.strictMono_iff_injective
  simp only [hsm, boundary, mem_ofPred_eq, mem_Ioo, not_and_or, not_forall]
  constructor
  · rintro (h | ⟨i, h | h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨i, Subtype.ext (le_antisymm (not_lt.mp h) (p.1 i).2.1)⟩
    · exact Or.inr (Or.inl ⟨i, Subtype.ext (le_antisymm (p.1 i).2.2 (not_lt.mp h))⟩)
  · rintro (⟨i, h⟩ | ⟨i, h⟩ | h)
    · exact Or.inr ⟨i, Or.inl (by simp [h])⟩
    · exact Or.inr ⟨i, Or.inr (by simp [h])⟩
    · exact Or.inl h

lemma interior_body_nonempty : (interior (body n)).Nonempty := by
  rw [interior_body]
  refine ⟨fun i ↦ ((i : ℝ) + 1) / (n + 1), fun i j hij ↦ ?_, fun i ↦ ⟨by positivity, ?_⟩⟩
  · have : (i : ℝ) < j := by exact_mod_cast hij
    dsimp only
    gcongr
  · rw [div_lt_one (by positivity)]
    have : (i : ℝ) < n := by exact_mod_cast i.2
    linarith

private lemma mem_iff_mem_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {s : Set X} {t : Set Y}
    (he : h '' s = t) (x : X) : x ∈ s ↔ h x ∈ t := by
  rw [← he, h.injective.mem_set_image]

/-- The ordered simplex of monotone `n`-tuples in the unit interval is homeomorphic to the closed
unit ball of `Fin n → ℝ`, by a homeomorphism sending its boundary onto the unit sphere. -/
theorem exists_homeomorph_closedBall :
    ∃ e : OrderedSimplex n ≃ₜ closedBall (0 : Fin n → ℝ) 1,
      ∀ p, ‖(e p : Fin n → ℝ)‖ = 1 ↔ p ∈ boundary n := by
  obtain ⟨h, -, hb, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_body interior_body_nonempty isBounded_body
  rw [isClosed_body.closure_eq] at hb
  refine ⟨coordHomeomorph.trans (h.subtype (mem_iff_mem_image h hb)), fun p ↦ ?_⟩
  rw [← coe_coordHomeomorph_mem_frontier_iff, mem_iff_mem_image h hf, mem_sphere_zero_iff_norm]
  rfl

variable (n) in
/-- The ordered simplex with the collar `boundary n × [0, 1]` attached along its boundary: the
points of `OrderedSimplex n × [0, 1]` at height zero or over the boundary. For `n = 3` this is
the space `E³` of Budney and Gabai's Definition 12.11. -/
def collared : Set (OrderedSimplex n × I) :=
  {q | q.2 = 0 ∨ q.1 ∈ boundary n}

/-- The collared ordered simplex is homeomorphic to the closed ball of radius two in
`Fin n → ℝ`, by a homeomorphism sending exactly its outer face at height one onto the sphere of
radius two. -/
theorem exists_homeomorph_collared :
    ∃ e : collared n ≃ₜ closedBall (0 : Fin n → ℝ) 2,
      ∀ q, ‖(e q : Fin n → ℝ)‖ = 2 ↔ q.1.2 = 1 := by
  obtain ⟨r, hr⟩ := exists_homeomorph_closedBall (n := n)
  let f : collared n ≃ₜ ballCollar (Fin n → ℝ) :=
    (r.prodCongr (Homeomorph.refl I)).subtype fun z ↦ or_congr Iff.rfl (hr z.1).symm
  exact ⟨f.trans (ballCollarHomeomorph _), fun q ↦ norm_ballCollarHomeomorph_eq_two_iff (f q)⟩

/-- The product of the collared ordered simplex with a square is homeomorphic to the closed unit
ball of `(Fin n → ℝ) × ℝ × ℝ`, by a homeomorphism sending exactly its outer boundary (height one,
or a square coordinate equal to `0` or `1`) onto the unit sphere. For `n = 3` this is the space
`E⁵ = E³ × I²` of Budney and Gabai's Definition 12.11. -/
theorem exists_homeomorph_collared_prod :
    ∃ e : collared n × I × I ≃ₜ closedBall (0 : (Fin n → ℝ) × ℝ × ℝ) 1,
      ∀ q, ‖(e q : (Fin n → ℝ) × ℝ × ℝ)‖ = 1 ↔
        q.1.1.2 = 1 ∨ q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 0 ∨ q.2.2 = 1 := by
  obtain ⟨r, hr⟩ := exists_homeomorph_collared (n := n)
  set B : Set ((Fin n → ℝ) × ℝ × ℝ) := closedBall 0 2 ×ˢ (Icc 0 1 ×ˢ Icc 0 1) with hB
  have hBc : IsClosed B := isClosed_closedBall.prod (isClosed_Icc.prod isClosed_Icc)
  have hBi : interior B = ball 0 2 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1) := by
    rw [hB, interior_prod_eq, interior_prod_eq, interior_closedBall _ two_ne_zero, interior_Icc]
  obtain ⟨h, -, hb, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (s := B)
    (by rw [hB]; exact (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    (by rw [hBi]; exact ⟨(0, 1 / 2, 1 / 2), by norm_num [mem_ball]⟩)
    (by rw [hB]; exact isBounded_closedBall.prod ((isBounded_Icc 0 1).prod (isBounded_Icc 0 1)))
  rw [hBc.closure_eq] at hb
  let d : collared n × I × I ≃ₜ B :=
    (r.prodCongr (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).symm).trans
      (Homeomorph.Set.prod (closedBall (0 : Fin n → ℝ) 2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).symm
  refine ⟨d.trans (h.subtype (mem_iff_mem_image h hb)), fun q ↦ ?_⟩
  have hq : (d q : (Fin n → ℝ) × ℝ × ℝ) = ((r q.1 : Fin n → ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) := rfl
  change ‖h (d q)‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← mem_iff_mem_image h hf, ← closure_sdiff_interior,
    hBc.closure_eq, hBi, mem_sdiff, and_iff_right (d q).2, hq, ← hr]
  have hn := mem_closedBall_zero_iff.mp (r q.1).2
  have h₁ := q.2.1.2
  have h₂ := q.2.2.2
  simp only [mem_prod, mem_ball_zero_iff, mem_Ioo, not_and_or, not_lt, ← Subtype.coe_inj,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  constructor
  · rintro (h | (h | h) | (h | h))
    · exact Or.inl (le_antisymm hn h)
    · exact Or.inr (Or.inl (le_antisymm h h₁.1))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h₁.2 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm h h₂.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm h₂.2 h))))
  · rintro (h | h | h | h | h)
    · exact Or.inl h.ge
    · exact Or.inr (Or.inl (Or.inl h.le))
    · exact Or.inr (Or.inl (Or.inr h.ge))
    · exact Or.inr (Or.inr (Or.inl h.le))
    · exact Or.inr (Or.inr (Or.inr h.ge))

end unitInterval.OrderedSimplex
