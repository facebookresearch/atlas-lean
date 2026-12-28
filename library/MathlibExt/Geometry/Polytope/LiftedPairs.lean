/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.ProjectiveUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rigidity via pairs of lifted points

For core vectors `a x` and pairs `q j false`, `q j true`, put each pair at height one
in its own new coordinate. This makes a linear relation visible to the face structure:
any row nonnegative on the core extends to a nonnegative row by subtracting its minimum
on each pair in the corresponding height coordinate. A tie on a pair becomes two zeros.
We give sufficient conditions for these data to force projective uniqueness.
-/

namespace MathlibExt.Geometry.Polytope.ProjectiveRigidity

open Module MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

variable {A I J : Type} [Fintype I]

/-- The second value vanishes when the first vanishes and is positive when the first is
positive. No condition is imposed when the first is negative. -/
@[expose] public def Tracks (x y : ℝ) : Prop := (x = 0 → y = 0) ∧ (0 < x → 0 < y)

/-- A change of the core vectors `a` and auxiliary pairs `q` preserving zeros and positive
coordinates. Every row nonnegative on `a` must have a corresponding row preserving zeros
and positive values on the core and on coordinate vectors, and all ties within pairs. -/
@[expose] public def PreservesRows (a a' : A → I → ℝ) (q q' : J → Bool → I → ℝ) : Prop :=
  (∀ x i, Tracks (a x i) (a' x i)) ∧ (∀ j b i, Tracks (q j b i) (q' j b i)) ∧
    ∀ p : I → ℝ, (∀ x, 0 ≤ p ⬝ᵥ a x) → ∃ r : I → ℝ,
      (∀ i, Tracks (p i) (r i)) ∧ (∀ x, Tracks (p ⬝ᵥ a x) (r ⬝ᵥ a' x)) ∧
      ∀ j, p ⬝ᵥ q j true = p ⬝ᵥ q j false → r ⬝ᵥ q' j true = r ⬝ᵥ q' j false

private lemma Tracks.scale {x y t : ℝ} (h : Tracks x y) (ht : 0 < t) : Tracks x (t * y) :=
  ⟨fun hx => by rw [h.1 hx, mul_zero], fun hx => mul_pos ht (h.2 hx)⟩

private abbrev Ambient (I J : Type) := (I → ℝ) × (J → ℝ)
private abbrev Label (A J : Type) := A ⊕ J × Bool

private noncomputable def lifted [DecidableEq J] (a : A → I → ℝ) (q : J → Bool → I → ℝ) :
    Label A J → Ambient I J
  | .inl x => (a x, 0)
  | .inr (j, b) => (q j b, Pi.single j 1)

private theorem split_form [Fintype J] (L : Ambient I J →ₗ[ℝ] ℝ) :
    ∃ (p : I → ℝ) (u : J → ℝ), ∀ x y, L (x, y) = p ⬝ᵥ x + u ⬝ᵥ y := by
  classical
  refine ⟨fun i => L (Pi.single i 1, 0), fun j => L (0, Pi.single j 1), fun x y => ?_⟩
  have hx : (∑ i, x i • (Pi.single i (1 : ℝ), (0 : J → ℝ))) = (x, 0) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hy : (∑ j, y j • ((0 : I → ℝ), Pi.single j (1 : ℝ))) = (0, y) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [show (x, y) = (x, (0 : J → ℝ)) + (0, y) by simp, ← hx, ← hy]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

variable [Fintype J]

private noncomputable def row (p : I → ℝ) (u : J → ℝ) : Ambient I J →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ p).coprod (dotProductBilin ℝ ℝ u)

private lemma row_core (p : I → ℝ) (u : J → ℝ) (x : I → ℝ) :
    row p u (x, 0) = p ⬝ᵥ x := by
  change p ⬝ᵥ x + u ⬝ᵥ (0 : J → ℝ) = _
  simp

private lemma row_pair [DecidableEq J] (p : I → ℝ) (u : J → ℝ) (x : I → ℝ) (j : J) :
    row p u (x, Pi.single j 1) = p ⬝ᵥ x + u j := by
  change p ⬝ᵥ x + u ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single_one]

variable [DecidableEq I]

private def Axes (q : J → Bool → I → ℝ) : Prop :=
  ∀ i : I, ∃ j, q j true = Pi.single i 1 ∧ q j false = 0

omit [Fintype I] [Fintype J] in
private theorem tracks_axes {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (i : I) :
    ∃ j t, 0 < t ∧ q j true = Pi.single i 1 ∧ q j false = 0 ∧
      q' j true = Pi.single i t ∧ q' j false = 0 := by
  obtain ⟨j, hj, hj'⟩ := axes i
  refine ⟨j, q' j true i, (hq j true i).2 (by simp [hj]), hj, hj', ?_, ?_⟩
  · funext k
    by_cases h : k = i
    · simp [h]
    rw [Pi.single_apply, ite_eq_right h]
    exact (hq j true k).1 (by simp [hj, h])
  · exact funext fun k => (hq j false k).1 (by simp [hj'])

omit [Fintype I] [Fintype J] in
private theorem spans [Finite I] [Finite J] [DecidableEq J]
    {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (L : Ambient I J →ₗ[ℝ] ℝ)
    (h : ∀ j b, L (q' j b, Pi.single j 1) = 0) : L = 0 := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨p, u, he⟩ := split_form L
  simp only [he, dotProduct_single_one] at h
  have hp : p = 0 := by
    funext i
    obtain ⟨j, t, ht, _, _, hj, hj'⟩ := tracks_axes axes hq i
    have hh := (h j true).trans (h j false).symm
    rw [hj, hj', add_left_inj, dotProduct_single, dotProduct_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right ht.ne'
  have hu : u = 0 := funext fun j => by simpa [hp] using h j true
  exact LinearMap.ext fun ⟨x, y⟩ => by simp [he, hp, hu]

private noncomputable def floorRow (p : I → ℝ) (q : J → Bool → I → ℝ) (j : J) :=
  -min (p ⬝ᵥ q j true) (p ⬝ᵥ q j false)

omit [DecidableEq I] [Fintype J] in
private lemma above_floor (p : I → ℝ) (q : J → Bool → I → ℝ) (j : J) (b : Bool) :
    0 ≤ p ⬝ᵥ q j b + floorRow p q j := by
  rw [floorRow, ← sub_eq_add_neg, sub_nonneg]
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

omit [Fintype J] in
/-- The subtracted minimum recovers ties. The distinguished axis pairs also detect
whether a row has a zero or a positive value in a given coordinate. -/
private theorem recover [Finite J] [DecidableEq J] {a a' : A → I → ℝ}
    {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (ha : ∀ x i, Tracks (a x i) (a' x i)) (hq : ∀ j b i, Tracks (q j b i) (q' j b i))
    (h : ∀ L : Ambient I J →ₗ[ℝ] ℝ, (∀ z, 0 ≤ L (lifted a q z)) →
      ∃ K : Ambient I J →ₗ[ℝ] ℝ, ∀ z, Tracks (L (lifted a q z)) (K (lifted a' q' z))) :
    PreservesRows a a' q q' := by
  let := Fintype.ofFinite J
  refine ⟨ha, hq, fun p hp => ?_⟩
  obtain ⟨K, hK⟩ := h (row p (floorRow p q)) (by
    rintro (x | ⟨j, b⟩)
    · rw [lifted, row_core]; exact hp x
    · rw [lifted, row_pair]; exact above_floor _ _ _ _)
  obtain ⟨r, u, hru⟩ := split_form K
  have H (j) (b) : Tracks (p ⬝ᵥ q j b + floorRow p q j) (r ⬝ᵥ q' j b + u j) := by
    simpa only [lifted, row_pair, hru, dotProduct_single_one] using hK (.inr (j, b))
  refine ⟨r, fun i => ?_, fun x => ?_, fun j hj => ?_⟩
  · obtain ⟨j, t, ht, hj, hz, hj', hz'⟩ := tracks_axes axes hq i
    have h₁ := H j true
    have h₂ := H j false
    simp only [floorRow, hj, hz, hj', hz', dotProduct_zero,
      dotProduct_single, zero_add] at h₁ h₂
    constructor
    · intro hi
      have hh := (h₁.1 (by simp [hi])).trans (h₂.1 (by simp [hi])).symm
      exact (mul_eq_zero.mp (add_eq_right.mp hh)).resolve_right ht.ne'
    · intro hi
      have hh := h₁.2 (by simpa [min_eq_right hi.le] using hi)
      rw [h₂.1 (by simp [min_eq_right hi.le]), add_zero] at hh
      exact pos_of_mul_pos_left hh ht.le
  · simpa only [lifted, row_core, hru, dotProduct_zero, add_zero] using hK (.inl x)
  · exact add_right_cancel (((H j true).1 (by simp [floorRow, hj])).trans
      ((H j false).1 (by simp [floorRow, hj])).symm)

omit [Fintype I] [Fintype J] in
private theorem isEquiv [Finite I] [Finite J] [DecidableEq J]
    {q q' : J → Bool → I → ℝ} (axes : Axes q)
    (hq : ∀ j b i, Tracks (q j b i) (q' j b i)) (M : Ambient I J →ₗ[ℝ] Ambient I J)
    (h : ∀ j b, (q' j b, Pi.single j 1) ∈ M.range) : Function.Bijective M := by
  have hs : Function.Surjective M := by
    rw [← LinearMap.range_eq_top]
    by_contra hn
    obtain ⟨L, hL, hk⟩ := M.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    exact hL (spans axes hq L fun j b => hk (h j b))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩

omit [Fintype J] in
/-- Transfer the coordinate rows first. Their values are coordinates in the second
realization, since the axis pairs and the height rows certify full rank. -/
private theorem normalize [Finite J] [DecidableEq J] {a : A → I → ℝ} {q : J → Bool → I → ℝ}
    (axes : Axes q) (ha : ∀ x i, 0 ≤ a x i) (hq : ∀ j b i, 0 ≤ q j b i)
    (Y : Label A J → Ambient I J)
    (h : ∀ L : Ambient I J →ₗ[ℝ] ℝ, (∀ z, 0 ≤ L (lifted a q z)) →
      ∃ K : Ambient I J →ₗ[ℝ] ℝ, ∀ z, Tracks (L (lifted a q z)) (K (Y z))) :
    ∃ (a' : A → I → ℝ) (q' : J → Bool → I → ℝ) (M : Ambient I J ≃ₗ[ℝ] Ambient I J),
      PreservesRows a a' q q' ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ M (Y z) = t • lifted a' q' z := by
  have first (i : I) := h ((LinearMap.proj i).comp (LinearMap.fst ℝ _ _)) (by
    rintro (x | ⟨j, b⟩)
    · exact ha x i
    · exact hq j b i)
  have second (j : J) := h ((LinearMap.proj j).comp (LinearMap.snd ℝ _ _)) (by
    rintro (x | ⟨k, b⟩)
    · exact le_rfl
    · change 0 ≤ (Pi.single k 1 : J → ℝ) j
      rw [Pi.single_apply]; split <;> simp)
  choose f hf using first
  choose g hg using second
  let M := (LinearMap.pi f).prod (LinearMap.pi g)
  let s := fun j b => g j (Y (.inr (j, b)))
  have hs (j) (b) : 0 < s j b := (hg j (.inr (j, b))).2 (by simp [lifted])
  let a' := fun x i => f i (Y (.inl x))
  let q' := fun j b i => (s j b)⁻¹ * f i (Y (.inr (j, b)))
  have hq' (j b i) : Tracks (q j b i) (q' j b i) :=
    (hf i (.inr (j, b))).scale (inv_pos.mpr (hs j b))
  have eq (z) : ∃ t : ℝ, 0 < t ∧ M (Y z) = t • lifted a' q' z := by
    rcases z with x | ⟨j, b⟩
    · refine ⟨1, one_pos, ?_⟩
      rw [one_smul]
      exact Prod.ext rfl (funext fun k => (hg k (.inl x)).1 rfl)
    refine ⟨s j b, hs j b, Prod.ext (funext fun i => ?_) (funext fun k => ?_)⟩
    · exact (mul_inv_cancel_left₀ (hs j b).ne' _).symm
    change g k (Y (.inr (j, b))) = s j b * (Pi.single j 1 : J → ℝ) k
    by_cases e : k = j
    · simp [e, s]
    rw [Pi.single_apply, ite_eq_right e, mul_zero]
    exact (hg k (.inr (j, b))).1 (by simp [lifted, e])
  let e := LinearEquiv.ofBijective M (isEquiv axes hq' M (by
    intro j b
    obtain ⟨t, ht, he⟩ := eq (.inr (j, b))
    exact ⟨t⁻¹ • Y (.inr (j, b)), by rw [map_smul, he, inv_smul_smul₀ ht.ne']; rfl⟩))
  refine ⟨a', q', e, recover axes (fun x i => hf i (.inl x)) hq' ?_, eq⟩
  intro L hL
  obtain ⟨K, hK⟩ := h L hL
  refine ⟨K.comp e.symm.toLinearMap, fun z => ?_⟩
  obtain ⟨t, ht, he⟩ := eq z
  have hz : e.symm (lifted a' q' z) = t⁻¹ • Y z := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, LinearEquiv.ofBijective_apply, he, inv_smul_smul₀ ht.ne']
  change Tracks _ (K (e.symm _))
  rw [hz, map_smul, smul_eq_mul]
  exact (hK z).scale (inv_pos.mpr ht)

/-- **Projective uniqueness by lifting pairs.** In a finite set of coordinates `I`, take a
nonempty finite family `a` of nonnegative core vectors exposed by individual rows, with a
common strictly positive row, and a finite family `q` of nonnegative pairs including each
coordinate vector paired with zero. Suppose each ordering of each
pair occurs strictly under a row positive on the core. If every realization preserving
rows maps linearly back to the given vectors, up to positive rescaling of each core
vector and each whole pair, then adjoining one height coordinate per pair gives a
projectively unique polytope of dimension `card I + card J - 1`, with one vertex per
core vector and two per pair. -/
public theorem exists_projectivelyUnique_of_pairs [Fintype A] [Nonempty A] {d : ℕ}
    (a : A → I → ℝ) (q : J → Bool → I → ℝ) (hd : Fintype.card I + Fintype.card J = d + 1)
    (axes : ∀ i : I, ∃ j, q j true = Pi.single i 1 ∧ q j false = 0)
    (ha : ∀ x i, 0 ≤ a x i) (hq : ∀ j b i, 0 ≤ q j b i)
    (positive : ∃ p : I → ℝ, ∀ x, 0 < p ⬝ᵥ a x)
    (expose : ∀ x, ∃ p : I → ℝ, p ⬝ᵥ a x = 0 ∧ ∀ y, y ≠ x → 0 < p ⬝ᵥ a y)
    (order : ∀ j b, ∃ p : I → ℝ, (∀ x, 0 < p ⬝ᵥ a x) ∧ p ⬝ᵥ q j b < p ⬝ᵥ q j (!b))
    (rigid : ∀ a' q', PreservesRows a a' q q' →
      ∃ D : (I → ℝ) →ₗ[ℝ] (I → ℝ), (∀ x, ∃ t : ℝ, 0 < t ∧ D (a' x) = t • a x) ∧
        ∀ j, ∃ t : ℝ, 0 < t ∧ ∀ b, D (q' j b) = t • q j b) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = Fintype.card A + Fintype.card J * 2 := by
  classical
  obtain ⟨p, hp⟩ := positive
  let X := lifted a q
  have hp' (z) : 0 < row p (fun j => floorRow p q j + 1) (X z) := by
    rcases z with x | ⟨j, b⟩
    · unfold X; rw [lifted, row_core]; exact hp x
    change 0 < row _ _ (q j b, Pi.single j 1)
    rw [row_pair, ← add_assoc]
    exact add_pos_of_nonneg_of_pos (above_floor ..) one_pos
  have hex (z) : ∃ L : Ambient I J →ₗ[ℝ] ℝ, L (X z) = 0 ∧ ∀ w, w ≠ z → 0 < L (X w) := by
    rcases z with x | ⟨j, b⟩
    · obtain ⟨r, hr, hr'⟩ := expose x
      refine ⟨row r (fun k => floorRow r q k + 1), (row_core ..).trans hr, ?_⟩
      rintro (y | ⟨k, c⟩) hn
      · unfold X; rw [lifted, row_core]; exact hr' y (mt (congrArg Sum.inl) hn)
      unfold X; rw [lifted, row_pair, ← add_assoc]
      exact add_pos_of_nonneg_of_pos (above_floor ..) one_pos
    obtain ⟨r, hr, hr'⟩ := order j b
    let u := fun k => if k = j then -(r ⬝ᵥ q j b) else floorRow r q k + 1
    refine ⟨row r u, by simp [X, lifted, row_pair, u], ?_⟩
    rintro (y | ⟨k, c⟩) hn
    · unfold X; rw [lifted, row_core]; exact hr y
    unfold X; rw [lifted, row_pair]
    by_cases h : k = j
    · subst k
      have hc : c = !b := by cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false,
        Bool.not_false, Bool.not_true]
      simpa [u, hc, ← sub_eq_add_neg] using sub_pos.mpr hr'
    rw [show u k = floorRow r q k + 1 by simp [u, h], ← add_assoc]
    exact add_pos_of_nonneg_of_pos (above_floor ..) one_pos
  have self (j b i) : Tracks (q j b i) (q j b i) := ⟨id, id⟩
  suffices ∃ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = Fintype.card (Label A J) by simpa [Label] using this
  apply exists_projectivelyUnique_of_rigid X (by simp [Ambient, finrank_prod, hd])
    (fun L hL => spans axes self L fun j b => hL (.inr (j, b))) _ hp' hex
  intro Y hY
  obtain ⟨a', q', e, he, he'⟩ := normalize axes ha hq Y hY
  obtain ⟨D, hD, hD'⟩ := rigid a' q' he
  choose s hs hs' using hD'
  let M := D.prodMap (LinearMap.mulLeft ℝ s)
  have hm (j b) : M (q' j b, Pi.single j 1) = s j • (q j b, Pi.single j 1) := by
    refine Prod.ext (hs' j b) (funext fun k => ?_)
    change s k * (Pi.single j 1 : J → ℝ) k = s j * (Pi.single j 1 : J → ℝ) k
    by_cases h : k = j <;> simp [h]
  have hb := isEquiv axes self M (by
    intro j b
    exact ⟨(s j)⁻¹ • (q' j b, Pi.single j 1), by rw [map_smul, hm, inv_smul_smul₀ (hs j).ne']⟩)
  refine ⟨e.trans (LinearEquiv.ofBijective M hb), fun z => ?_⟩
  obtain ⟨t, ht, h⟩ := he' z
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, h, map_smul]
  rcases z with x | ⟨j, b⟩
  · obtain ⟨r, hr, h⟩ := hD x
    refine ⟨t * r, mul_pos ht hr, ?_⟩
    change t • (D (a' x), s * 0) = _
    simp [X, lifted, h, mul_smul]
  exact ⟨t * s j, mul_pos ht (hs j), by unfold X; rw [lifted, lifted, hm, mul_smul]⟩

end MathlibExt.Geometry.Polytope.ProjectiveRigidity
