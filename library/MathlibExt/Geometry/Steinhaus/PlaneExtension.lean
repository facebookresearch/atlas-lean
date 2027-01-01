/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.RationalPlanes
public import MathlibExt.Geometry.Steinhaus.FiniteNets

/-!
# Extending a partial transversal within one support

For each unit-direction plane of the current support, keep a presentation in which
the points already chosen have feasible coordinates. A missing lattice can
be filled by refining that presentation. Choosing the new representative
to avoid rational squared distances outside the plane leaves at most one
point in each other unit-direction plane through the new point.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ

variable {v u x y : ℂ} {s : Finset ℂ} {S P : Set ℂ}

private def Fits (S P : Set ℂ) : Prop :=
  ∃ v u : ℂ, u * cj u = 1 ∧ plane v u = P ∧
    Feasible {r ∈ rationalGrid | v + u * r ∈ S}

/-- For each unit-direction plane with parameter support `s`, there exists
a unit-direction presentation of that plane in which the coordinates of
all its points in `S` form a feasible set. -/
public def Prepared (S : Set ℂ) (s : Finset ℂ) : Prop :=
  ∀ v u : ℂ, u * cj u = 1 → planeSupport v u = s → Fits S (plane v u)

private theorem fits_subsingleton (hu : u * cj u = 1) (h : (S ∩ plane v u).Subsingleton) :
    Fits S (plane v u) := by
  have h0 : u ≠ 0 := by intro he; simp [he] at hu
  refine ⟨v, u, hu, rfl, feasible_subsingleton ?_ (fun _ hr => hr.1)⟩
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  have he := h (x := v + u * a) (y := v + u * b) ⟨ha', a, ha, rfl⟩ ⟨hb', b, hb, rfl⟩
  exact mul_left_cancel₀ h0 (add_left_cancel he)

private theorem Fits.unique (h : Fits S P) (hx : x ∈ S ∩ P) (hy : y ∈ S ∩ P)
    (n : ℤ) (hn : (x - y) * cj (x - y) = n) : x = y := by
  obtain ⟨v, u, hu, rfl, h⟩ := h
  obtain ⟨hx, a, ha, rfl⟩ := hx
  obtain ⟨hy, b, hb, rfl⟩ := hy
  rw [add_sub_add_left_eq_sub, ← mul_sub, map_mul, mul_mul_mul_comm, hu, one_mul] at hn
  rw [h.eq_of_integer (x := a) (y := b) ⟨ha, hx⟩ ⟨hb, hy⟩ n hn]

/-- If all point supports in `S` have size strictly less than `s.card`,
then `S` is prepared for support `s`. -/
public theorem prepared_of_smaller (h : ∀ y ∈ S, (support y).card < s.card) :
    Prepared S s := by
  intro v u hu hs
  apply fits_subsingleton hu
  rintro x ⟨hx, hxp⟩ y ⟨hy, hyp⟩
  by_contra hne
  rw [← hs, planeSupport_pair hxp hyp hne] at h
  rcases comparable_supports (plane_distance hu hxp hyp) with hxy | hyx
  · have ht := h y hy
    rw [Finset.union_eq_right.mpr hxy] at ht
    exact (lt_irrefl _) ht
  · have ht := h x hx
    rw [Finset.union_eq_left.mpr hyx] at ht
    exact (lt_irrefl _) ht

private theorem rational_coordinates {a b : ℂ} (hu : u * cj u = 1) (hb : b * cj b = 1)
    (he : plane a b = plane v u) :
    ∃ t ∈ rationalGrid, ∃ w ∈ rationalGrid, w * cj w = 1 ∧
      ∀ r ∈ lattice t w, a + b * r ∈ lattice v u := by
  have hv : v ∈ plane a b := by rw [he]; exact ⟨0, zero_mem _, by simp⟩
  have hv' : v + u ∈ plane a b := by rw [he]; exact ⟨1, one_mem _, by simp⟩
  obtain ⟨t, ht, ht'⟩ := hv
  obtain ⟨q, hq, hq'⟩ := hv'
  have hw : b * (q - t) = u := by rw [mul_sub]; linear_combination hq' - ht'
  refine ⟨t, ht, _, sub_mem hq ht, ?_, ?_⟩
  · rwa [← hw, map_mul, mul_mul_mul_comm, hb, one_mul] at hu
  · rintro _ ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    dsimp only
    rw [mul_add, ← add_assoc, ht', ← mul_assoc, hw]

private theorem Fits.subgrid (h : Fits S (plane v u)) (hu : u * cj u = 1)
    (hm : ∀ x ∈ S, x ∉ lattice v u) :
    ∃ p d : ℂ, d ≠ 0 ∧ (∃ n : ℤ, d * cj d = n) ∧
      ∀ z, p + d * grid z ∈ lattice v u ∧ Fits (insert (p + d * grid z) S) (plane v u) := by
  obtain ⟨a, b, hb, he, hf⟩ := h
  have h0 : b ≠ 0 := by intro e; simp [e] at hb
  obtain ⟨t, ht, w, hw, hn, hl⟩ := rational_coordinates hu hb he
  obtain ⟨r, hr, m, hm', hstep⟩ := hf.extend ht hw hn fun q hq hqw => hm _ hq.2 (hl q hqw)
  refine ⟨a + b * r, b * m, mul_ne_zero h0 (Nat.cast_ne_zero.mpr hm'.ne'), ?_, ?_⟩
  · refine ⟨(m : ℤ) * m, ?_⟩
    rw [map_mul, map_natCast, mul_mul_mul_comm, hb, one_mul, Int.cast_mul, Int.cast_natCast]
  intro z
  rw [mul_assoc b, add_assoc, ← mul_add]
  obtain ⟨hz, hnew⟩ := hstep z
  refine ⟨hl _ hz, a, b, hb, he, ?_⟩
  have hmem := add_mem hr (mul_mem (natCast_mem rationalGrid m) (grid_mem z))
  have heq : {q ∈ rationalGrid | a + b * q ∈ insert (a + b * (r + m * grid z)) S} =
      insert (r + m * grid z) {q ∈ rationalGrid | a + b * q ∈ S} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, add_right_inj, mul_right_inj' h0]
    grind
  rwa [heq]

private theorem prepared_insert (hp : Prepared S s) (hx : x ∈ P) (hf : Fits (insert x S) P)
    (ha : ∀ y ∈ S, y ∉ P → (x - y) * cj (x - y) ∉ rationalGrid) :
    Prepared (insert x S) s := by
  intro v u hu hs
  by_cases he : plane v u = P
  · rwa [he]
  by_cases hxp : x ∈ plane v u
  · have hsingle : ∀ y ∈ insert x S ∩ plane v u, y = x := by
      rintro y ⟨hy | hy, hy'⟩
      · exact hy
      by_contra hne
      have hym : y ∈ P := by
        by_contra hn
        exact ha y hy hn (plane_distance hu hxp hy')
      obtain ⟨p, d, _, rfl, _⟩ := hf
      exact he ((plane_pair hxp hy' (Ne.symm hne)).trans (plane_pair hx hym (Ne.symm hne)).symm)
    apply fits_subsingleton hu
    exact fun a ha b hb => (hsingle a ha).trans (hsingle b hb).symm
  obtain ⟨a, b, hb, hab, hfit⟩ := hp v u hu hs
  refine ⟨a, b, hb, hab, ?_⟩
  have heq : {q ∈ rationalGrid | a + b * q ∈ insert x S} =
      {q ∈ rationalGrid | a + b * q ∈ S} := by
    ext q
    constructor
    · rintro ⟨hq, hxq | hq'⟩
      · exact (hxp (hab ▸ (show x ∈ plane a b from ⟨q, hq, hxq⟩))).elim
      · exact ⟨hq, hq'⟩
    · exact fun ⟨hq, hq'⟩ => ⟨hq, Or.inr hq'⟩
  rwa [heq]

private theorem separated_insert (hS : Separated S) (hx : x ∈ P) (hf : Fits (insert x S) P)
    (ha : ∀ y ∈ S, y ∉ P → (x - y) * cj (x - y) ∉ rationalGrid) :
    Separated (insert x S) := by
  have he : ∀ y ∈ S, ∀ k : ℤ, (x - y) * cj (x - y) = k → x = y := by
    intro y hy k hk
    by_cases hyp : y ∈ P
    · exact hf.unique ⟨Or.inl rfl, hx⟩ ⟨Or.inr hy, hyp⟩ k hk
    exact (ha _ hy hyp (hk.symm ▸ intCast_mem rationalGrid k)).elim
  rintro a (rfl | ha') b (rfl | hb) k hk
  · rfl
  · exact he b hb k hk
  · exact (he a ha' k (by rw [← neg_sub a, map_neg, neg_mul_neg, hk])).symm
  · exact hS a ha' b hb k hk

/-- In a separated set prepared for `s` with support sizes at most `s.card`
and just finitely many points of support `s`, any missing unit-direction lattice
of parameter support `s` can be hit by adjoining one point of support `s`
while preserving separation and preparation. -/
public theorem extend_plane (hS : Separated S) (hp : Prepared S s)
    (hsize : ∀ y ∈ S, (support y).card ≤ s.card) (hf : {y ∈ S | support y = s}.Finite)
    (hu : u * cj u = 1) (hs : planeSupport v u = s) (hm : ∀ x ∈ S, x ∉ lattice v u) :
    ∃ x ∈ lattice v u, support x = s ∧ Separated (insert x S) ∧ Prepared (insert x S) s := by
  obtain ⟨p, d, hd, ⟨n, hn⟩, hstep⟩ := (hp v u hu hs).subgrid hu hm
  have h₀ : p ∈ plane v u := lattice_subset_plane v u (by simpa using (hstep 0).1)
  have h₁ : p + d ∈ plane v u :=
    lattice_subset_plane v u (by simpa [grid] using (hstep (1, 0)).1)
  have h₂ : p ∈ plane p d := ⟨0, zero_mem _, by simp⟩
  have h₃ : p + d ∈ plane p d := ⟨1, one_mem _, by simp⟩
  have hne : p ≠ p + d := by simpa using hd
  have he : plane v u = plane p d := (plane_pair h₀ h₁ hne).trans (plane_pair h₂ h₃ hne).symm
  have hs' : planeSupport p d = s := by
    rw [← hs, planeSupport_pair h₀ h₁ hne, planeSupport_pair h₂ h₃ hne]
  obtain ⟨z, hz, ha⟩ := grid_choice hS hd hn hs' hsize hf
  rw [← he] at ha
  obtain ⟨hx, hfit⟩ := hstep z
  have hxp := lattice_subset_plane _ _ hx
  exact ⟨_, hx, hz, separated_insert hS hxp hfit ha, prepared_insert hp hxp hfit ha⟩

end MathlibExt.Geometry.Steinhaus
