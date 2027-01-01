/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Approximation
public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.FiberObjects

/-!
# Descent of functions along finite families which reach all real points

Let `Y` be an affinoid perfectoid pair of characteristic `p` with a topologically nilpotent unit `t`
of its ring lying in its plus ring, and let `q j : V j ⟶ Y` be a finite family of morphisms of such
pairs such that every element of `realPoints Y.plus t` is the restriction of a real point of some
`V j`. Compatible elements of the rings of the `V j` come from an element of the ring of `Y`
(`exists_descent_family`).
-/

@[expose] public noncomputable section

open Topology NNReal CategoryTheory

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [hp : Fact p.Prime]

/-- Let `k : W ⟶ Z` be a morphism of affinoid perfectoid pairs of characteristic `p`, let `t` be a
unit of the ring of `Z`, and let `w ∈ realPoints Z.plus t`. Suppose that whenever `w a ≤ w b`, the
pullback of `a` to `W` is the product of the pullback of `b` and an element of the plus ring of `W`.
If the pullback of `α` to `W` is zero, then `w α = 0`. -/
theorem eq_zero_of_test_object {W Z : CharPPerfectoidPair p} (k : W ⟶ Z) {t : Z.ring}
    (hu : IsUnit t) {w : Valuation Z.ring ℝ≥0} (hw : w ∈ realPoints Z.plus t)
    (hk : ∀ a b, w a ≤ w b → ∃ d ∈ W.plus, k.hom a = k.hom b * d) {α : Z.ring}
    (hα : k.hom α = 0) : w α = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ≥0) ^ n < w α := _root_.exists_pow_lt_of_lt_one
    (zero_lt_iff.2 hne) (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  obtain ⟨d, -, hd⟩ := hk (t ^ n) α (by rw [map_pow, hw.2]; exact hn.le)
  rw [hα, zero_mul] at hd
  have : Nontrivial W.ring := CharP.nontrivial_of_char_ne_one hp.out.one_lt.ne'
  exact ((hu.pow n).map k.hom).ne_zero hd

/-- Let `h₁ : Z₁ ⟶ Y` and `h₂ : Z₂ ⟶ Y` be morphisms of affinoid perfectoid pairs of characteristic
`p`, and let `t` be a topologically nilpotent unit of the ring of `Y` lying in its plus ring. Let
`w₁ ∈ realPoints Z₁.plus t` and `w₂ ∈ realPoints Z₂.plus t` have the same restriction to the ring of
`Y`, where `t` also denotes its pullbacks. Let `α` and `β` be elements of the rings of `Z₁` and `Z₂`
which have the same pullback to every such pair `W` along any two morphisms to `Z₁` and `Z₂` with
the same composite to `Y`. Then for every natural number `n` there are elements `a` and `s` of the
ring of `Y`, with pullbacks also denoted `a` and `s`, such that `w₁ s ≠ 0`,
`w₁ (s * α - a) ≤ (1 / 2) ^ n * w₁ s` and `w₂ (s * β - a) ≤ (1 / 2) ^ n * w₂ s`. -/
theorem exists_common_fraction {Y Z₁ Z₂ : CharPPerfectoidPair p} (h₁ : Z₁ ⟶ Y) (h₂ : Z₂ ⟶ Y)
    {t : Y.ring} (ht : t ∈ Y.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    {w₁ : Valuation Z₁.ring ℝ≥0} (hw₁ : w₁ ∈ realPoints Z₁.plus (h₁.hom t))
    {w₂ : Valuation Z₂.ring ℝ≥0} (hw₂ : w₂ ∈ realPoints Z₂.plus (h₂.hom t))
    (hw : ∀ a, w₁ (h₁.hom a) = w₂ (h₂.hom a)) (α : Z₁.ring) (β : Z₂.ring)
    (hαβ : ∀ (W : CharPPerfectoidPair p) (k₁ : W ⟶ Z₁) (k₂ : W ⟶ Z₂), k₁ ≫ h₁ = k₂ ≫ h₂ →
      k₁.hom α = k₂.hom β) (n : ℕ) :
    ∃ a s : Y.ring, w₁ (h₁.hom s) ≠ 0 ∧
      w₁ (h₁.hom s * α - h₁.hom a) ≤ (1 / 2) ^ n * w₁ (h₁.hom s) ∧
        w₂ (h₂.hom s * β - h₂.hom a) ≤ (1 / 2) ^ n * w₂ (h₂.hom s) := by
  obtain ⟨W, k₁, k₂, hk, -, -, -, hdesc⟩ := exists_test_object h₁ h₂ ht hu hn (w₁.comap h₁.hom)
    w₁ w₂ (fun a b ↦ Iff.rfl) (fun a b ↦ by rw [← hw, ← hw]; rfl)
    (by
      rw [Valuation.comap_apply, hw₁.2, ← NNReal.coe_lt_coe]
      push_cast
      norm_num) hw₁.1 hw₂.1
  obtain ⟨a, s, hs, h1, h2⟩ := hdesc α β (hαβ W k₁ k₂ hk) n
  refine ⟨a, s, hs, ?_, ?_⟩
  · rwa [map_mul h₁.hom, map_mul w₁, map_pow, map_pow, hw₁.2] at h1
  · rwa [map_mul h₂.hom, map_mul w₂, map_pow, map_pow, hw₂.2] at h2

/-- Transfer of an approximation by a fraction from one valuation to another one with the same
restriction. -/
private theorem le_of_common_fraction {A B₀ B : Type*} [CommRing A] [CommRing B₀] [CommRing B]
    {v₀ : Valuation B₀ ℝ≥0} {v : Valuation B ℝ≥0} (f₀ : A →+* B₀) (f : A →+* B)
    (hf : ∀ a, v (f a) = v₀ (f₀ a)) {a s a' s' : A} {c₀ : B₀} {c : B} {ε : ℝ≥0}
    (hs' : v₀ (f₀ s') ≠ 0) (h1 : v₀ (f₀ s * c₀ - f₀ a) ≤ ε * v₀ (f₀ s))
    (h1' : v₀ (f₀ s' * c₀ - f₀ a') ≤ ε * v₀ (f₀ s'))
    (h2' : v (f s' * c - f a') ≤ ε * v (f s')) :
    v (f s * c - f a) ≤ ε * v (f s) := by
  have h3 : v (f (s * a' - s' * a)) ≤ ε * v₀ (f₀ s) * v₀ (f₀ s') := by
    rw [hf]
    have h4 : f₀ (s * a' - s' * a) =
        f₀ s' * (f₀ s * c₀ - f₀ a) - f₀ s * (f₀ s' * c₀ - f₀ a') := by
      rw [map_sub, map_mul, map_mul]; ring
    rw [h4]
    refine (v₀.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_comm]
      exact mul_le_mul_left h1 _
    · rw [map_mul]
      calc v₀ (f₀ s) * v₀ (f₀ s' * c₀ - f₀ a') ≤ v₀ (f₀ s) * (ε * v₀ (f₀ s')) :=
            mul_le_mul_right h1' _
        _ = _ := by ring
  have h5 : v (f s' * (f s * c - f a)) ≤ ε * v₀ (f₀ s) * v₀ (f₀ s') := by
    have h6 : f s' * (f s * c - f a) = f s * (f s' * c - f a') + f (s * a' - s' * a) := by
      rw [map_sub, map_mul, map_mul]; ring
    rw [h6]
    refine (v.map_add _ _).trans (max_le ?_ h3)
    rw [map_mul, hf]
    calc v₀ (f₀ s) * v (f s' * c - f a') ≤ v₀ (f₀ s) * (ε * v (f s')) := mul_le_mul_right h2' _
      _ = _ := by rw [hf]; ring
  rw [map_mul, hf, mul_comm] at h5
  rw [hf]
  exact le_of_mul_le_mul_right h5 (zero_lt_iff.2 hs')

section Family
variable {Y : CharPPerfectoidPair p} {t : Y.ring} {J : Type 1} [Finite J]
  {V : J → CharPPerfectoidPair p} (q : ∀ j, V j ⟶ Y)

/-- For a family `q j : V j ⟶ Y` of morphisms of affinoid perfectoid pairs of characteristic `p` and
an element `t` of the ring of `Y`, the type of pairs of an index `j` and a real point of `V j`
relative to the image of `t`, with the topology of the disjoint union. -/
abbrev FamilyPoints (t : Y.ring) : Type 1 := Σ j, realPoints (V j).plus ((q j).hom t)

/-- For a family `q j : V j ⟶ Y` of morphisms of affinoid perfectoid pairs of characteristic `p`,
the valued residue field at the real point given by an element of `FamilyPoints q t`. -/
abbrev familyField (x : FamilyPoints q t) : ValuedResidueField (x.2 : Valuation (V x.1).ring ℝ≥0) :=
  valuedResidueField _

omit [Finite J] in
/-- Let `Y` be an affinoid perfectoid pair of characteristic `p`, let `t` be a topologically
nilpotent unit of its ring lying in its plus ring, and let `q j : V j ⟶ Y` be morphisms of such
pairs such that every element of `realPoints Y.plus t` is the restriction of a real point of some
`V j`. Then `IsPointed` holds for the ring of `Y`, its plus ring, `t`, and the homomorphisms from
the ring of `Y` to the valued residue fields at the points of `FamilyPoints q t`. -/
theorem isPointed_family (ht : t ∈ Y.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    (hsurj : ∀ y ∈ realPoints Y.plus t, ∃ j, ∃ v ∈ realPoints (V j).plus ((q j).hom t),
      v.comap (q j).hom = y) :
    IsPointed p Y.plus t (fun x : FamilyPoints q t ↦ (familyField q x).val)
      (fun x ↦ (familyField q x).map.comp (q x.1).hom) := by
  have H := isPerfectTate_plus ht hu hn
  refine ⟨H.char, H.perfect, H.root, H.t_mem, H.t_unit, H.bounded, fun x d hd ↦ ?_, fun x ↦ ?_,
    fun w hw ↦ ?_⟩
  · rw [RingHom.comp_apply, ValuedResidueField.val_map]
    exact x.2.2.1 _ ((q x.1).plus d hd)
  · rw [RingHom.comp_apply, ValuedResidueField.val_map]
    exact x.2.2.2
  · obtain ⟨j, v, hv, rfl⟩ := hsurj w hw
    refine ⟨⟨j, v, hv⟩, fun a ↦ ?_⟩
    rw [RingHom.comp_apply, ValuedResidueField.val_map]
    rfl

/-- Let `q j : V j ⟶ Y`, for `j` in a finite type, be morphisms of affinoid perfectoid pairs of
characteristic `p`, and let `t` be a topologically nilpotent element of the ring of `Y`. Then
`FamilyPoints q t` is compact. -/
theorem compactSpace_family (hn : IsTopologicallyNilpotent t) :
    CompactSpace (FamilyPoints q t) := by
  have : ∀ j, CompactSpace (realPoints (V j).plus ((q j).hom t)) := fun j ↦
    compactSpace_realPoints (exists_pow_mul_mem_plus (hn.map (q j).continuous))
  infer_instance

/-- Let `Y` be an affinoid perfectoid pair of characteristic `p`, let `t` be a topologically
nilpotent unit of its ring lying in its plus ring, and let `q j : V j ⟶ Y`, for `j` in a finite
type, be morphisms of such pairs such that every element of `realPoints Y.plus t` is the restriction
of a real point of some `V j`. Let `c j` be an element of the ring of `V j` for every `j`, such that
`c j` and `c j'` have the same pullback to every such pair `W` along any two morphisms to `V j` and
`V j'` with the same composite to `Y`. Then for every natural number `N` there is an element `u` of
the ring of `Y` with `v (c j - u) ≤ (1 / 2) ^ N` for every `j` and every real point `v` of `V j`. -/
theorem exists_approx_family (ht : t ∈ Y.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    (hsurj : ∀ y ∈ realPoints Y.plus t, ∃ j, ∃ v ∈ realPoints (V j).plus ((q j).hom t),
      v.comap (q j).hom = y) (c : ∀ j, (V j).ring)
    (hc : ∀ (j j' : J) (W : CharPPerfectoidPair p) (a : W ⟶ V j) (b : W ⟶ V j'),
      a ≫ q j = b ≫ q j' → a.hom (c j) = b.hom (c j')) (N : ℕ) :
    ∃ u : Y.ring, ∀ j, ∀ v ∈ realPoints (V j).plus ((q j).hom t),
      v (c j - (q j).hom u) ≤ (1 / 2) ^ N := by
  have := compactSpace_family q (t := t) hn
  have H := isPointed_family q ht hu hn hsurj
  have hcont : ∀ a s : Y.ring, Continuous fun x : FamilyPoints q t ↦
      (familyField q x).val ((familyField q x).map.comp (q x.1).hom s *
        (familyField q x).map (c x.1) - (familyField q x).map.comp (q x.1).hom a) := by
    intro a s
    refine continuous_sigma fun j ↦ ?_
    have h1 : (fun v : realPoints (V j).plus ((q j).hom t) ↦
        (familyField q (⟨j, v⟩ : FamilyPoints q t)).val
          ((familyField q (⟨j, v⟩ : FamilyPoints q t)).map.comp (q j).hom s *
            (familyField q (⟨j, v⟩ : FamilyPoints q t)).map (c j) -
          (familyField q (⟨j, v⟩ : FamilyPoints q t)).map.comp (q j).hom a)) =
        fun v : realPoints (V j).plus ((q j).hom t) ↦
          (v : Valuation (V j).ring ℝ≥0) ((q j).hom s * c j - (q j).hom a) := by
      ext v
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, ValuedResidueField.val_map]
    change Continuous fun v : realPoints (V j).plus ((q j).hom t) ↦ _
    rw [h1]
    exact continuous_eval_realPoints _
  have hloc : ∀ x₀ : FamilyPoints q t, ∃ a s : Y.ring,
      (familyField q x₀).val ((familyField q x₀).map.comp (q x₀.1).hom s) ≠ 0 ∧
      ∀ x : FamilyPoints q t, (∀ b, (familyField q x).val ((familyField q x).map.comp
          (q x.1).hom b) = (familyField q x₀).val ((familyField q x₀).map.comp (q x₀.1).hom b)) →
        (familyField q x).val ((familyField q x).map.comp (q x.1).hom s *
          (familyField q x).map (c x.1) - (familyField q x).map.comp (q x.1).hom a) ≤
          (1 / 2) ^ ((N + 2 : ℕ) : ℤ) *
            (familyField q x).val ((familyField q x).map.comp (q x.1).hom s) := by
    rintro ⟨j₀, v₀, hv₀⟩
    obtain ⟨a, s, hs, h1, -⟩ := exists_common_fraction (q j₀) (q j₀) ht hu hn hv₀ hv₀
      (fun _ ↦ rfl) (c j₀) (c j₀) (hc j₀ j₀) (N + 2)
    refine ⟨a, s, by rwa [RingHom.comp_apply, ValuedResidueField.val_map], ?_⟩
    rintro ⟨j, v, hv⟩ hb
    have hb' : ∀ b, v ((q j).hom b) = v₀ ((q j₀).hom b) := fun b ↦ by
      have := hb b
      rwa [RingHom.comp_apply, RingHom.comp_apply, ValuedResidueField.val_map,
        ValuedResidueField.val_map] at this
    obtain ⟨a', s', hs', h1', h2'⟩ := exists_common_fraction (q j₀) (q j) ht hu hn hv₀ hv
      (fun b ↦ (hb' b).symm) (c j₀) (c j) (hc j₀ j) (N + 2)
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, ValuedResidueField.val_map,
      ValuedResidueField.val_map, zpow_natCast]
    exact le_of_common_fraction (q j₀).hom (q j).hom hb' hs' h1 h1' h2'
  obtain ⟨u, hu'⟩ := H.exists_approx (fun x ↦ (familyField q x).map (c x.1)) hcont
    ((N + 2 : ℕ) : ℤ) hloc
  refine ⟨u, fun j v hv ↦ ?_⟩
  have h1 := hu' ⟨j, v, hv⟩
  rw [RingHom.comp_apply, ← map_sub, ValuedResidueField.val_map] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← zpow_natCast]
  congr 1
  push_cast
  ring

end Family

/-! ### Passage to the limit -/

/-- Let `P` be an affinoid perfectoid pair of characteristic `p`, let `t` be a topologically
nilpotent unit of its ring lying in its plus ring, and let `N` be a natural number. An element `a`
with `v a ≤ (1 / 2) ^ (N + 2)` for every `v ∈ realPoints P.plus t` is the product of `t ^ N` and an
element of the plus ring. -/
theorem mem_scaled_of_realPoints {P : CharPPerfectoidPair p} {t : P.ring} (ht : t ∈ P.plus)
    (hu : IsUnit t) (hn : IsTopologicallyNilpotent t) {a : P.ring} {N : ℕ}
    (ha : ∀ v ∈ realPoints P.plus t, v a ≤ (1 / 2) ^ (N + 2)) : a ∈ scaled P.plus t N := by
  have H := isPerfectTate_plus ht hu hn
  obtain ⟨τ, hτ⟩ := hu
  have h1 : t ^ 2 * (((τ⁻¹ : P.ringˣ) : P.ring) ^ (N + 2) * a) ∈ P.plus :=
    sq_mul_mem_of_realPoints hp.out.one_lt H.root H.t_mem H.t_unit H.bounded fun w hw ↦ by
      have h2 : w (((τ⁻¹ : P.ringˣ) : P.ring) ^ (N + 2)) * (1 / 2) ^ (N + 2) = 1 := by
        rw [← hw.2, map_pow, ← mul_pow, ← map_mul, ← hτ, Units.inv_mul, map_one, one_pow]
      rw [map_mul, ← h2]
      exact mul_le_mul_right (ha w hw) _
  refine ⟨_, h1, ?_⟩
  change t ^ N * (t ^ 2 * (((τ⁻¹ : P.ringˣ) : P.ring) ^ (N + 2) * a)) = a
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← mul_pow, ← hτ, Units.mul_inv, one_pow, one_mul]

/-- Let `t` be a topologically nilpotent unit of the ring of a complete uniform Tate Huber pair `P`,
and let `s` be a sequence in this ring such that `s N - s M` belongs to the subgroup
`t ^ N * P.plus` for all natural numbers `N ≤ M`. Then there is an element `b` of the ring such that
`s N - b` belongs to `t ^ N * P.plus` for every natural number `N`. -/
theorem exists_limit {P : HuberPair} {t : P.ring} (hu : IsUnit t)
    (hn : IsTopologicallyNilpotent t) (s : ℕ → P.ring)
    (hs : ∀ N M, N ≤ M → s N - s M ∈ scaled P.plus t N) :
    ∃ b : P.ring, ∀ N, s N - b ∈ scaled P.plus t N := by
  have hB := hasTateBasis_plus hu hn
  have hcau : CauchySeq s := by
    rw [cauchySeq_iff]
    intro V hV
    rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨n, -, hn'⟩ := hB.mem_iff.1 hW
    refine ⟨n, fun k hk l hl ↦ hWV ?_⟩
    have h1 : s l - s k = (s n - s k) - (s n - s l) := by ring
    change s l - s k ∈ W
    rw [h1]
    exact hn' ((scaled P.plus t n).sub_mem (hs n k hk) (hs n l hl))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨b, fun N ↦ ?_⟩
  have hcl : IsClosed (scaled P.plus t N : Set P.ring) :=
    AddSubgroup.isClosed_of_isOpen _ (hB.isOpen_scaled N)
  have h1 : Filter.Tendsto (fun M ↦ s N - s M) Filter.atTop (𝓝 (s N - b)) :=
    tendsto_const_nhds.sub hb
  exact hcl.mem_of_tendsto h1 ((Filter.eventually_ge_atTop N).mono fun M hM ↦ hs N M hM)

section FamilyLimit
variable {Y : CharPPerfectoidPair p} {t : Y.ring} {J : Type 1} [Finite J]
  {V : J → CharPPerfectoidPair p} (q : ∀ j, V j ⟶ Y)

/-- Let `Y` be an affinoid perfectoid pair of characteristic `p`, let `t` be a topologically
nilpotent unit of its ring lying in its plus ring, and let `q j : V j ⟶ Y`, for `j` in a finite
type, be morphisms of such pairs such that every element of `realPoints Y.plus t` is the restriction
of a real point of some `V j`. Let `c j` be an element of the ring of `V j` for every `j`, such that
`c j` and `c j'` have the same pullback to every such pair `W` along any two morphisms to `V j` and
`V j'` with the same composite to `Y`. Then there is an element of the ring of `Y` whose pullback to
`V j` is `c j` for every `j`. -/
theorem exists_descent_family (ht : t ∈ Y.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    (hsurj : ∀ y ∈ realPoints Y.plus t, ∃ j, ∃ v ∈ realPoints (V j).plus ((q j).hom t),
      v.comap (q j).hom = y) (c : ∀ j, (V j).ring)
    (hc : ∀ (j j' : J) (W : CharPPerfectoidPair p) (a : W ⟶ V j) (b : W ⟶ V j'),
      a ≫ q j = b ≫ q j' → a.hom (c j) = b.hom (c j')) :
    ∃ b : Y.ring, ∀ j, (q j).hom b = c j := by
  choose u hu' using fun N : ℕ ↦ exists_approx_family q ht hu hn hsurj c hc (N + 2)
  obtain ⟨b, hb⟩ := exists_limit hu hn u fun N M hNM ↦ by
    refine mem_scaled_of_realPoints ht hu hn fun y hy ↦ ?_
    obtain ⟨j, v, hv, rfl⟩ := hsurj y hy
    have h1 : (q j).hom (u N - u M) = (c j - (q j).hom (u M)) - (c j - (q j).hom (u N)) := by
      rw [map_sub]; ring
    rw [Valuation.comap_apply, h1]
    refine (v.map_sub _ _).trans (max_le ((hu' M j v hv).trans ?_) (hu' N j v hv))
    exact pow_le_pow_of_le_one zero_le (by
      rw [← NNReal.coe_le_coe]; push_cast; norm_num) (by omega)
  refine ⟨b, fun j ↦ ?_⟩
  have hnj := hn.map (q j).continuous
  rw [← sub_eq_zero]
  refine eq_zero_of_realPoints ((q j).plus t ht) (hu.map (q j).hom) hnj fun v hv ↦ ?_
  by_contra hne
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ≥0) ^ N < v ((q j).hom b - c j) :=
    _root_.exists_pow_lt_of_lt_one (zero_lt_iff.2 hne)
      (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  refine absurd hN (not_lt.2 ?_)
  obtain ⟨d, hd, h2⟩ := hb N
  have h2' : t ^ N * d = u N - b := h2
  have h1 : (q j).hom b - c j = -((q j).hom (t ^ N * d)) - (c j - (q j).hom (u N)) := by
    rw [h2', map_sub]; ring
  rw [h1]
  refine (v.map_sub _ _).trans (max_le ?_ ((hu' N j v hv).trans ?_))
  · rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, hv.2]
    exact mul_le_of_le_one_right' (hv.1 _ ((q j).plus d hd))
  · exact pow_le_pow_of_le_one zero_le (by
      rw [← NNReal.coe_le_coe]; push_cast; norm_num) (by omega)

omit [Finite J] in
/-- Let `Y` be an affinoid perfectoid pair of characteristic `p`, let `t` be a topologically
nilpotent unit of its ring lying in its plus ring, and let `q j : V j ⟶ Y` be morphisms of such
pairs such that every element of `realPoints Y.plus t` is the restriction of a real point of some
`V j`. An element of the ring of `Y` whose pullback to every `V j` is zero is zero. -/
theorem eq_zero_of_family (ht : t ∈ Y.plus) (hu : IsUnit t) (hn : IsTopologicallyNilpotent t)
    (hsurj : ∀ y ∈ realPoints Y.plus t, ∃ j, ∃ v ∈ realPoints (V j).plus ((q j).hom t),
      v.comap (q j).hom = y) {b : Y.ring} (hb : ∀ j, (q j).hom b = 0) : b = 0 := by
  refine eq_zero_of_realPoints ht hu hn fun y hy ↦ ?_
  obtain ⟨j, v, hv, rfl⟩ := hsurj y hy
  rw [Valuation.comap_apply, hb, map_zero]

end FamilyLimit

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
