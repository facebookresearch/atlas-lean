/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.LocalComparison

/-!
# Comparing the two complexes by evaluation on charts

On a basis open the head on the identity flag detects cohomology by the
contraction. On a coordinate chart of dimension `d < p`, this evaluation identifies
the second comparison map with the affine Cartier representatives. In degree
zero every boundary is zero, and above the dimension every input form
on the chart vanishes.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open CategoryTheory Opposite Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

variable {d : ℕ}

private theorem closed_head (hU : U ∈ S.opens) {z : Raw S U} (hz : delta z = 0) :
    deRham (ZMod p) _ (head hU le_rfl z) = 0 := by
  rw [← head_delta, hz, map_zero]

private theorem eval_aug (hU : U ∈ S.opens) (x : Omega X U) :
    head hU le_rfl (aug S x) = x := by
  rw [head_aug, rest_self]

private theorem eval_split (hd : d < p) (hU : U ∈ S.charts d) (x : part X U n) :
    head hU.1 le_rfl (splitMap S U n x) = mapₛₗ _ (S.lift U hU.1).zeta x.val := by
  by_cases h : n ≤ d
  · exact split_head S x hU.1 (h.trans_lt hd)
  · obtain ⟨g, hg⟩ := hU.2.2
    rw [vanish g hg (lt_of_not_ge h) x, map_zero, map_zero, Submodule.coe_zero, map_zero]

private theorem detects (hd : d < p) (hU : U ∈ S.charts d) (x : part X U n)
    (t : Omega X U) (ht : deRham (ZMod p) _ t = head hU.1 le_rfl (splitMap S U n x)) :
    x = 0 := by
  have : Nonempty U := hU.2.1
  obtain ⟨g, hg⟩ := hU.2.2
  rw [eval_split hd hU] at ht
  exact ((S.lift U hU.1).affine g hg n).2 x t ht

private theorem represents (hd : d < p) (hU : U ∈ S.charts d) (z : space S U n)
    (hz : delta z.val = 0) :
    ∃ (x : part X U n) (t : Omega X U),
      deRham (ZMod p) _ t = head hU.1 le_rfl (z.val - splitMap S U n x) := by
  have : Nonempty U := hU.2.1
  obtain ⟨g, hg⟩ := hU.2.2
  obtain ⟨x, t, ht⟩ := ((S.lift U hU.1).affine g hg n).1
    ⟨_, head_mem hU.1 le_rfl z.property⟩ (closed_head hU.1 hz)
  exact ⟨x, t, by rw [map_sub, eval_split hd hU]; exact ht⟩

private theorem lift_zero (hd : d < p) (hU : U ∈ S.charts d) (z : space S U 0)
    (hz : delta z.val = 0) : ∃ x : part X U 0, z.val - splitMap S U 0 x = 0 := by
  obtain ⟨x, t, ht⟩ := represents hd hU z hz
  let w := z.val - splitMap S U 0 x
  have hw : w ∈ space S U 0 := Submodule.sub_mem _ z.property (split_mem S x)
  have e : delta w = 0 := by unfold w; rw [delta_sub, hz, split_closed, sub_self]
  have h := contract hU.1 e
  have h' := boundary_degree_zero t (ht.symm ▸ head_mem hU.1 le_rfl hw)
  rw [tail_vanish _ _ hw, delta_zero, ← ht, h', aug_zero, sub_zero] at h
  exact ⟨x, h.symm⟩

private theorem lift_succ (hd : d < p) (hU : U ∈ S.charts d) (z : space S U (n + 1))
    (hz : delta z.val = 0) :
    ∃ (x : part X U (n + 1)) (y : space S U n), delta y.val = z.val - splitMap S U (n + 1) x := by
  obtain ⟨x, t, ht⟩ := represents hd hU z hz
  let w := z.val - splitMap S U (n + 1) x
  have hw : w ∈ space S U (n + 1) := Submodule.sub_mem _ z.property (split_mem S x)
  have e : delta w = 0 := by unfold w; rw [delta_sub, hz, split_closed, sub_self]
  obtain ⟨s, hs⟩ := boundary_degree_succ t (ht.symm ▸ head_mem hU.1 le_rfl hw)
  refine ⟨x, ⟨tail hU.1 le_rfl w + aug S s.val,
    Submodule.add_mem _ (tail_mem _ _ hw) (aug_mem s.property)⟩, ?_⟩
  change delta (tail hU.1 le_rfl w + aug S s.val) = w
  rw [delta_add, contract _ e, delta_aug, hs, ht, sub_add_cancel]

variable (S)

private theorem total_d (n : ℕ) : (total S).d n (n + 1) = differential S n :=
  CochainComplex.of_d _ _ _

omit [Fact p.Prime] in
private theorem ordinary_d (n : ℕ) : (ordinary X).d n (n + 1) = 0 :=
  CochainComplex.of_d (formsPresheaf p X) (fun _ => 0) n

private theorem twisted_d (n : ℕ) :
    (Differential.deRham p X).presheafComplex.d n (n + 1) = deRhamMap p X n :=
  CochainComplex.of_d _ _ _

omit [Fact p.Prime] in
private theorem initial_zero
    (K : CochainComplex (PresheafOfModulesOfCommRing X.left.presheaf) ℕ) :
    K.d 0 0 = 0 :=
  K.shape _ _ (by simp)

theorem augmentation_quasiIso : QuasiIso ((onSheaves X).map (augmentation S)) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    apply compare_at _ S.basis 0 0 1 (by simp) (by simp)
    · intro U hU x _ y hy
      rw [initial_zero] at hy ⊢
      refine ⟨0, Subtype.ext ?_⟩
      have eq : (0 : Raw S U) = aug S x.val := congrArg Subtype.val hy
      exact (congrArg (head hU le_rfl) eq).trans (eval_aug hU _)
    · intro U hU z hz
      rw [total_d] at hz
      have e : delta z.val = 0 := congrArg Subtype.val hz
      rw [twisted_d, initial_zero]
      refine ⟨⟨_, head_mem hU le_rfl z.property⟩, Subtype.ext (closed_head hU e), 0, ?_⟩
      have h := contract hU e
      rw [tail_vanish _ _ z.property, delta_zero] at h
      exact Subtype.ext h
  | succ n =>
    apply compare_at _ S.basis n (n + 1) (n + 2) (by simp) (by simp)
    · intro U hU x _ y hy
      rw [total_d] at hy
      rw [twisted_d]
      have eq : delta y.val = aug S x.val := congrArg Subtype.val hy
      refine ⟨⟨_, head_mem hU le_rfl y.property⟩, Subtype.ext ?_⟩
      exact (head_delta hU le_rfl y.val).symm.trans
        ((congrArg (head hU le_rfl) eq).trans (eval_aug hU _))
    · intro U hU z hz
      rw [total_d] at hz
      rw [twisted_d, total_d]
      have e : delta z.val = 0 := congrArg Subtype.val hz
      exact ⟨⟨_, head_mem hU le_rfl z.property⟩, Subtype.ext (closed_head hU e),
        ⟨_, tail_mem hU le_rfl z.property⟩, Subtype.ext (contract hU e)⟩

theorem splitting_quasiIso [SmoothOfRelativeDimension d X.hom] (hd : d < p) :
    QuasiIso ((onSheaves X).map (splitting S)) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    apply compare_at _ (S.chart_basis d) 0 0 1 (by simp) (by simp)
    · intro U hU x _ y hy
      rw [initial_zero] at hy ⊢
      have eq : (0 : Raw S U) = splitMap S U 0 x := congrArg Subtype.val hy
      refine ⟨0, (detects hd hU x 0 ?_).symm⟩
      rw [map_zero, ← eq, map_zero]
    · intro U hU z hz
      rw [total_d] at hz
      rw [ordinary_d, initial_zero]
      obtain ⟨x, hx⟩ := lift_zero hd hU z (congrArg Subtype.val hz)
      exact ⟨x, rfl, 0, Subtype.ext hx.symm⟩
  | succ n =>
    apply compare_at _ (S.chart_basis d) n (n + 1) (n + 2) (by simp) (by simp)
    · intro U hU x _ y hy
      rw [total_d] at hy
      rw [ordinary_d]
      have eq : delta y.val = splitMap S U (n + 1) x := congrArg Subtype.val hy
      refine ⟨0, (detects hd hU x (head hU.1 le_rfl y.val) ?_).symm⟩
      rw [← head_delta, eq]
    · intro U hU z hz
      rw [total_d] at hz
      rw [ordinary_d, total_d]
      obtain ⟨x, y, hy⟩ := lift_succ hd hU z (congrArg Subtype.val hz)
      exact ⟨x, rfl, y, Subtype.ext hy⟩

end MathlibExt.AlgebraicGeometry.DeligneIllusie
