/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrillNoetherPencil
import Mathlib.Tactic

noncomputable section

/-!
# Affine families of equivalent subspaces

For finite-dimensional subspaces `M`, `B` and `D` of an extension of an algebraically closed
field, let `H ≤ M` and `e = dim D < dim M`. If the multiplier dimensions into `M` and `H` on the
series locus are constantly `r + 1` and `r`, respectively, `has_family` supplies compatible affine
frames on a principal cover of the punctured cone and equivalent moving quotients with kernel
planes not contained in `H`.
-/

open scoped Pointwise

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {M H V : Submodule k K} {r : ℕ}

-- The condition that an endomorphism be scalar multiplication in the function field after applying
-- `R`.
private def Acts (R T : M →ₗ[k] M) := ∃ z : K, ∀ x : M, (T x).val = z * (R x).val

-- Image subspace in the function field.
private def imageField (T : M →ₗ[k] M) := T.range.map M.subtype

-- A retraction onto a plane and a split basis of multiplication maps adapted to the image
-- condition in `H`.
private structure SeriesFrame (M H V : Submodule k K) (r : ℕ) where
  R : M →ₗ[k] M
  image : imageField R = V
  fixed : ∀ x : M, x.val ∈ V → R x = x
  basis : (k × (Fin r → k)) →ₗ[k] (M →ₗ[k] M)
  coord : (M →ₗ[k] M) →ₗ[k] k × (Fin r → k)
  split : ∀ x, coord (basis x) = x
  onto : ∀ T, Acts R T ↔ T ∈ basis.range
  mark : ∀ x, imageField (basis x) ≤ H ↔ x.1 = 0

namespace SeriesFrame

variable (L N O : SeriesFrame M H V r)

-- Normalized multiplication in affine coordinates.
private def atVec (x : Fin r → k) := L.basis (1, x)

private theorem rep (v : k × (Fin r → k)) : Acts L.R (L.basis v) :=
  (L.onto _).mpr (LinearMap.mem_range_self _ _)

private theorem mem (x : M) : (L.R x).val ∈ V := L.image.le ⟨_, ⟨x, rfl⟩, rfl⟩

private theorem retract (v : k × (Fin r → k)) (x : M) : L.basis v (N.R (L.R x)) = L.basis v x := by
  rw [N.fixed _ (L.mem _)]
  obtain ⟨z, hz⟩ := L.rep v
  exact Subtype.ext ((hz _).trans (by rw [L.fixed _ (L.mem _), hz x]))

private theorem im_restrict (v : k × (Fin r → k)) :
    (L.basis v ∘ₗ N.R).range = (L.basis v).range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨_, L.retract N v x⟩

-- The linear map changing homogeneous frames.
private def transfer : (k × (Fin r → k)) →ₗ[k] k × (Fin r → k) :=
  N.coord ∘ₗ (LinearMap.llcomp k M M M).flip N.R ∘ₗ L.basis

private theorem transfer_spec (v : k × (Fin r → k)) :
    N.basis (L.transfer N v) = L.basis v ∘ₗ N.R := by
  obtain ⟨z, hz⟩ := L.rep v
  have h : Acts N.R (L.basis v ∘ₗ N.R) := by
    refine ⟨z, fun x ↦ ?_⟩
    rw [LinearMap.comp_apply, hz, L.fixed _ (N.mem _)]
  obtain ⟨u, hu⟩ := (N.onto _).mp h
  change N.basis (N.coord (L.basis v ∘ₗ N.R)) = _
  rw [←hu, N.split]

private theorem transfer_mark (v : k × (Fin r → k)) : (L.transfer N v).1 = 0 ↔ v.1 = 0 := by
  rw [← N.mark, ← L.mark, L.transfer_spec, imageField, imageField, L.im_restrict]

private theorem basis_inj : Function.Injective L.basis :=
  Function.LeftInverse.injective (show Function.LeftInverse L.coord L.basis from L.split)

private theorem transfer_id (v : k × (Fin r → k)) : L.transfer L v = v := by
  apply L.basis_inj
  rw [L.transfer_spec]
  apply LinearMap.ext; intro x
  have he := L.retract L v x
  rw [L.fixed _ (L.mem _)] at he; exact he

private theorem transfer_comp (v : k × (Fin r → k)) :
    N.transfer O (L.transfer N v) = L.transfer O v := by
  apply O.basis_inj
  rw [N.transfer_spec, L.transfer_spec, L.transfer_spec]
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, N.fixed _ (O.mem _), LinearMap.comp_apply]

-- The scalar between the two normalizations.
private def ratio (L N : SeriesFrame M H V r) := (L.transfer N (1, 0)).1

-- The marked coordinate of a normalized vector remains nonzero under a frame change.
private theorem ratio_ne : L.ratio N ≠ 0 := fun h ↦ one_ne_zero ((L.transfer_mark N _).mp h)

private theorem ratio_const (x : Fin r → k) : (L.transfer N (1, x)).1 = L.ratio N := by
  have he : ((1 : k), x) = ((1 : k), (0 : Fin r → k)) + (0, x) := by simp
  rw [he, map_add, Prod.fst_add, (L.transfer_mark N (0, x)).mpr rfl, add_zero]; rfl

-- The affine coordinate change between the two normalizations.
private def changeVec (x : Fin r → k) := (L.ratio N)⁻¹ • (L.transfer N (1, x)).2

private theorem change_spec (x : Fin r → k) :
    ((1 : k), L.changeVec N x) = (L.ratio N)⁻¹ • L.transfer N (1, x) := by
  apply Prod.ext
  · rw [Prod.smul_fst, L.ratio_const, smul_eq_mul, inv_mul_cancel₀ (L.ratio_ne N)]
  · rfl

-- Change to the same frame is the identity.
private theorem change_id (x : Fin r → k) : L.changeVec L x = x := by
  unfold changeVec ratio; rw [L.transfer_id, L.transfer_id]; simp

-- The affine change of frame obeys the cocycle identity.
private theorem change_comp (x : Fin r → k) :
    N.changeVec O (L.changeVec N x) = L.changeVec O x := by
  have hl : L.ratio N * N.ratio O = L.ratio O := by
    have he := N.ratio_const O (L.changeVec N x)
    rw [L.change_spec, map_smul, L.transfer_comp, Prod.smul_fst, L.ratio_const, smul_eq_mul] at he
    rw [←he, mul_inv_cancel_left₀ (L.ratio_ne N)]
  unfold changeVec at *
  have hc := L.change_spec N x
  unfold changeVec at hc
  rw [hc, map_smul, L.transfer_comp, Prod.smul_snd, smul_smul, ←hl, mul_inv_rev]

-- The image plane is independent of the normalization.
private theorem change_range (x : Fin r → k) :
    (N.atVec (L.changeVec N x)).range = (L.atVec x).range := by
  unfold atVec
  rw [L.change_spec, map_smul, L.transfer_spec, LinearMap.range_eq_map,
    Submodule.map_smul _ _ _ (inv_ne_zero (L.ratio_ne N)), ←LinearMap.range_eq_map, L.im_restrict]

-- A nonzero multiplier representing the normalized image, which is not contained in `H`.
private theorem image_spec (x : Fin r → k) : ¬imageField (L.atVec x) ≤ H ∧
    ∃ z : K, z ≠ 0 ∧ (z • V) = imageField (L.atVec x) := by
  have hn : ¬imageField (L.atVec x) ≤ H := fun h ↦ one_ne_zero ((L.mark _).mp h)
  obtain ⟨z, hz⟩ := L.rep (1, x)
  have he : (z • V) = imageField (L.atVec x) := by
    refine (congrArg (z • ·) L.image.symm).trans ?_
    apply le_antisymm
    · rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨v, rfl⟩, hz v⟩
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, (hz v).symm⟩
  refine ⟨hn, z, fun h ↦ hn ?_, he⟩
  rw [←he, h, zero_smul]; exact bot_le

end SeriesFrame
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Y U V : Type u} [Field k] [AddCommGroup U] [Module k U] [Module.Finite k U]
   [AddCommGroup V] [Module k V] {A : Subalgebra k (Y → k)} {n : ℕ}

-- A family of linear maps with entries regular on a larger open remains regular on a smaller
-- one.
omit [Module.Finite k U] in
private theorem Regular.mono {B : Subalgebra k (Y → k)} {f : Y → U →ₗ[k] V}
    (h : Regular A f) (hle : A ≤ B) : Regular B f := fun x l ↦ hle (h x l)

-- Inversion of a regular function nonzero on the principal open under the finite-type and
-- character hypotheses over an algebraically closed field.
private theorem fraction_inv [IsAlgClosed k] [Algebra.FiniteType k A]
    {d : A} (ha : ∀ χ : A →ₐ[k] k, χ d ≠ 0 → ∃ z, ∀ b, χ b = b.val z)
    {u : Y → k} (hu : u ∈ fraction A d) (hn : ∀ y, d.val y ≠ 0 → u y ≠ 0) :
    u⁻¹ ∈ fraction A d := by
  obtain ⟨b, hb, _, hi⟩ := subopen d hu
  exact local_fractions d ha _ fun z hz ↦ ⟨b, (hb z).mpr ⟨hz, hn z hz⟩, hi⟩

-- Local kernel coordinates with a fixed decoder for a regular family with finite-dimensional
-- source and constant nullity.
private theorem adapted_kernel {d : A} {F : Y → U →ₗ[k] V} (h : Regular (fraction A d) F)
    (hr : ∀ y, finrank k (F y).ker = n) (x : Y) (hx : d.val x ≠ 0) :
    ∃ (b : A) (G : Y → (Fin n → k) →ₗ[k] U) (π : U →ₗ[k] (Fin n → k)),
      b.val x ≠ 0 ∧ (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧ fraction A d ≤ fraction A b ∧
      Regular (fraction A b) G ∧ ∀ y, b.val y ≠ 0 → (G y).range = (F y).ker ∧
      ∀ v, π (G y v) = v := by
  obtain ⟨c, T, L, hc, hT, he⟩ := h.normalized_kernel x (fun y ↦ (hr y).trans (hr x).symm)
  obtain ⟨b, hb, hle, hi⟩ := subopen d c.property
  let e : (Fin n → k) ≃ₗ[k] (F x).ker := LinearEquiv.ofFinrankEq _ _ (by simp [hr])
  let G := fun y ↦ T y ∘ₗ e.toLinearMap
  refine ⟨b, G, e.symm.toLinearMap ∘ₗ L, (hb _).mpr ⟨hx, by rw [hc]; exact one_ne_zero⟩,
    fun y hy ↦ ((hb y).mp hy).1, hle, ?_, fun y hy ↦ ?_⟩
  · intro v l
    apply restrict_eq b _ ((fraction A b).mul_mem hi (hle (hT (e v) l)))
    intro y hy
    have hn := ((hb y).mp hy).2
    change (c.val y)⁻¹ * l (c.val y • T y (e v)) = l (T y (e v))
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ hn]
  · obtain ⟨h₁, h₂⟩ := he y ((hb y).mp hy).2
    refine ⟨?_, fun v ↦ ?_⟩
    · unfold G; rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective,
        ← LinearMap.range_eq_map, h₁]
    · exact (congrArg e.symm (LinearMap.congr_fun h₂ (e v))).trans (e.symm_apply_apply v)

-- A local section transverse to a fixed subspace under the constant-nullity and noncontainment
-- hypotheses.
private theorem transverse_section {d : A} {F : Y → U →ₗ[k] V} (h : Regular (fraction A d) F)
    (hr : ∀ y, finrank k (F y).ker = n) (x : Y) (hx : d.val x ≠ 0)
    (W : Submodule k U) (hw : ¬(F x).ker ≤ W) :
    ∃ (b : A) (z : Y → U) (l : U →ₗ[k] k), b.val x ≠ 0 ∧
      (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧ fraction A d ≤ fraction A b ∧
      (∀ L : U →ₗ[k] k, (fun y ↦ L (z y)) ∈ fraction A b) ∧ W ≤ l.ker ∧
      ∀ y, b.val y ≠ 0 → z y ∈ (F y).ker ∧ l (z y) = 1 := by
  obtain ⟨a, G, _, ha, h₀, hle, hG, hG'⟩ := adapted_kernel h hr x hx
  obtain ⟨u, hu, hu'⟩ := IsConcreteLE.not_le_iff_exists.mp hw
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_le_ker_of_notMem hu'
  obtain ⟨v, hv⟩ := (hG' x ha).1.ge hu
  obtain ⟨b, hb, hb', hi⟩ := subopen a (hG v l)
  refine ⟨b, fun y ↦ (l (G y v))⁻¹ • G y v, l, (hb x).mpr ⟨ha, by rwa [hv]⟩,
    fun y hy ↦ h₀ y ((hb y).mp hy).1, hle.trans hb', ?_, hl', fun y hy ↦ ?_⟩
  · intro L; simp only [map_smul, smul_eq_mul]; exact mul_mem hi (hb' (hG v L))
  · obtain ⟨hy', hl⟩ := (hb y).mp hy
    exact ⟨(F y).ker.smul_mem _ ((hG' y hy').1.le (LinearMap.mem_range_self _ _)),
      by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Y U V W : Type u} [Field k] [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {A : Subalgebra k (Y → k)} {r : ℕ}

-- The basis obtained from a transverse origin and a homogeneous basis.
private def adaptedBasis (z : U) (G : (Fin r → k) →ₗ[k] U) : (k × (Fin r → k)) →ₗ[k] U :=
  (LinearMap.id.smulRight z).coprod G

-- Coordinates in a basis adapted to the hyperplane cut by `l`.
private def adaptedCoord (z : U) (l : U →ₗ[k] k) (π : U →ₗ[k] (Fin r → k)) :
    U →ₗ[k] k × (Fin r → k) :=
  l.prod (π ∘ₗ (LinearMap.id - l.smulRight z))

private theorem basis_spec (z : U) (G : (Fin r → k) →ₗ[k] U) (l : U →ₗ[k] k)
    (π : U →ₗ[k] (Fin r → k)) (S H : Submodule k U) (hS : finrank k S = r + 1)
    (hz : z ∈ S) (hl : l z = 1) (hG : G.range = S ⊓ H) (hπ : ∀ v, π (G v) = v)
    (hH : H ≤ l.ker) :
    (∀ x, adaptedCoord z l π (adaptedBasis z G x) = x) ∧
      (adaptedBasis z G).range = S ∧ (∀ x, adaptedBasis z G x ∈ H ↔ x.1 = 0) := by
  have hg (x) : G x ∈ S ⊓ H := hG.le (LinearMap.mem_range_self _ _)
  have he (x : k × (Fin r → k)) : l (adaptedBasis z G x) = x.1 := by
    change l (x.1 • z + G x.2) = _
    rw [map_add, map_smul, hl, show l (G x.2) = 0 from hH (hg _).2, add_zero, smul_eq_mul, mul_one]
  have hs (x) : adaptedCoord z l π (adaptedBasis z G x) = x := by
    refine Prod.ext (he x) ?_
    change π (adaptedBasis z G x - l (adaptedBasis z G x) • z) = _
    rw [he]; change π (x.1 • z + G x.2 - x.1 • z) = x.2
    rw [add_sub_cancel_left, hπ]
  refine ⟨hs, Submodule.eq_of_le_of_finrank_le ?_ ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact S.add_mem (S.smul_mem x.1 hz) (hg x.2).1
  · have hi : Function.Injective (adaptedBasis z G) := Function.LeftInverse.injective
      (show Function.LeftInverse (adaptedCoord z l π) _ from hs)
    rw [LinearMap.finrank_range_of_inj hi, finrank_prod, finrank_self, hS]
    simp [add_comm]
  · exact fun h ↦ (he x).symm.trans (show l _ = 0 from hH h)
  · intro h; change x.1 • z + G x.2 ∈ H
    rw [h, zero_smul, zero_add]; exact (hg _).2

-- Local coordinates for two nested kernels of constant nullities `r + 1` and `r` differing by a
-- fixed image condition.
private theorem regular_adapted {d : A} {F : Y → U →ₗ[k] V} {J : Y → U →ₗ[k] W}
    (hF : Regular (fraction A d) F) (hJ : Regular (fraction A d) J)
    (H : Submodule k U) (he : ∀ y, (J y).ker = (F y).ker ⊓ H)
    (hf : ∀ y, finrank k (F y).ker = r + 1) (hj : ∀ y, finrank k (J y).ker = r)
    (x : Y) (hx : d.val x ≠ 0) :
    ∃ (b : A) (B : Y → (k × (Fin r → k)) →ₗ[k] U) (C : Y → U →ₗ[k] k × (Fin r → k)),
      b.val x ≠ 0 ∧ (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧ fraction A d ≤ fraction A b ∧
      Regular (fraction A b) B ∧ Regular (fraction A b) C ∧ ∀ y, b.val y ≠ 0 →
        (∀ v, C y (B y v) = v) ∧ (B y).range = (F y).ker ∧ (∀ v, B y v ∈ H ↔ v.1 = 0) := by
  have hn : ¬(F x).ker ≤ H := by
    intro h; have hh := hj x; rw [he, inf_eq_left.mpr h, hf] at hh; omega
  obtain ⟨a, z, l, ha, hd, h₁, hz, hl, hz'⟩ := transverse_section hF hf x hx H hn
  obtain ⟨b, G, π, hb, ha', h₂, hG, hG'⟩ := adapted_kernel (hJ.mono h₁) hj x ha
  refine ⟨b, fun y ↦ adaptedBasis (z y) (G y), fun y ↦ adaptedCoord (z y) l π, hb,
    fun y hy ↦ hd _ (ha' _ hy), h₁.trans h₂, ?_, ?_, fun y hy ↦ ?_⟩
  · intro v L
    have e : (fun y ↦ L (adaptedBasis (z y) (G y) v)) =
        v.1 • (fun y ↦ L (z y)) + (fun y ↦ L (G y v.2)) := by
      funext y; change L (v.1 • z y + G y v.2) = v.1 • L (z y) + L (G y v.2)
      rw [map_add, map_smul]
    rw [e]; exact add_mem ((fraction A b).smul_mem (h₂ (hz _)) _) (hG _ _)
  · intro v L
    let q := L ∘ₗ LinearMap.inr k k (Fin r → k) ∘ₗ π
    have e : (fun y ↦ L (adaptedCoord (z y) l π v)) =
        algebraMap k (Y → k) (L (l v, π v)) - l v • (fun y ↦ q (z y)) := by
      funext y
      have e' : adaptedCoord (z y) l π v = (l v, π v) - l v • LinearMap.inr k k _ (π (z y)) := by
        refine Prod.ext ?_ ?_
        · simp [adaptedCoord]
        · change π (v - l v • z y) = π v - l v • π (z y); rw [map_sub, map_smul]
      rw [e', map_sub, map_smul]; rfl
    rw [e]; exact sub_mem ((fraction A b).algebraMap_mem _) ((fraction A b).smul_mem (h₂ (hz q)) _)
  · have h := hz' y (ha' _ hy)
    exact basis_spec _ _ _ _ _ _ (hf y) h.1 h.2 ((hG' _ hy).1.trans (he y)) (hG' _ hy).2 hl

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
universe u
variable {k Y K : Type u} [Field k] [Field K] [Algebra k K] {M D H : Submodule k K}
    {A : Subalgebra k (Y → k)} {r : ℕ}

-- Local regularity of a field of multiplier frames.
private structure RegularFrame (A : Subalgebra k (Y → k)) {V : Y → Submodule k K}
    (L : ∀ y, SeriesFrame M H (V y) r) : Prop where
  proj : Regular A (fun y ↦ (L y).R)
  basis : Regular (U := k × (Fin r → k)) (V := M →ₗ[k] M) A (fun y ↦ (L y).basis)
  coord : Regular (U := M →ₗ[k] M) (V := k × (Fin r → k)) A (fun y ↦ (L y).coord)

private def projectionPart (hD : D ≤ M) (p : M →ₗ[k] D) : M →ₗ[k] M :=
  LinearMap.id - Submodule.inclusion hD ∘ₗ p

private theorem part_fixed (hD : D ≤ M) (p : M →ₗ[k] D) (x : M) (hx : x.val ∈ plane p) :
    projectionPart hD p x = x := by
  obtain ⟨y, hy, he⟩ := hx
  have h : p x = 0 := (show y = x from Subtype.ext he) ▸ (show p y = 0 from hy)
  simp [projectionPart, h]

private theorem part_image (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p) :
    imageField (projectionPart hD p) = plane p := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact remainder_mem hD p hp x
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, ⟨x, part_fixed hD p x ⟨x, hx, rfl⟩⟩, rfl⟩

private def mapsInto (M H : Submodule k K) : Submodule k (M →ₗ[k] M) where
  carrier := {T | ∀ x, (T x).val ∈ H}
  zero_mem' _ := zero_mem _
  add_mem' h₁ h₂ x := add_mem (h₁ x) (h₂ x)
  smul_mem' _ _ h x := H.smul_mem _ (h x)

private theorem acts_ker (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p)
    (hn : plane p ≠ ⊥) (T : M →ₗ[k] M) :
    Acts (projectionPart hD p) T ↔ T ∈ (multiplierTest p M).ker := by
  have h : (rest p).range = plane p := by
    have h' : rest p = M.subtype ∘ₗ projectionPart hD p := rfl
    rw [h', LinearMap.range_comp]; exact part_image hD p hp
  have he := is_ratio (rest p) (M.subtype ∘ₗ T) (by rwa [h])
  change _ ↔ (ratioTest (rest p) (M.subtype ∘ₗ T), M.mkQ ∘ₗ M.subtype ∘ₗ T) = (0, 0)
  rw [Prod.mk.injEq, and_iff_left (show M.mkQ ∘ₗ M.subtype ∘ₗ T = 0 from LinearMap.ext
    fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (T x).property)]
  exact he.symm

private theorem paired_ker (p : M →ₗ[k] D) :
    (multiplierTest p H).ker = (multiplierTest p M).ker ⊓ mapsInto M H := by
  ext T
  change (ratioTest (rest p) (M.subtype ∘ₗ T), H.mkQ ∘ₗ M.subtype ∘ₗ T) = (0, 0) ↔
    (ratioTest (rest p) (M.subtype ∘ₗ T), M.mkQ ∘ₗ M.subtype ∘ₗ T) = (0, 0) ∧ ∀ x, (T x).val ∈ H
  rw [Prod.mk.injEq, Prod.mk.injEq, and_iff_left (show M.mkQ ∘ₗ M.subtype ∘ₗ T = 0 from
    LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (T x).property)]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun he x ↦ (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun he x),
    fun he ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (he x)⟩

variable [Module.Finite k M]

-- Regular bases for the specified nested multiplier spaces of constant dimensions on a projection
-- chart.
private theorem chart_basis (hD : D ≤ M) (hH : H ≤ M) (p : Y → M →ₗ[k] D)
    (hs : ∀ y, SplitsOn (p y)) (hn : ∀ y, plane (p y) ≠ ⊥)
    (h₁ : ∀ y, finrank k (M / plane (p y)) = r + 1)
    (h₂ : ∀ y, finrank k (H / plane (p y)) = r)
    {d : A} (h : Regular (fraction A d) p) (x : Y) (hx : d.val x ≠ 0) :
    ∃ (b : A) (B : Y → (k × (Fin r → k)) →ₗ[k] (M →ₗ[k] M))
      (C : Y → (M →ₗ[k] M) →ₗ[k] k × (Fin r → k)),
      b.val x ≠ 0 ∧ (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧ fraction A d ≤ fraction A b ∧
      Regular (U := k × (Fin r → k)) (V := M →ₗ[k] M) (fraction A b) B ∧
      Regular (U := M →ₗ[k] M) (V := k × (Fin r → k)) (fraction A b) C ∧ ∀ y, b.val y ≠ 0 →
        (∀ v, C y (B y v) = v) ∧ (B y).range = (multiplierTest (p y) M).ker ∧
        (∀ v, B y v ∈ mapsInto M H ↔ v.1 = 0) := by
  have hm (y) : finrank k (multiplierTest (p y) M).ker = r + 1 := by
    obtain ⟨e⟩ := multiplier_kernel hD (hs y) (hn y) le_rfl
    exact e.finrank_eq.symm.trans (h₁ y)
  have hh (y) : finrank k (multiplierTest (p y) H).ker = r := by
    obtain ⟨e⟩ := multiplier_kernel hD (hs y) (hn y) hH
    exact e.finrank_eq.symm.trans (h₂ y)
  exact regular_adapted (regular_multiplier h M) (regular_multiplier h H) (mapsInto M H)
    (fun y ↦ paired_ker (p y)) hm hh x hx

-- Local multiplier frames on a regular family of split projections with nonzero planes and the two
-- prescribed multiplier dimensions.
private theorem chart_frame (hD : D ≤ M) (hH : H ≤ M) (p : Y → M →ₗ[k] D)
    (hs : ∀ y, SplitsOn (p y)) (hn : ∀ y, plane (p y) ≠ ⊥)
    (h₁ : ∀ y, finrank k (M / plane (p y)) = r + 1)
    (h₂ : ∀ y, finrank k (H / plane (p y)) = r)
    {d : A} (h : Regular (fraction A d) p) (x : Y) (hx : d.val x ≠ 0) :
    ∃ (b : A) (L : ∀ y, b.val y ≠ 0 → SeriesFrame M H (plane (p y)) r),
      b.val x ≠ 0 ∧ (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧
      ∃ (R : Y → M →ₗ[k] M) (B : Y → (k × (Fin r → k)) →ₗ[k] (M →ₗ[k] M))
        (C : Y → (M →ₗ[k] M) →ₗ[k] k × (Fin r → k)),
        Regular (fraction A b) R ∧
          Regular (U := k × (Fin r → k)) (V := M →ₗ[k] M) (fraction A b) B ∧
      Regular (U := M →ₗ[k] M) (V := k × (Fin r → k)) (fraction A b) C ∧
        ∀ y hy, (L y hy).R = R y ∧ (L y hy).basis = B y ∧ (L y hy).coord = C y := by
  obtain ⟨b, B, C, hb, hd, hle, hB, hC, he⟩ := chart_basis hD hH p hs hn h₁ h₂ h x hx
  have hR : Regular (fraction A b) (fun y ↦ projectionPart hD (p y)) := by
    apply (Regular.const _ (LinearMap.id : M →ₗ[k] M)).sub
    exact fun x l ↦ hle (h x (l ∘ₗ Submodule.inclusion hD))
  have hmark (y) (v) : imageField (B y v) ≤ H ↔ B y v ∈ mapsInto M H := by
    constructor
    · exact fun hl x ↦ hl ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro hl _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact hl x
  refine ⟨b, fun y hy ↦ ⟨_, part_image hD _ (hs y), part_fixed hD _, B y, C y, (he y hy).1,
    fun T ↦ ?_, fun v ↦ (hmark y v).trans ((he y hy).2.2 v)⟩, hb, hd, _, B, C, hR, hB, hC,
    fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  rw [(he y hy).2.1]; exact acts_ker hD _ (hs y) (hn y) T

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
universe u
variable {k Y K : Type u} [Field k] [Field K] [Algebra k K] {M D H B : Submodule k K}
    {A : Subalgebra k (Y → k)} {r e : ℕ}

-- Local frames on a principal chart, extended arbitrarily elsewhere.
private theorem local_from_projection [Module.Finite k M] (hD : D ≤ M) (hH : H ≤ M)
    (p : Y → M →ₗ[k] D) (hs : ∀ y, SplitsOn (p y)) (hn : ∀ y, plane (p y) ≠ ⊥)
    (h₁ : ∀ y, finrank k (M / plane (p y)) = r + 1)
    (h₂ : ∀ y, finrank k (H / plane (p y)) = r)
    {d : A} (h : Regular (fraction A d) p) (x : Y) (hx : d.val x ≠ 0)
    (V : Y → Submodule k K) (he : ∀ y, d.val y ≠ 0 → plane (p y) = V y)
    (defaultFrame : ∀ y, SeriesFrame M H (V y) r) :
    ∃ b : A, b.val x ≠ 0 ∧ (∀ y, b.val y ≠ 0 → d.val y ≠ 0) ∧
      ∃ L : ∀ y, SeriesFrame M H (V y) r, RegularFrame (fraction A b) L := by
  classical
  obtain ⟨b, L, hb, hd, R, G, C, hR, hG, hC, hL⟩ := chart_frame hD hH p hs hn h₁ h₂ h x hx
  have ex (y : Y) : ∃ l : SeriesFrame M H (V y) r, b.val y ≠ 0 →
      l.R = R y ∧ l.basis = G y ∧ l.coord = C y := by
    by_cases hy : b.val y = 0
    · exact ⟨defaultFrame y, fun h ↦ (h hy).elim⟩
    · rw [←he _ (hd y hy)]; exact ⟨L y hy, fun _ ↦ hL y hy⟩
  choose l hl using ex
  refine ⟨b, hb, hd, l, fun v t ↦ ?_, fun v t ↦ ?_, fun v t ↦ ?_⟩
  · exact restrict_eq b (fun y hy ↦ by dsimp only; rw [(hl y hy).1]) (hR v t)
  · exact restrict_eq b (fun y hy ↦ by dsimp only; rw [(hl y hy).2.1]) (hG v t)
  · exact restrict_eq b (fun y hy ↦ by dsimp only; rw [(hl y hy).2.2]) (hC v t)

variable [Module.Finite k M] [Module.Finite k D]

-- Pointwise frame for a surjection with nonzero plane and multiplier dimensions `r + 1` and `r`.
private theorem default_frame (hH : H ≤ M) (p : M →ₗ[k] D) (hp : Function.Surjective p)
    (hn : plane p ≠ ⊥) (h₁ : finrank k (M / plane p) = r + 1)
    (h₂ : finrank k (H / plane p) = r) : Nonempty (SeriesFrame M H (plane p) r) := by
  obtain ⟨g, hg⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hin : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse p g from fun x ↦ LinearMap.congr_fun hg x)
  obtain ⟨E, hE, L, hL⟩ := as_projection hin
  obtain ⟨hs, he⟩ := hL p hg
  let S : Subalgebra k (k → k) := ⊤
  let q := fun _ : k ↦ L.toLinearMap ∘ₗ p
  let d : S := 1
  obtain ⟨b, F, hb, _⟩ := chart_frame hE hH q (fun _ ↦ hs) (fun _ ↦ he.symm ▸ hn)
    (fun _ ↦ by unfold q; rw [he]; exact h₁) (fun _ ↦ by unfold q; rw [he]; exact h₂)
    (Regular.const (fraction S d) _) 0 one_ne_zero
  rw [←he]; exact ⟨F 0 hb⟩

-- Finite principal refinement of the given nonvanishing locus on characters under the Noetherian
-- and nonemptiness hypotheses.
private theorem finite_cover {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]
    {ι : Type} (v : ι → R) (P : R → Prop)
    (hne : ∃ b, P b) (h : ∀ φ : R →ₐ[k] k, (∃ i, φ (v i) ≠ 0) ↔ ∃ b, P b ∧ φ b ≠ 0) :
    ∃ (m : ℕ) (a : Fin (m + 1) → R), (∀ j, P (a j)) ∧
      ∀ φ : R →ₐ[k] k, (∃ j, φ (a j) ≠ 0) ↔ ∃ i, φ (v i) ≠ 0 := by
  classical
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) {b | P b}).mp
    (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨b, hb⟩ := hne
  let t := Insert.insert b s
  have : Nonempty ↥t := ⟨⟨b, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ↥t)).ne'
  let u := Fintype.equivFinOfCardEq hm
  let a := fun i ↦ (u.symm i).val
  have ha (i) : P (a i) := by
    have hi : a i ∈ t := (u.symm i).property
    rcases Finset.mem_insert.mp hi with hi|hi
    · exact hi.symm ▸ hb
    · exact hs hi
  refine ⟨m, a, ha, fun φ ↦ ?_⟩
  rw [h]
  constructor
  · exact fun ⟨i, hi⟩ ↦ ⟨_, ha i, hi⟩
  · rintro ⟨c, hc, hn⟩
    by_contra! hz
    have hl : Submodule.span R (s : Set R) ≤ RingHom.ker φ := by
      apply Submodule.span_le.mpr
      intro x hx
      let w : ↥t := ⟨x, Finset.mem_insert_of_mem hx⟩
      have h' : a (u w) = x := by simp [a, w]
      exact h' ▸ (show a (u w) ∈ RingHom.ker φ from hz _)
    rw [←he] at hl
    exact hn (hl (Submodule.subset_span hc))

-- The underlying plane of a point of the affine cone.
private def basePlane (z : SeriesBase M B D e r) := plane z.2.val

-- Equality of two nonvanishing loci tested on all characters.
private def CoversSeries {m : ℕ} (a : Fin (m + 1) → Plucker (SeriesLocus M B e r) M D) : Prop :=
  ∀ ψ : Plucker (SeriesLocus M B e r) M D →ₐ[k] k,
    (∃ j, ψ (a j) ≠ 0) ↔ ∃ i, ψ (coordinates (SeriesLocus M B e r) M D i) ≠ 0

-- A regular normalized projection on a chosen nonzero Plücker chart.
private theorem plucker_projection (i : Columns k M D) (x : SeriesBase M B D e r)
    (hx : (coordinates (SeriesLocus M B e r) M D i).val x ≠ 0) :
    ∃ (E : Submodule k K) (_ : E ≤ M) (p : SeriesBase M B D e r → M →ₗ[k] E),
      Regular (fraction _ (coordinates (SeriesLocus M B e r) M D i)) p ∧
      (∀ y, SplitsOn (p y) ∧ plane (p y) ∈ SeriesLocus M B e r) ∧
      (∀ y, (coordinates (SeriesLocus M B e r) M D i).val y ≠ 0 → plane (p y) = basePlane y) := by
  classical
  let S := SeriesLocus M B e r
  let g := columnSet k M D i
  let w := quotientFamily S M D
  let d := minor w g
  obtain ⟨q, hq, h⟩ := normalize_minor (fun y : SeriesBase M B D e r ↦ y.2.val) Prod.fst
    (minor w) (fun _ _ ↦ rfl) g
  have hin : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse (q x) g from fun v ↦ LinearMap.congr_fun (h _ hx).1 v)
  obtain ⟨E, hE, L, hL⟩ := as_projection hin
  let p := fun y ↦ L.toLinearMap ∘ₗ q y
  have hp : Regular (fraction _ d) p := fun v l ↦ hq v (l ∘ₗ L.toLinearMap)
  have he (y) (hy : d.val y ≠ 0) : SplitsOn (p y) ∧ plane (p y) = basePlane y := by
    obtain ⟨hg, hk, _⟩ := h y hy
    refine ⟨(hL _ hg).1, (hL _ hg).2.trans ?_⟩
    rw [plane, hk]; rfl
  let F := fun y ↦ if d.val y = 0 then p x else p y
  have hp' (y) (hy : d.val y ≠ 0) : F y = p y := ite_eq_right hy
  have hY (y) (hy : d.val y ≠ 0) : SplitsOn (p y) ∧ plane (p y) ∈ S :=
    ⟨(he y hy).1, by rw [(he y hy).2]; exact y.2.property.2⟩
  refine ⟨E, hE, F, fun v l ↦ restrict_eq d (fun y hy ↦ by rw [hp' _ hy]) (hp v l), ?_, ?_⟩
  · intro y
    by_cases hy : d.val y = 0
    · unfold F; rw [ite_eq_left hy]; exact hY x hx
    · rw [hp' _ hy]; exact hY y hy
  · intro y hy; rw [hp' _ hy]; exact (he y hy).2

-- A finite principal cover of the punctured cone by regular multiplier frames under the dimension
-- and constant-rank hypotheses, for `H ≤ M`.
private theorem frame_cover [Module.Finite k B]
    (he : finrank k D = e) (hm : e < finrank k M) (hH : H ≤ M)
    (h₁ : ∀ V ∈ SeriesLocus M B e r, finrank k (M / V) = r + 1)
    (h₂ : ∀ V ∈ SeriesLocus M B e r, finrank k (H / V) = r) :
    ∃ (m : ℕ) (a : Fin (m + 1) → Plucker (SeriesLocus M B e r) M D), CoversSeries a ∧
      ∀ i, ∃ L : ∀ y : SeriesBase M B D e r, SeriesFrame M H (basePlane y) r,
        RegularFrame (fraction _ (a i)) L := by
  classical
  let S := SeriesLocus M B e r
  let R := Plucker S M D
  let w := coordinates S M D
  have : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hn (V) (h : V ∈ S) : V ≠ ⊥ := by
    intro hb; have eq := h.1.2.1; rw [hb, finrank_bot] at eq; omega
  let L₀ : ∀ y : SeriesBase M B D e r, SeriesFrame M H (basePlane y) r := fun y ↦
    (default_frame hH _ y.2.property.1 (hn _ y.2.property.2) (h₁ _ y.2.property.2)
      (h₂ _ y.2.property.2)).some
  let F := fun b : R ↦ ∃ L : ∀ y : SeriesBase M B D e r, SeriesFrame M H (basePlane y) r,
    RegularFrame (fraction R b) L
  let P := fun b : R ↦ F b ∧ (∀ ψ : R →ₐ[k] k, ψ b ≠ 0 → ∃ i, ψ (w i) ≠ 0)
  have hz : P 0 := by
    have hzero (v : SeriesBase M B D e r → k) : v ∈ fraction R 0 :=
      ⟨0, 0, zero_mem _, fun _ h ↦ (h rfl).elim⟩
    exact ⟨⟨L₀, fun _ _ ↦ hzero _, fun _ _ ↦ hzero _, fun _ _ ↦ hzero _⟩,
      fun ψ h ↦ (h (map_zero ψ)).elim⟩
  have hex (ψ : R →ₐ[k] k) : (∃ i, ψ (w i) ≠ 0) ↔ ∃ b, P b ∧ ψ b ≠ 0 := by
    refine ⟨fun hv ↦ ?_, fun ⟨b, hb, h⟩ ↦ hb.2 ψ h⟩
    obtain ⟨x, hx⟩ := plucker_character he hm ψ hv
    obtain ⟨i, hi⟩ := hv
    rw [hx] at hi
    obtain ⟨E, hE, p, hp, hs, hv⟩ := plucker_projection i x hi
    obtain ⟨b, hb, hd, hL⟩ := local_from_projection hE hH p (fun y ↦ (hs y).1)
      (fun y ↦ hn _ (hs y).2) (fun y ↦ h₁ _ (hs y).2) (fun y ↦ h₂ _ (hs y).2)
      hp x hi basePlane hv L₀
    have hle : fraction R b ≤ fraction R (b * w i) := refine_fraction _ _
    obtain ⟨L, hL⟩ := hL
    refine ⟨b * w i, ⟨⟨L, hL.proj.mono hle, hL.basis.mono hle, hL.coord.mono hle⟩,
      fun χ h ↦ ⟨i, right_ne_zero_of_mul (by rwa [map_mul] at h)⟩⟩, ?_⟩
    rw [hx]; exact mul_ne_zero hb hi
  obtain ⟨m, a, ha, hc⟩ := finite_cover w P ⟨0, hz⟩ hex
  exact ⟨m, a, hc, fun i ↦ (ha i).1⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
universe u
variable {k K Y : Type u} [Field k] [Field K] [Algebra k K] {M H : Submodule k K}
    {A : Subalgebra k (Y → k)} {r : ℕ} {V : Y → Submodule k K}

-- The linear part of composition on a finite-dimensional space depends regularly on its right
-- factor.
private theorem reg_precomp {U : Type u} [AddCommGroup U] [Module k U] [Module.Finite k U]
    (R : Y → U →ₗ[k] U) (hR : Regular A R) :
    Regular (U := U →ₗ[k] U) (V := U →ₗ[k] U) A
      (fun y ↦ (LinearMap.llcomp k U U U).flip (R y)) := by
  apply regular_curry (U := U) (V := U)
  intro T x l
  exact hR x (l ∘ₗ T)

namespace SeriesFrame

variable (L N O : ∀ y, SeriesFrame M H (V y) r)

-- The affine coordinates on the fibres induced by a change of multiplier frames.
private def axes : Axes k Y r where
  b j y := ((L y).ratio (N y))⁻¹ * ((L y).transfer (N y) (1, 0)).2 j
  J i j y := ((L y).ratio (N y))⁻¹ * ((L y).transfer (N y) (0, Pi.basisFun k (Fin r) i)).2 j

-- The coordinate formula agrees with the normalized change of multiplier frames.
private theorem axes_at (y : Y) (x : Fin r → k) :
    (axes L N).atPoint y x = (L y).changeVec (N y) x := by
  let b := Pi.basisFun k (Fin r)
  let u := (L y).transfer (N y)
  let t := ((L y).ratio (N y))⁻¹
  have he : ((1 : k), x) = ((1 : k), (0 : Fin r → k)) + ∑ i, x i • ((0 : k), b i) := by
    have hh := congrArg (LinearMap.inr k k (Fin r → k)) (b.sum_repr x)
    rw [map_sum] at hh
    simp only [map_smul, b, Pi.basisFun_repr] at hh
    change _ = ((1 : k), (0 : Fin r → k)) + ∑ i, x i • LinearMap.inr k k _ (b i)
    rw [hh]; simp
  funext j
  let l : (k × (Fin r → k)) →ₗ[k] k := LinearMap.proj j ∘ₗ LinearMap.snd k k _ ∘ₗ u
  change t * l (1, 0) + ∑ i, t * l (0, b i) * x i = t * l (1, x)
  conv_rhs => rw [he, map_add, map_sum, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; ring

-- The pointwise affine coordinate transformations have an inverse.
private theorem axes_inverse (y : Y) (x : Fin r → k) :
    (axes N L).atPoint y ((axes L N).atPoint y x) = x := by
  rw [axes_at, axes_at, change_comp, change_id]

variable [Module.Finite k M]

private theorem regular_transfer (hl : RegularFrame A L) (hn : RegularFrame A N) :
    Regular (U := k × (Fin r → k)) (V := k × (Fin r → k)) A
      (fun y ↦ (L y).transfer (N y)) :=
  hn.coord.comp ((reg_precomp _ hn.proj).comp hl.basis)

-- Regular affine transitions on an overlap satisfying the stated character hypothesis, over an
-- algebraically closed field.
private theorem axes_over [IsAlgClosed k] [Algebra.FiniteType k A] (d : A)
    (ha : ∀ χ : A →ₐ[k] k, χ d ≠ 0 → ∃ y, ∀ b, χ b = b.val y)
    (hn : RegularFrame (fraction A d) N) (ho : RegularFrame (fraction A d) O) :
    Axes.Over (fraction A d) (axes L O) (axes L N) := by
  have h := regular_transfer N O hn ho
  have hc : (fun y ↦ (N y).ratio (O y)) ∈ fraction A d := h (1, 0) (LinearMap.fst _ _ _)
  have hi := fraction_inv ha hc (fun y _ ↦ (N y).ratio_ne (O y))
  have hm (v : k × (Fin r → k)) (j : Fin r) :
      (fun y ↦ ((N y).ratio (O y))⁻¹ * ((N y).transfer (O y) v).2 j) ∈ fraction A d :=
    mul_mem hi (h v (LinearMap.proj j ∘ₗ LinearMap.snd k k _))
  refine ⟨axes N O, fun j ↦ hm _ j, fun i j ↦ hm _ j, fun y v ↦ ?_⟩
  rw [axes_at, axes_at, axes_at, change_comp]

end SeriesFrame

-- Regularity of the multiplier frame persists on smaller principal opens.
private theorem RegularFrame.mono {L : ∀ y, SeriesFrame M H (V y) r} {B : Subalgebra k (Y → k)}
    (h : RegularFrame A L) (hAB : A ≤ B) : RegularFrame B L := by
  exact ⟨fun x l ↦ hAB (h.proj x l), fun x l ↦ hAB (h.basis x l), fun x l ↦ hAB (h.coord x l)⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover Cover.Trivializations
universe u
variable {k K Y : Type u} [Field k] [Field K] [Algebra k K] {M D H B : Submodule k K}
    {A : Subalgebra k (Y → k)} {r e : ℕ} {V : Y → Submodule k K}

private theorem product_pull (r : ℕ) (d : A) (u : Y → k) (hu : u ∈ fraction A d) :
    (fun z : Total k Y r ↦ u z.1) ∈ fraction (productRing A r) (fromBase r d) := by
  obtain ⟨n, t, ht, he⟩ := hu
  exact ⟨n, _, (fromBase r (⟨t, ht⟩ : A)).property, fun z hz ↦ he z.1 hz⟩

-- In regular affine coordinates the matrices spanning the partner planes are regular.
private theorem generators_regular (L : ∀ y, SeriesFrame M H (V y) r) (d : A)
    (h : RegularFrame (fraction A d) L) :
    Regular (fraction (productRing A r) (fromBase r d))
      (fun z : Total k Y r ↦ (L z.1).atVec z.2) := by
  let R := fraction (productRing A r) (fromBase r d)
  let u := Pi.basisFun k (Fin r)
  intro x l
  let t : (M →ₗ[k] M) →ₗ[k] k :=
    { toFun := fun f ↦ l (f x)
      map_add' := fun f g ↦ map_add l _ _
      map_smul' := fun c f ↦ map_smul l _ _ }
  let a (v : k × (Fin r → k)) (z : Total k Y r) := t ((L z.1).basis v)
  have ha (v) : a v ∈ R := product_pull r d _ (h.basis v t)
  have he : (fun z : Total k Y r ↦ l ((L z.1).atVec z.2 x)) = a (1, 0) +
      ∑ i, (fromFibre A i).val * a (0, u i) := by
    funext z
    let f := t ∘ₗ (L z.1).basis
    have heq : ((1 : k), z.2) = ((1 : k), (0 : Fin r → k)) + ∑ i, z.2 i • ((0 : k), u i) := by
      have hh := congrArg (LinearMap.inr k k (Fin r → k)) (u.sum_repr z.2)
      rw [map_sum] at hh
      simp only [map_smul, u, Pi.basisFun_repr] at hh
      change _ = ((1 : k), (0 : Fin r → k)) + ∑ i, z.2 i • LinearMap.inr k k _ (u i)
      rw [hh]; simp
    change f (1, z.2) = _
    rw [heq, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    simp only [map_smul]; rfl
  rw [he]
  exact R.add_mem (ha _) (R.sum_mem fun i _ ↦ R.mul_mem
    (show (fromFibre A i).val ∈ R from ⟨0, _, (fromFibre A i).property, fun _ _ ↦ by simp⟩) (ha _))

variable [Module.Finite k M] [Module.Finite k D]

-- A quotient onto a finite-dimensional `D` for the image of the specified codimension in
-- finite-dimensional `M`.
private theorem quotient_for_image (G : M →ₗ[k] M) (h : finrank k (imageField G) + finrank k D =
    finrank k M) : ∃ q : M →ₗ[k] D, Function.Surjective q ∧ q.ker = G.range := by
  have hh : finrank k G.range = finrank k (imageField G) :=
    (Submodule.equivMapOfInjective M.subtype M.subtype_injective G.range).finrank_eq
  have he := Submodule.finrank_quotient_add_finrank G.range
  let e : (M ⧸ G.range) ≃ₗ[k] D := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨e.toLinearMap ∘ₗ G.range.mkQ, e.surjective.comp (Submodule.mkQ_surjective _), ?_⟩
  ext x
  change e (G.range.mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective]; exact Submodule.Quotient.mk_eq_zero _

private theorem quotient_for_partner (hd : finrank k D = e) (V : Submodule k K)
    (hV : V ∈ SeriesLocus M B e r) (L : SeriesFrame M H V r) (v : Fin r → k) :
    ∃ q : M →ₗ[k] D, Function.Surjective q ∧ q.ker = (L.atVec v).range ∧
      plane q ∈ SeriesLocus M B e r ∧ ¬plane q ≤ H ∧ ∃ w : K, w ≠ 0 ∧ (w • (plane q)) = V := by
  obtain ⟨hn, z, hz, he⟩ := L.image_spec v
  have hm : z ∈ (M / V) := by
    apply Submodule.mem_div_iff_smul_subset.mpr
    change z • V ≤ M
    rw [he]; rintro _ ⟨x, _, rfl⟩; exact x.property
  have hw := shift_mem hV hz hm
  rw [he] at hw
  obtain ⟨q, hq, hq'⟩ := quotient_for_image (D := D) (L.atVec v) (by rw [hd]; exact hw.1.2.1)
  refine ⟨q, hq, hq', ?_⟩
  have hplane : plane q = imageField (L.atVec v) := by rw [plane, hq']; rfl
  rw [hplane]
  refine ⟨hw, hn, z⁻¹, inv_ne_zero hz, ?_⟩
  rw [← he, ← mul_smul, inv_mul_cancel₀ hz, one_smul]

variable {ι : Type} [Fintype ι] {a : ι → A}

omit [Module.Finite k M] in
private theorem frames_on_tuples [Nonempty ι]
    (L : ι → ∀ y, SeriesFrame M H (V y) r) (hL : ∀ i, RegularFrame (fraction A (a i)) (L i)) :
    ∃ N : Set ι → ∀ y, SeriesFrame M H (V y) r, ∀ s : Set ι, s.Nonempty →
      RegularFrame (fraction A (denominator a s)) (N s) := by
  classical
  let i := fun s : Set ι ↦ if hs : s.Nonempty then hs.choose else Classical.arbitrary ι
  refine ⟨fun s ↦ L (i s), fun s hs ↦ (hL _).mono ?_⟩
  have hm : i s ∈ s := by unfold i; rw [dite_eq_left hs]; exact hs.choose_spec
  have hd : a (i s) ∣ denominator a s := by
    unfold denominator; exact Finset.dvd_prod_of_mem a (Set.mem_toFinset.mpr hm)
  obtain ⟨w, hw⟩ := hd
  rw [hw]; exact refine_fraction _ _

private theorem make_axes [IsAlgClosed k] [Algebra.FiniteType k A]
    (ha : ∀ φ : A →ₐ[k] k, (∃ i, φ (a i) ≠ 0) → ∃ y, ∀ b, φ b = b.val y)
    (N : Set ι → ∀ y, SeriesFrame M H (V y) r)
    (hN : ∀ s : Set ι, s.Nonempty → RegularFrame (fraction A (denominator a s)) (N s)) :
    ∃ P : Trivializations a r, ∀ s, P.F s = SeriesFrame.axes (N ∅) (N s) := by
  classical
  let F := fun s ↦ SeriesFrame.axes (N ∅) (N s)
  refine ⟨⟨F, fun s _ ↦ ⟨SeriesFrame.axes (N s) (N ∅), SeriesFrame.axes_inverse _ _⟩,
    fun s _ ↦ ⟨SeriesFrame.axes (N s) (N ∅), SeriesFrame.axes_inverse _ _⟩, ?_⟩, fun s ↦ rfl⟩
  intro s t hs ht
  apply SeriesFrame.axes_over (N ∅) (N t) (N s)
  · intro χ hχ
    rw [map_mul] at hχ
    have hn := right_ne_zero_of_mul hχ
    obtain ⟨j, hj⟩ := hs
    unfold denominator at hn; rw [map_prod] at hn
    exact ha χ ⟨j, Finset.prod_ne_zero_iff.mp hn _ (Set.mem_toFinset.mpr hj)⟩
  · exact (hN _ ht).mono (refine_fraction _ _)
  · rw [mul_comm]; exact (hN _ hs).mono (refine_fraction _ _)

-- Equivalent moving quotients avoiding `H ≤ M` when the two multiplier dimensions are `r + 1` and
-- `r` and `e = dim D < dim M`, for finite-dimensional `M` and `B` over an algebraically closed
-- field.
public theorem has_family [IsAlgClosed k] [Module.Finite k B] (hd : finrank k D = e)
    (hm : e < finrank k M) (hH : H ≤ M)
    (h₁ : ∀ V ∈ SeriesLocus M B e r, finrank k (M / V) = r + 1)
    (h₂ : ∀ V ∈ SeriesLocus M B e r, finrank k (H / V) = r) : HasFamily M B H D e r := by
  classical
  obtain ⟨m, a, ha, hf⟩ := frame_cover hd hm hH h₁ h₂
  choose L hL using hf
  obtain ⟨N, hN⟩ := frames_on_tuples L hL
  let Y := SeriesBase M B D e r
  have : Algebra.FiniteType k (Plucker (SeriesLocus M B e r) M D) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨P, hP⟩ := make_axes (a := a) (fun φ hφ ↦ plucker_character hd hm φ ((ha φ).mp hφ)) N hN
  choose q hq hk hw using fun z : Total k Y r ↦
    quotient_for_partner hd (basePlane z.1) z.1.2.property.2 (N ∅ z.1) z.2
  refine ⟨m, a, ha, P, ⟨q, hq, ?_⟩, hw⟩
  intro s hs
  refine ⟨_, generators_regular (N s) _ (hN _ hs), fun z _ ↦ ?_⟩
  rw [hP, SeriesFrame.axes_at, SeriesFrame.change_range]
  exact (hk z).symm

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
