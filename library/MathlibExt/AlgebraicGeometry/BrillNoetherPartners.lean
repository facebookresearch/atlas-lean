/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrillNoetherTotal
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic
import MathlibExt.LinearAlgebra.FiniteRangeTrace

@[expose] public noncomputable section

/-!
# Equivalent subspaces and their specialization

Multiplier equations and normalized quotient maps on the charts of maximal minors. For
finite-dimensional `M`, `B` and `D` with `dim D = e < dim M`, `plucker_character` realizes each
character of the series cone nonzero on a coordinate by a scaled quotient frame. The
specialization result `specialize_partner` treats equivalent nonzero kernel planes of equal
dimension in regular families with the stated splitting and dimension conditions.
-/

open scoped Pointwise

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem shift_rank {z : K} (hz : z ≠ 0) (V : Submodule k K) :
    finrank k ↥(z • V : Submodule k K) = finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k z)
    (fun _ _ e ↦ mul_left_cancel₀ hz e) V).finrank_eq.symm

private theorem mult_shift (V M : Submodule k K) {z : K} (hz : z ≠ 0) :
    (M / (z • V)) = (z⁻¹ • (M / V)) := by
  ext t
  constructor
  · intro ht
    refine ⟨z * t, ?_, inv_mul_cancel_left₀ hz t⟩
    intro x hx
    rw [mul_comm z t, mul_assoc]
    exact ht _ ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    change (z⁻¹ * y) * (z * x) ∈ M
    rw [mul_mul_mul_comm,
      inv_mul_cancel₀ hz, one_mul]
    exact hy x hx

-- Stability of the series locus under a nonzero multiplier into `M`.
theorem shift_mem {M B V : Submodule k K} {e r : ℕ} (hV : V ∈ SeriesLocus M B e r)
    {z : K} (hz : z ≠ 0) (h : z ∈ (M / V)) : (z • V) ∈ SeriesLocus M B e r := by
  refine ⟨⟨Submodule.mem_div_iff_smul_subset.mp h, ?_, ?_⟩, ?_⟩
  · rw [shift_rank hz]; exact hV.1.2.1
  · rw [smul_mul_assoc, shift_rank hz]; exact hV.1.2.2
  · rw [mult_shift _ _ hz, shift_rank (inv_ne_zero hz)]; exact hV.2

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module

universe u
variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [AddCommGroup E] [Module k E]

-- Cross-product equations relative to a system of generators.
def ratioTest (s : E →ₗ[k] K) : (E →ₗ[k] K) →ₗ[k] E →ₗ[k] E →ₗ[k] K where
  toFun T :=
    { toFun := fun x ↦ LinearMap.mulLeft k (T x) ∘ₗ s - LinearMap.mulLeft k (s x) ∘ₗ T
      map_add' := by intro x y; ext v; simp [add_mul]; ring
      map_smul' := by intro c x; ext v; simp [smul_sub] }
  map_add' := by intro T U; ext x y; simp [add_mul, mul_add]; ring
  map_smul' := by intro c T; ext x y; simp [smul_sub]

private theorem ratio_apply (s T : E →ₗ[k] K) (x y : E) :
    ratioTest s T x y = T x * s y - s x * T y := rfl

-- Characterization of multiplication by the ratio equations for a nonzero input map.
theorem is_ratio (s T : E →ₗ[k] K) (hs : s.range ≠ ⊥) :
    ratioTest s T = 0 ↔ ∃ z : K, ∀ x, T x = z * s x := by
  constructor
  · intro h
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    refine ⟨T x / s x, fun y ↦ ?_⟩
    have he := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    rw [ratio_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero] at he
    rw [div_mul_eq_mul_div, he, mul_div_cancel_left₀ _ hx]
  · rintro ⟨z, hz⟩
    ext x y
    rw [ratio_apply, hz, hz, LinearMap.zero_apply, LinearMap.zero_apply]; ring

-- The solution space of the ratio equations with values in `W`.
private def ratioKernel (s : E →ₗ[k] K) (W : Submodule k K) : Submodule k (E →ₗ[k] K) :=
  (ratioTest s).ker ⊓ (LinearMap.llcomp k E K (K ⧸ W) W.mkQ).ker

-- Identification of ratio solutions with multipliers for a nonzero generator map.
private def ratioEquiv (s : E →ₗ[k] K) (hs : s.range ≠ ⊥) (W : Submodule k K) :
    (W / s.range) ≃ₗ[k] ratioKernel s W := by
  let u : K →ₗ[k] E →ₗ[k] K :=
    { toFun z := LinearMap.mulLeft k z ∘ₗ s
      map_add' := by intro a b; ext; simp [add_mul]
      map_smul' := by intro c a; ext; simp }
  have hu (z : K) : u z ∈ ratioKernel s W ↔ z ∈ (W / s.range) := by
    constructor
    · rintro ⟨_, h⟩ _ ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun (LinearMap.mem_ker.mp h) x)
    · intro h
      refine ⟨(is_ratio s _ hs).mpr ⟨z, fun _ ↦ rfl⟩, LinearMap.mem_ker.mpr ?_⟩
      exact LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h _ ⟨x, rfl⟩)
  let v := (u ∘ₗ (W / s.range).subtype).codRestrict (ratioKernel s W)
    (fun z ↦ (hu z.val).mpr z.property)
  apply LinearEquiv.ofBijective v
  constructor
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    intro a b e
    exact Subtype.ext (mul_right_cancel₀ hx (LinearMap.congr_fun (congrArg Subtype.val e) x))
  · rintro ⟨T, hT⟩
    obtain ⟨z, hz⟩ := (is_ratio s T hs).mp hT.1
    have h : T = u z := LinearMap.ext hz
    exact ⟨⟨z, (hu z).mp (h ▸ hT)⟩, Subtype.ext h.symm⟩

-- Surjectivity of a nonzero multiplier between subspaces of equal finite dimension.
private theorem shift_eq {V W : Submodule k K} [Module.Finite k W]
    (he : finrank k V = finrank k W) {z : K} (hz : z ≠ 0) (h : z ∈ (W / V)) : (z • V) = W := by
  apply Submodule.eq_of_le_of_finrank_le (Submodule.mem_div_iff_smul_subset.mp h)
  have e := (Submodule.equivMapOfInjective (LinearMap.mulLeft k z)
    (fun _ _ eq ↦ mul_left_cancel₀ hz eq) V).finrank_eq
  exact (he.symm.trans e).le

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Regular

open Module

universe u
variable {k Y U V : Type u} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] {R : Subalgebra k (Y → k)}

-- Local kernel frames for a constant-nullity regular family with finite-dimensional source, with
-- coordinate recovery up to a scalar.
private theorem kernel_frames [Module.Finite k U] {F : Y → U →ₗ[k] V}
    (h : Regular R F) (p : Y) (hr : ∀ q, finrank k (F q).ker = finrank k (F p).ker) :
    ∃ (d : R) (G : Y → (F p).ker →ₗ[k] U) (π : U →ₗ[k] (F p).ker), d.val p = 1 ∧
      Regular R G ∧ ∀ q, d.val q ≠ 0 → (G q).range = (F q).ker ∧
        π ∘ₗ G q = d.val q • LinearMap.id := by
  obtain ⟨S, hS⟩ := LinearMap.Internal.exists_comp_comp_eq (F p)
  let A := (F p).ker
  let π : U →ₗ[k] A := (LinearMap.id - S ∘ₗ F p).codRestrict A (by
    intro x
    change F p (x - S (F p x)) = 0
    rw [map_sub, hS, sub_self])
  let T (q : Y) := LinearMap.id + S ∘ₗ (F q - F p)
  have ht : Regular R T := (const R _).add
    (show Regular R (fun q ↦ S ∘ₗ (F q - F p)) from
      fun x l ↦ (h.sub (const R (F p))) x (l ∘ₗ S))
  have hp : T p = LinearMap.id := by simp [T]
  obtain ⟨d, G, hd, hG, hG'⟩ := ht.clear hp
  refine ⟨d, fun q ↦ G q ∘ₗ A.subtype, π, hd, hG.comp (const R A.subtype), fun q hq ↦ ?_⟩
  have hsur : Function.Surjective (T q) := fun x ↦
    ⟨G q ((d.val q)⁻¹ • x), (LinearMap.congr_fun (hG' q) _).trans (smul_inv_smul₀ hq x)⟩
  have hin := LinearMap.injective_iff_surjective.mpr hsur
  have hT (x : U) : F q x = 0 → T q x = (π x).val := by
    intro hx
    change x + S (F q x - F p x) = x - S (F p x)
    rw [hx, zero_sub, map_neg, sub_eq_add_neg]
  have he (x : U) (hx : F q x = 0) : G q (π x) = d.val q • x := by
    apply hin
    rw [map_smul, hT x hx, ← LinearMap.comp_apply, hG']
    rfl
  have hs : (F q).ker ≤ (G q ∘ₗ A.subtype).range := by
    intro x hx
    refine ⟨(d.val q)⁻¹ • π x, ?_⟩
    rw [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, he _ hx, inv_smul_smul₀ hq]
  have hdim : finrank k (G q ∘ₗ A.subtype).range ≤ finrank k (F q).ker := by
    rw [hr q]; exact LinearMap.finrank_range_le _
  have heq := (Submodule.eq_of_le_of_finrank_le hs hdim).symm
  refine ⟨heq, ?_⟩
  apply LinearMap.ext
  intro z
  have hz : G q z.val ∈ (F q).ker := heq.le (LinearMap.mem_range_self _ z)
  apply Subtype.ext
  change (π (G q z.val)).val = d.val q • z.val
  rw [← hT _ hz, ← LinearMap.comp_apply, hG']
  rfl

-- Normalized local kernel frames for constant nullity and finite-dimensional source.
theorem normalized_kernel [Module.Finite k U] {F : Y → U →ₗ[k] V}
    (h : Regular R F) (p : Y) (hr : ∀ q, finrank k (F q).ker = finrank k (F p).ker) :
    ∃ (d : R) (G : Y → (F p).ker →ₗ[k] U) (π : U →ₗ[k] (F p).ker), d.val p = 1 ∧
      Regular R (fun q ↦ d.val q • G q) ∧ ∀ q, d.val q ≠ 0 →
        (G q).range = (F q).ker ∧ π ∘ₗ G q = LinearMap.id := by
  obtain ⟨d, G, π, hd, hG, hq⟩ := h.kernel_frames p hr
  let H (q : Y) := (d.val q)⁻¹ • G q
  refine ⟨d * d, H, π, by change d.val p * d.val p = 1; rw [hd, one_mul], ?_, ?_⟩
  · intro x l
    have eq : (fun q ↦ l (((d * d : R).val q • H q) x)) = d.val * (fun q ↦ l (G q x)) := by
      funext q
      change l ((d.val q * d.val q) • ((d.val q)⁻¹ • G q x)) = d.val q * l (G q x)
      by_cases hdq : d.val q = 0
      · simp [hdq]
      · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hdq, mul_one, map_smul, smul_eq_mul]
    rw [eq]
    exact mul_mem d.property (hG x l)
  · intro q hn
    have hne : d.val q ≠ 0 := left_ne_zero_of_mul (show d.val q * d.val q ≠ 0 from hn)
    obtain ⟨he, hπ⟩ := hq q hne
    dsimp only [H]
    refine ⟨le_antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact (F q).ker.smul_mem _ (he.le (LinearMap.mem_range_self _ _))
    · intro x hx
      obtain ⟨y, rfl⟩ := he.ge hx
      exact ⟨d.val q • y, by rw [LinearMap.smul_apply, map_smul, inv_smul_smul₀ hne]⟩
    · ext x
      have he' := LinearMap.congr_fun hπ x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at he'
      simp [he', inv_smul_smul₀ hne]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Regular

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module

universe u
variable {k Y E U V W : Type u} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {R : Subalgebra k (Y → k)}

private theorem reg_function [Module.Finite k U] {g : Y → U →ₗ[k] V}
    (h : Regular R g) (l : (U →ₗ[k] V) →ₗ[k] k) : (fun y ↦ l (g y)) ∈ R := by
  let b := Module.finBasis k U
  let C (i : Fin (finrank k U)) : V →ₗ[k] U →ₗ[k] V :=
    { toFun v := (b.coord i).smulRight v
      map_add' := by intro v w; ext; simp [smul_add]
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro x
        exact smul_comm _ c v }
  have he (y : Y) : ∑ i, C i (g y (b i)) = g y := by
    apply LinearMap.ext; intro x
    rw [LinearMap.sum_apply]
    exact (show ∑ i, b.repr x i • g y (b i) = g y x by
      rw [← show g y (∑ i, b.repr x i • b i) = ∑ i, b.repr x i • g y (b i) by
        simp only [map_sum, map_smul], b.sum_repr])
  have eq : (fun y ↦ l (g y)) = ∑ i, (fun y ↦ l (C i (g y (b i)))) := by
    funext y
    rw [Finset.sum_apply, ← map_sum, he]
  rw [eq]; exact R.sum_mem fun i _ ↦ h (b i) (l ∘ₗ C i)

-- Regularity of a map-valued family by evaluation on the finite-dimensional argument space.
theorem regular_curry [Module.Finite k U] {g : Y → E →ₗ[k] U →ₗ[k] V}
    (h : ∀ x, Regular R (fun y ↦ g y x)) : Regular R g :=
  fun x l ↦ reg_function (h x) l

-- The pairing of two regular families.
private theorem Regular.pair {f : Y → E →ₗ[k] V} {g : Y → E →ₗ[k] W}
    (hf : Regular R f) (hg : Regular R g) :
    Regular (V := V × W) R (fun p ↦ (f p).prod (g p)) := by
  intro x l
  have he : (fun p ↦ l (((f p).prod (g p)) x)) =
      (fun p ↦ (l ∘ₗ LinearMap.inl k V W) (f p x)) +
      (fun p ↦ (l ∘ₗ LinearMap.inr k V W) (g p x)) := by
    ext p
    rw [Pi.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    simp
  rw [he]; exact add_mem (hf _ _) (hg _ _)

variable {K : Type u} [Field K] [Algebra k K] {M B D : Submodule k K}

-- Linear equations for maps `T : M → M` which are multiplication on the components in the kernel
-- of a projection `p`, with output in a fixed space `W`.
def multiplierTest (p : M →ₗ[k] D) (W : Submodule k K) :
    (M →ₗ[k] M) →ₗ[k] (M →ₗ[k] M →ₗ[k] K) × (M →ₗ[k] K ⧸ W) :=
  let s := M.subtype - D.subtype ∘ₗ p
  let i : (M →ₗ[k] M) →ₗ[k] M →ₗ[k] K := LinearMap.llcomp k M M K M.subtype
  ((ratioTest s) ∘ₗ i).prod (LinearMap.llcomp k M K (K ⧸ W) W.mkQ ∘ₗ i)

private theorem ratio_reg [Module.Finite k E] (S : Y → E →ₗ[k] K)
    (hS : Regular R S) (i : U →ₗ[k] (E →ₗ[k] K)) :
    Regular (U := U) (V := E →ₗ[k] E →ₗ[k] K) R (fun y ↦ ratioTest (S y) ∘ₗ i) := by
  apply regular_curry (U := E) (V := E →ₗ[k] K)
  intro T
  apply regular_curry (U := E) (V := K)
  intro x y l
  let L := l ∘ₗ LinearMap.mulLeft k (i T x)
  let L' := l ∘ₗ LinearMap.mulRight k (i T y)
  have h1 := R.sub_mem (hS y L) (hS x L')
  have he : (fun q ↦ l (i T x * S q y - S q x * i T y)) =
      (fun q ↦ L (S q y)) - (fun q ↦ L' (S q x)) := by
    funext q; rw [map_sub]; rfl
  change (fun q ↦ l (i T x * S q y - S q x * i T y)) ∈ R
  rw [he]; exact h1

private theorem remainder_regular {f : Y → M →ₗ[k] D} (h : Regular R f) :
    Regular (U := M) (V := K) R (fun q ↦ M.subtype - D.subtype ∘ₗ f q) := by
  intro x l
  have hx := R.sub_mem (R.algebraMap_mem (l x.val)) (h x (l ∘ₗ D.subtype))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact hx

private theorem ratio_point [Module.Finite k E] (S : Y → E →ₗ[k] K) (hS : Regular R S)
    (T : E →ₗ[k] K) (l : (E →ₗ[k] E →ₗ[k] K) →ₗ[k] k) :
    (fun y ↦ l (ratioTest (S y) T)) ∈ R := by
  let a : k →ₗ[k] (E →ₗ[k] K) := (LinearMap.id : k →ₗ[k] k).smulRight T
  have h := ratio_reg (U := k) (R := R) S hS a 1 l
  simpa only [LinearMap.comp_apply, a, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    using h

-- The equations defining the multiplier kernel vary regularly in projection coordinates, for
-- finite-dimensional `M`.
theorem regular_multiplier [Module.Finite k M] {f : Y → M →ₗ[k] D} (h : Regular R f)
    (W : Submodule k K) : Regular (U := M →ₗ[k] M) (V := (M →ₗ[k] M →ₗ[k] K) × (M →ₗ[k] K ⧸ W))
      R (fun y ↦ multiplierTest (f y) W) := by
  intro T l
  let S := fun q ↦ M.subtype - D.subtype ∘ₗ f q
  let t : M →ₗ[k] K := M.subtype ∘ₗ T
  let A := M →ₗ[k] M →ₗ[k] K
  let B := M →ₗ[k] K ⧸ W
  let g := l ∘ₗ LinearMap.inl k A B
  let z := l (0, W.mkQ ∘ₗ t)
  have he : (fun y ↦ l (multiplierTest (f y) W T)) =
      (fun y ↦ g (ratioTest (S y) t)) + algebraMap k (Y → k) z := by
    funext y
    change l (ratioTest (S y) t, W.mkQ ∘ₗ t) = l (ratioTest (S y) t, 0) + l (0, W.mkQ ∘ₗ t)
    rw [← map_add]; simp
  rw [he]
  exact R.add_mem (ratio_point (k := k) (E := M) S (remainder_regular h) t g) (R.algebraMap_mem z)

-- Identification of the kernel of the multiplier equations on a split projection with nonzero
-- plane.
theorem multiplier_kernel {p : M →ₗ[k] D} (hD : D ≤ M) (hp : SplitsOn p)
    (hne : plane p ≠ ⊥) {W : Submodule k K} (hw : W ≤ M) :
    Nonempty ((W / plane p) ≃ₗ[k] (multiplierTest p W).ker) := by
  let s := M.subtype - D.subtype ∘ₗ p
  have he : s.range = plane p := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩; exact remainder_mem hD p hp v
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, ?_⟩
      change v.val - (p v).val = v.val
      rw [show p v = 0 from hv, Submodule.coe_zero, sub_zero]
  let i : (M →ₗ[k] M) →ₗ[k] M →ₗ[k] K := LinearMap.llcomp k M M K M.subtype
  have hker (T : M →ₗ[k] M) : T ∈ (multiplierTest p W).ker ↔ i T ∈ ratioKernel s W := by
    change (ratioTest s (i T), W.mkQ ∘ₗ i T) = (0, 0) ↔ _
    exact ⟨fun e ↦ ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩,
      fun h ↦ Prod.ext h.1 h.2⟩
  let j := (i ∘ₗ (multiplierTest p W).ker.subtype).codRestrict (ratioKernel s W)
    (fun T ↦ (hker T.val).mp T.property)
  have hj : Function.Bijective j := by
    constructor
    · intro x y e
      exact Subtype.ext (LinearMap.ext fun v ↦ Subtype.ext
        (LinearMap.congr_fun (congrArg Subtype.val e) v))
    · rintro ⟨T, hT⟩
      have hT' (v : M) : T v ∈ M := hw ((Submodule.Quotient.mk_eq_zero _).mp
        (LinearMap.congr_fun (LinearMap.mem_ker.mp hT.2) v))
      let T' := T.codRestrict M hT'
      exact ⟨⟨T', (hker _).mpr hT⟩, rfl⟩
  rw [← he]
  exact ⟨ratioEquiv s (by rwa [he]) W ≪≫ₗ (LinearEquiv.ofBijective j hj).symm⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u
variable {k Y U V : Type u} [Field k] {A : Subalgebra k (Y → k)} (φ : A →ₐ[k] k)
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

-- Functions regular near an extra point specified by a character, extended by their values
-- there. The extra point is indexed by `none`.
def specializing : Subalgebra k (Option Y → k) where
  carrier := {f | ∃ a b : A, φ b ≠ 0 ∧ φ b * f none = φ a ∧
    ∀ y, b.val y ≠ 0 → b.val y * f (some y) = a.val y}
  algebraMap_mem' c := by
    refine ⟨algebraMap k A c, 1, by simp, ?_, fun y _ ↦ ?_⟩
    · rw [map_one, one_mul, φ.commutes]; rfl
    · exact one_mul _
  add_mem' := by
    rintro f g ⟨a, b, hb, hf, hf'⟩ ⟨c, d, hd, hg, hg'⟩
    refine ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, fun y hy ↦ ?_⟩
    · rw [map_mul, map_add, map_mul, map_mul, Pi.add_apply, ←hf, ←hg]; ring
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.mul_apply, Pi.add_apply]
      rw [← hf' y (left_ne_zero_of_mul hy), ← hg' y (right_ne_zero_of_mul hy)]; ring
  mul_mem' := by
    rintro f g ⟨a, b, hb, hf, hf'⟩ ⟨c, d, hd, hg, hg'⟩
    refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, fun y hy ↦ ?_⟩
    · rw [map_mul, map_mul, Pi.mul_apply, ←hf, ←hg]; ring
    · simp only [Subalgebra.coe_mul, Pi.mul_apply]
      rw [← hf' y (left_ne_zero_of_mul hy), ← hg' y (right_ne_zero_of_mul hy)]; ring

-- The character value extends any global regular function.
def continued (a : A) : specializing φ :=
  ⟨fun z ↦ z.elim (φ a) a.val, a, 1, by simp, by rw [map_one, one_mul];rfl, fun _ _ ↦ one_mul _⟩

-- A member of the family in the specified principal neighbourhood of a character.
private theorem sample {f : Option Y → k} (h : f ∈ specializing φ) (hf : f none ≠ 0) :
    ∃ y, f (some y) ≠ 0 := by
  obtain ⟨a, b, hb, he, h⟩ := h
  by_contra! hn
  have hzero : b * a = 0 := by
    apply Subtype.ext; funext y
    change b.val y * a.val y = 0
    by_cases hy : b.val y = 0
    · rw [hy, zero_mul]
    · rw [← h y hy, hn, mul_zero, mul_zero]
  have hh := congrArg φ hzero
  rw [map_mul, map_zero, ← he] at hh
  exact (mul_ne_zero hb (mul_ne_zero hb hf)) hh

-- Specialization of an identity on a principal open containing the character.
theorem specialize_eq (d : A) (hd : φ d ≠ 0) {f g : Option Y → k}
    (hf : f ∈ specializing φ) (hg : g ∈ specializing φ)
    (h : ∀ y, d.val y ≠ 0 → f (some y) = g (some y)) : f none = g none := by
  by_contra hn
  have hne : ((continued φ d).val * (f - g)) none ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hn)
  obtain ⟨y, hy⟩ := sample φ (mul_mem (continued φ d).property (sub_mem hf hg)) hne
  exact (sub_ne_zero.mp (right_ne_zero_of_mul hy)) (h y (left_ne_zero_of_mul hy))

-- A fraction with nonvanishing denominator has a well-defined value at the extra point.
private theorem specialize_scalar {d : A} (hd : φ d ≠ 0) {f : Y → k} (hf : f ∈ fraction A d) :
    ∃ c : k, (fun z : Option Y ↦ z.elim c f) ∈ specializing φ := by
  obtain ⟨n, g, hg, he⟩ := hf
  let a : A := ⟨g, hg⟩
  refine ⟨φ a / φ (d ^ n), d * a, d ^ (n + 1), ?_, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hd
  · change φ (d ^ (n + 1)) * (φ a / φ (d ^ n)) = φ (d * a)
    rw [map_pow, map_pow, map_mul, pow_succ]
    field_simp
  · intro y hy
    change d.val y ^ (n + 1) * f y = d.val y * g y
    have hne : d.val y ≠ 0 := fun hz ↦ hy (by change d.val y ^ (n + 1) = 0; simp [hz])
    rw [pow_succ', mul_assoc, he y hne]

-- Extension of a vector-valued family to a character in the indicated denominator chart.
private theorem specialize_linear [Module.Finite k V] {d : A} (hd : φ d ≠ 0) {F : Y → U →ₗ[k] V}
    (h : Regular (fraction A d) F) :
    ∃ p : U →ₗ[k] V, Regular (specializing φ) (fun z ↦ z.elim p F) := by
  choose c hc using fun x l ↦ specialize_scalar φ hd (h x l)
  have unique {f : Y → k} {a b : k} (ha : (fun z : Option Y ↦ z.elim a f) ∈ specializing φ)
      (hb : (fun z : Option Y ↦ z.elim b f) ∈ specializing φ) : a = b :=
    specialize_eq φ d hd ha hb (fun _ _ ↦ rfl)
  let T : U →ₗ[k] Module.Dual k (Module.Dual k V) :=
    { toFun := fun x ↦
        { toFun := fun l ↦ c x l
          map_add' := by
            intro l m
            exact specialize_eq φ d hd (hc x (l + m)) (add_mem (hc x l) (hc x m)) (fun _ _ ↦ rfl)
          map_smul' := by
            intro a l
            exact specialize_eq φ d hd (hc x (a • l)) ((specializing φ).smul_mem (hc x l) a)
              (fun _ _ ↦ rfl) }
      map_add' := by
        intro x y; apply LinearMap.ext; intro l
        apply specialize_eq φ d hd (hc (x + y) l) (add_mem (hc x l) (hc y l))
        intro z _; change l (F z (x + y)) = l (F z x) + l (F z y); rw [map_add, map_add]
      map_smul' := by
        intro a x; apply LinearMap.ext; intro l
        apply specialize_eq φ d hd (hc (a • x) l) ((specializing φ).smul_mem (hc x l) a)
        intro z _; change l (F z (a • x)) = a • l (F z x); rw [map_smul, map_smul] }
  let p := (Module.evalEquiv k V).symm.toLinearMap ∘ₗ T
  refine ⟨p, fun x l ↦ ?_⟩
  have he : l (p x) = c x l := LinearMap.congr_fun ((Module.evalEquiv k V).apply_symm_apply (T x)) l
  convert hc x l using 1
  funext z; cases z with
  | none => exact he
  | some _ => rfl

-- Rank comparison with a member of a specified principal neighbourhood of the character.
private theorem specialize_rank [Module.Finite k U] {d : A} (hd : φ d ≠ 0)
    {F : Option Y → U →ₗ[k] V} (h : Regular (specializing φ) F) :
    ∃ y, d.val y ≠ 0 ∧ Module.finrank k (F none).range ≤ Module.finrank k (F (some y)).range := by
  obtain ⟨e, he, hE⟩ := h.rank_open none
  have hn : ((continued φ d).val * e.val) none ≠ 0 := mul_ne_zero hd (by rw [he]; exact one_ne_zero)
  obtain ⟨y, hy⟩ := sample φ (mul_mem (continued φ d).property e.property) hn
  exact ⟨y, left_ne_zero_of_mul hy, hE _ (right_ne_zero_of_mul hy)⟩

-- The nullity bound at a specializing character under the stated neighbourhood hypothesis.
private theorem specialize_nullity [Module.Finite k U] {d : A} (hd : φ d ≠ 0)
    {F : Option Y → U →ₗ[k] V} (h : Regular (specializing φ) F) :
    ∃ y, d.val y ≠ 0 ∧ Module.finrank k (F (some y)).ker ≤ Module.finrank k (F none).ker := by
  obtain ⟨y, hy, he⟩ := specialize_rank φ hd h
  refine ⟨y, hy, ?_⟩
  have := (F (some y)).finrank_range_add_finrank_ker
  have := (F none).finrank_range_add_finrank_ker
  omega

-- An identity between values of regular maps specializes to their values at the character.
private theorem specialize_vector [Module.Finite k V] {d : A} (hd : φ d ≠ 0)
    {F : Option Y → U →ₗ[k] V} (h : Regular (specializing φ) F)
    (u : U) (v : V) (he : ∀ y, d.val y ≠ 0 → F (some y) u = v) : F none u = v := by
  apply (Module.evalEquiv k V).injective
  apply LinearMap.ext
  intro l
  apply specialize_eq φ d hd (h u l) ((specializing φ).algebraMap_mem (l v))
  intro y hy; exact congrArg l (he y hy)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Y U V : Type u} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [Module.Finite k V]
  {A : Subalgebra k (Y → k)}

-- Normalization of a quotient map on a nonzero minor using the given determinant functions.
theorem normalize_minor (p : Y → U →ₗ[k] V) (s : Y → k)
    (a : (V →ₗ[k] U) → A) (ha : ∀ g y, (a g).val y = s y * LinearMap.det (p y ∘ₗ g))
    (g : V →ₗ[k] U) : ∃ q : Y → U →ₗ[k] V, Regular (fraction A (a g)) q ∧
      ∀ y, (a g).val y ≠ 0 → q y ∘ₗ g = LinearMap.id ∧ (q y).ker = (p y).ker ∧
        ∀ h, (a h).val y = (a g).val y * LinearMap.det (q y ∘ₗ h) := by
  classical
  have ex (y : Y) : ∃ q : U →ₗ[k] V, (a g).val y ≠ 0 → q ∘ₗ g = LinearMap.id ∧ q.ker = (p y).ker ∧
      ∀ h, (a h).val y = (a g).val y * LinearMap.det (q ∘ₗ h) := by
    by_cases hd : (a g).val y = 0
    · exact ⟨0, fun h ↦ (h hd).elim⟩
    rw [ha] at hd
    have hdet := right_ne_zero_of_mul hd
    have hin := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)))
    let e := LinearEquiv.ofBijective (p y ∘ₗ g) ⟨hin, LinearMap.injective_iff_surjective.mp hin⟩
    let q := e.symm.toLinearMap ∘ₗ p y
    have hs : q ∘ₗ g = LinearMap.id := LinearMap.ext (fun x ↦ e.symm_apply_apply x)
    refine ⟨q, fun _ ↦ ⟨hs, ?_, fun h ↦ ?_⟩⟩
    · ext x
      change e.symm (p y x) = 0 ↔ p y x = 0
      exact map_eq_zero_iff _ e.symm.injective
    · have he : p y = (p y ∘ₗ g) ∘ₗ q := LinearMap.ext (fun x ↦ (e.apply_symm_apply (p y x)).symm)
      rw [ha, ha, mul_assoc, ← LinearMap.det_comp, ← LinearMap.comp_assoc, ← he]
  choose q hq using ex
  refine ⟨q, fun x l ↦ ?_, hq⟩
  refine ⟨1, _, (a (g + l.smulRight x) - a g).property, fun y hy ↦ ?_⟩
  obtain ⟨hs, _, he⟩ := hq y hy
  have hh : q y ∘ₗ (g + l.smulRight x) = LinearMap.transvection l (q y x) := by
    rw [LinearMap.comp_add, hs]; ext; simp [LinearMap.transvection.apply]
  change _ = (a (g + l.smulRight x)).val y - (a g).val y
  rw [he (g + l.smulRight x), hh, LinearMap.transvection.det, pow_one]; ring

-- Specialization of a normalized quotient frame and its determinant ratios at a character off the
-- chosen minor's zero locus.
theorem specialize_minor (φ : A →ₐ[k] k) (p : Y → U →ₗ[k] V) (s : Y → k)
    (a : (V →ₗ[k] U) → A) (ha : ∀ g y, (a g).val y = s y * LinearMap.det (p y ∘ₗ g))
    (g : V →ₗ[k] U) (hg : φ (a g) ≠ 0) :
    ∃ q : Option Y → U →ₗ[k] V, Regular (specializing φ) q ∧
      q none ∘ₗ g = LinearMap.id ∧ (∀ h, φ (a h) = φ (a g) * LinearMap.det (q none ∘ₗ h)) ∧
      ∀ y, (a g).val y ≠ 0 → q (some y) ∘ₗ g = LinearMap.id ∧ (q (some y)).ker = (p y).ker := by
  obtain ⟨Q, hQ, h⟩ := normalize_minor p s a ha g
  obtain ⟨u, hu⟩ := specialize_linear φ hg hQ
  let q : Option Y → U →ₗ[k] V := fun y ↦ y.elim u Q
  refine ⟨q, hu, ?_, fun j ↦ ?_, fun y hy ↦ ⟨(h y hy).1, (h y hy).2.1⟩⟩
  · apply LinearMap.ext; intro x
    exact specialize_vector φ hg hu (g x) x (fun y hy ↦ LinearMap.congr_fun (h y hy).1 x)
  · have hr : Regular (specializing φ) (fun t ↦ q t ∘ₗ j) := fun x l ↦ hu (j x) l
    exact specialize_eq φ (a g) hg (continued φ (a j)).property
      (mul_mem (continued φ (a g)).property hr.det) (fun y hy ↦ (h y hy).2.2 j)

variable {E : Type u} [AddCommGroup E] [Module k E] {M D : Submodule k E}

-- The section of a quotient frame determines a complementary subspace and a projection onto it
-- with the same kernel.
theorem as_projection {g : D →ₗ[k] M} (hg : Function.Injective g) :
    ∃ (D' : Submodule k E) (_ : D' ≤ M) (e : D ≃ₗ[k] D'),
      ∀ p : M →ₗ[k] D, p ∘ₗ g = LinearMap.id → SplitsOn (e.toLinearMap ∘ₗ p) ∧
        plane (e.toLinearMap ∘ₗ p) = plane p := by
  let G := M.subtype ∘ₗ g
  let e := LinearEquiv.ofInjective G (M.subtype_injective.comp hg)
  refine ⟨G.range, ?_, e, fun p hp ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact (g x).property
  · intro x v h
    obtain ⟨w, rfl⟩ := e.surjective v
    have he : x = g w := Subtype.ext h
    rw [he, LinearMap.comp_apply, show p (g w) = w from LinearMap.congr_fun hp w]; rfl
  · have he : (e.toLinearMap ∘ₗ p).ker = p.ker := by
      ext x
      change e (p x) = 0 ↔ p x = 0
      exact map_eq_zero_iff _ e.injective
    rw [plane, plane, he]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
open scoped TensorProduct
universe u
variable {k Y K : Type u} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k (Y → k)} (φ : A →ₐ[k] k)
    {M B D : Submodule k K} [Module.Finite k M] [Module.Finite k D] [Module.Finite k B]
    {e r : ℕ}

omit [Module.Finite k D] in
private theorem specialize_series_projection {d : A} (hd : φ d ≠ 0)
    (hD : D ≤ M) (he : finrank k D = e) (hm : e < finrank k M)
    (p : Option Y → M →ₗ[k] D) (h : Regular (specializing φ) p)
    (hs : SplitsOn (p none)) (hp : ∀ y, d.val y ≠ 0 → SplitsOn (p (some y)) ∧
      plane (p (some y)) ∈ SeriesLocus M B e r) :
    plane (p none) ∈ SeriesLocus M B e r := by
  have hr : generated p ≤ specializing φ := by
    apply Algebra.adjoin_le; rintro _ ⟨x, l, rfl⟩; exact h x l
  have hsur : Function.Surjective (p none) := fun x ↦ ⟨⟨x.val, hD x.property⟩, hs _ x rfl⟩
  have hdim : finrank k (plane (p none)) + e = finrank k M := by
    have hh := (p none).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, he] at hh
    rw [plane, ← (Submodule.equivMapOfInjective M.subtype M.subtype_injective _).finrank_eq,
      add_comm]; exact hh
  have hne : plane (p none) ≠ ⊥ := by
    intro he; rw [he, finrank_bot] at hdim; omega
  refine ⟨⟨?_, hdim, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact x.property
  · have hprod : Regular (specializing φ) (fun y ↦ productMap B (p y)) :=
      fun x l ↦ hr (product_regular p B x l)
    obtain ⟨y, hy, hle⟩ := specialize_rank φ hd hprod
    obtain ⟨hy', hY⟩ := hp y hy
    rw [product_range hD hs, product_range hD hy'] at hle
    exact (Nat.add_le_add_right hle e).trans hY.1.2.2
  · obtain ⟨y, hy, hle⟩ := specialize_nullity φ hd (regular_multiplier h M)
    obtain ⟨hy', hY⟩ := hp y hy
    have hyne : plane (p (some y)) ≠ ⊥ := by
      intro he; have hdim' := hY.1.2.1; rw [he, finrank_bot] at hdim'; omega
    obtain ⟨a⟩ := multiplier_kernel hD hs hne le_rfl
    obtain ⟨b⟩ := multiplier_kernel hD hy' hyne le_rfl
    rw [← a.finrank_eq, ← b.finrank_eq] at hle
    exact hY.2.trans hle

-- Specialization of the two series-locus rank conditions in a normalized projection chart.
theorem specialize_series {d : A} (hd : φ d ≠ 0) (he : finrank k D = e) (hm : e < finrank k M)
    (p : Option Y → M →ₗ[k] D) (h : Regular (specializing φ) p) (g : D →ₗ[k] M)
    (hs : p none ∘ₗ g = LinearMap.id) (hp : ∀ y, d.val y ≠ 0 → p (some y) ∘ₗ g = LinearMap.id ∧
      plane (p (some y)) ∈ SeriesLocus M B e r) :
    plane (p none) ∈ SeriesLocus M B e r := by
  have hin : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse (p none) g from fun x ↦ LinearMap.congr_fun hs x)
  obtain ⟨E, hE, L, hL⟩ := as_projection hin
  have : Module.Finite k E := Module.Finite.of_surjective _ L.surjective
  rw [← (hL _ hs).2]
  apply specialize_series_projection φ hd hE (L.finrank_eq.symm.trans he) hm
    (fun y ↦ L.toLinearMap ∘ₗ p y) (fun x l ↦ h x (l ∘ₗ L.toLinearMap)) (hL _ hs).1
  intro y hy
  obtain ⟨hs', hY⟩ := hp y hy
  exact ⟨(hL _ hs').1, by rw [(hL _ hs').2]; exact hY⟩

-- Realization of the nonvertex characters of the series cone at the specified dimensions.
theorem plucker_character (he : finrank k D = e) (hm : e < finrank k M)
    (φ : Plucker (SeriesLocus M B e r) M D →ₐ[k] k)
    (hφ : ∃ i, φ (coordinates (SeriesLocus M B e r) M D i) ≠ 0) :
    ∃ z, ∀ a, φ a = a.val z := by
  let S := SeriesLocus M B e r
  let p (z : k × QuotientFrames S M D) := z.2.val
  let w := quotientFamily S M D
  let a := minor w
  obtain ⟨i, hi⟩ := hφ
  let g := columnSet k M D i
  have hn : φ (a g) ≠ 0 := hi
  obtain ⟨q, hq, hg, hs, h⟩ := specialize_minor φ p Prod.fst a (fun _ _ ↦ rfl) g hn
  have hY : plane (q none) ∈ S := by
    apply specialize_series φ hn he hm q hq g hg
    intro y hy
    refine ⟨(h y hy).1, ?_⟩
    rw [plane, (h y hy).2]; exact y.2.property.2
  let Q : QuotientFrames S M D := ⟨q none, fun v ↦ ⟨g v, LinearMap.congr_fun hg v⟩, hY⟩
  let z := (φ (a g), Q)
  refine ⟨z, fun b ↦ ?_⟩
  have hb : b ∈ Algebra.adjoin k (Set.range (coordinates S M D)) := by
    rw [coordinates, generates]; exact Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem b h => obtain ⟨j, rfl⟩ := h; exact hs (columnSet k M D j)
  | algebraMap c => exact φ.commutes c
  | add _ _ _ _ hb hc => rw [map_add, hb, hc]; rfl
  | mul _ _ _ _ hb hc => rw [map_mul, hb, hc]; rfl

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k K Y : Type u} [Field k] [Field K] [Algebra k K]
  {A : Subalgebra k (Y → k)} {M D E : Submodule k K}

-- Requiring the output of a multiplier to lie in the second plane adds the equations for a
-- composite of linear maps to the homogeneous multiplier equations.
private def partnerTest (p : M →ₗ[k] D) (q : M →ₗ[k] E) :=
  (multiplierTest p M).prod (LinearMap.llcomp k M M E q)

private theorem plane_iff (q : M →ₗ[k] E) (x : M) : x.val ∈ plane q ↔ q x = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = x from Subtype.ext he) ▸ (show q y = 0 from hy)
  · exact fun h ↦ ⟨x, h, rfl⟩

private theorem multiplier_ker_iff (p : M →ₗ[k] D) (W : Submodule k K) (T : M →ₗ[k] M) :
    T ∈ (multiplierTest p W).ker ↔
      ratioTest (rest p) (M.subtype ∘ₗ T) = 0 ∧ ∀ x, (T x).val ∈ W := by
  change (ratioTest (rest p) (M.subtype ∘ₗ T), W.mkQ ∘ₗ M.subtype ∘ₗ T) = (0, 0) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h x ↦ (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h x),
    fun h ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h x)⟩

private theorem partner_ker (p : M →ₗ[k] D) (q : M →ₗ[k] E) :
    (partnerTest p q).ker = (multiplierTest p (plane q)).ker := by
  ext T
  change (multiplierTest p M T, q ∘ₗ T) = (0, 0) ↔ _
  rw [Prod.mk.injEq, ← LinearMap.mem_ker, multiplier_ker_iff, multiplier_ker_iff]
  rw [and_iff_left (show ∀ x, (T x).val ∈ M from fun x ↦ (T x).property)]
  apply and_congr_right; intro _
  exact ⟨fun h x ↦ (plane_iff q _).mpr (LinearMap.congr_fun h x),
    fun h ↦ LinearMap.ext fun x ↦ (plane_iff q _).mp (h x)⟩

variable [Module.Finite k M]

-- Regularity of the pair test in the given families of projections.
private theorem partner_regular {p : Y → M →ₗ[k] D} {q : Y → M →ₗ[k] E}
    (hp : Regular A p) (hq : Regular A q) : Regular (U := M →ₗ[k] M)
      (V := ((M →ₗ[k] M →ₗ[k] K) × (M →ₗ[k] K ⧸ M)) × (M →ₗ[k] E))
      A (fun y ↦ partnerTest (p y) (q y)) := by
  have h : Regular (U := M →ₗ[k] M) (V := M →ₗ[k] E) A
      (fun y ↦ LinearMap.llcomp k M M E (q y)) := by
    apply regular_curry (U := M) (V := E)
    intro T x l; exact hq (T x) l
  exact Regular.pair (regular_multiplier hp M) h

-- Equivalence criterion by positive kernel dimension for the specified split projections.
private theorem partner_pos (hD : D ≤ M) {p : M →ₗ[k] D} (hp : SplitsOn p) (q : M →ₗ[k] E)
    (hne : plane p ≠ ⊥) (he : finrank k (plane p) = finrank k (plane q)) :
    (∃ z : K, z ≠ 0 ∧ (z • (plane p)) = plane q) ↔ 0 < finrank k (partnerTest p q).ker := by
  have hle : plane q ≤ M := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨e⟩ := multiplier_kernel hD hp hne hle
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let f := (LinearMap.mulRight k x ∘ₗ (plane q / plane p).subtype).codRestrict
    (plane q) (fun z ↦ z.property x hx)
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext
    (mul_right_cancel₀ hx0 (congrArg Subtype.val he))
  have := Module.Finite.of_injective f hi
  rw [partner_ker, ← e.finrank_eq, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  constructor
  · rintro ⟨z, hz, hs⟩ hbot
    have hm : z ∈ plane q / plane p := Submodule.mem_div_iff_smul_subset.mpr hs.le
    rw [hbot, Submodule.mem_bot] at hm; exact hz hm
  · intro h
    obtain ⟨z, hz, hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨z, hz', shift_eq he hz' hz⟩

-- Specialization of equivalence for normalized quotient maps of the prescribed dimensions.
theorem specialize_partner (φ : A →ₐ[k] k) {d : A} (hd : φ d ≠ 0)
    (p : Option Y → M →ₗ[k] D) (q : Option Y → M →ₗ[k] E)
    (hp : Regular (specializing φ) p) (hq : Regular (specializing φ) q) (g : D →ₗ[k] M)
    (hs : p none ∘ₗ g = LinearMap.id) (he : finrank k (plane (p none)) = finrank k (plane (q none)))
    (hn : plane (p none) ≠ ⊥)
    (h : ∀ y, d.val y ≠ 0 → p (some y) ∘ₗ g = LinearMap.id ∧ plane (p (some y)) ≠ ⊥ ∧
      finrank k (plane (p (some y))) = finrank k (plane (q (some y))) ∧
      ∃ z : K, z ≠ 0 ∧ (z • (plane (p (some y)))) = plane (q (some y))) :
    ∃ z : K, z ≠ 0 ∧ (z • (plane (p none))) = plane (q none) := by
  have hin : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse (p none) g from fun x ↦ LinearMap.congr_fun hs x)
  obtain ⟨D', hD, L, hL⟩ := as_projection hin
  let u := fun y ↦ L.toLinearMap ∘ₗ p y
  have hu : Regular (specializing φ) u := fun x l ↦ hp x (l ∘ₗ L.toLinearMap)
  obtain ⟨y, hy, hle⟩ := specialize_nullity φ hd (partner_regular hu hq)
  obtain ⟨hs', hne, he', hz⟩ := h y hy
  have h₁ : plane (u (some y)) = _ := (hL _ hs').2
  have h₂ : plane (u none) = _ := (hL _ hs).2
  rw [← h₁] at hne he' hz
  rw [← h₂] at hn he ⊢
  apply (partner_pos hD (hL _ hs).1 _ hn he).mpr
  exact lt_of_lt_of_le ((partner_pos hD (hL _ hs').1 _ hne he').mp hz) hle

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
