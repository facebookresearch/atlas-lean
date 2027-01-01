/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import MathlibExt.AlgebraicGeometry.BrillNoetherEliminate
public import MathlibExt.AlgebraicGeometry.BrillNoetherPartners
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
open scoped Pointwise

@[expose] public noncomputable section

/-!
# Finitely many partners and the local covering condition

Over an algebraically closed field of characteristic zero, let `M`, `D` and `B` be
finite-dimensional subspaces of a field extension, with `dim D = e < dim M`. Assume `M / V` has
dimension `r + 1` on the series locus. The criterion `bound_from_constraints` gives `ShortBundle`
from a finite principal cover of the punctured cone with compatible rank-`r` affine frames and a
map from a finite-type parameter algebra to the total-space algebra. It requires constraints with
finite partner fibres at every parameter character and a partner satisfying them at each point
above the cover.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u v
open MvPolynomial Cover
variable {k Z : Type u} [Field k] {I : Type} [Fintype I] {J : Type v} [Finite J]

-- Every scaled coordinate vector is in a member of the specified finite family of polynomial
-- images.
private def PolynomialCover (g : I → Z → k) {m : ℕ}
    (p : J → I → MvPolynomial (Fin m) k) : Prop :=
  ∀ t : k, ∀ z : Z, ∃ j : J, ∃ x : Fin m → k, ∀ i, t * g i z = aeval x (p j i)

private theorem relation {m n : ℕ} (h : n < m) (f : Fin m → MvPolynomial (Fin n) k) :
    ∃ q : MvPolynomial (Fin m) k, q ≠ 0 ∧ aeval f q = 0 := by
  have hn : ¬Function.Injective (aeval (R := k) f) := by
    intro hin
    have he := (algebraicIndependent_iff_injective_aeval.mpr hin).lift_cardinalMk_le_trdeg
    have hle : m ≤ n := by simpa using he
    exact h.not_ge hle
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hn
  exact ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, hxy, sub_self]⟩

omit [Fintype I] in
private theorem independent_bound [Finite I] {m n : ℕ} (g : I → Z → k)
    (p : J → I → MvPolynomial (Fin n) k) (hp : PolynomialCover g p)
    (b : Fin m → coneRing g) (hb : ∀ j, b j ∈ Submodule.span k (Set.range (axis g)))
    (hin : Function.Injective (aeval (R := k) b)) : m ≤ n := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (hb j)
  by_contra! h
  let f (w : J) (j : Fin m) := ∑ i, c j i • p w i
  choose q hq he using fun w ↦ relation h (f w)
  have hh : aeval b (∏ w, q w) = 0 := by
    apply Subtype.ext; funext z
    let ev := (Pi.evalAlgHom k (fun _ ↦ k) z).comp (coneRing g).val
    obtain ⟨w, x, hx⟩ := hp z.1 z.2
    have h₁ : (ev.comp (aeval (R := k) b)) = (aeval x).comp (aeval (R := k) (f w)) := by
      apply MvPolynomial.algHom_ext
      intro j
      change ev (aeval b (X j)) = aeval x (aeval (f w) (X j))
      rw [aeval_X, aeval_X, ←hc j]
      unfold f
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, map_smul]
      exact congrArg (c j i • ·) (hx i)
    change (ev.comp (aeval b)) _ = 0
    rw [h₁, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [AlgHom.comp_apply, he, map_zero])
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hq j)) (hin (hh.trans (map_zero _).symm))

-- Detection of nonzero homogeneous coordinates by `n` linear combinations under the finite
-- polynomial parametrization hypothesis over the infinite field.
private theorem avoid_images [Infinite k] {n : ℕ} (g : I → Z → k)
    (p : J → I → MvPolynomial (Fin n) k) (hp : PolynomialCover g p) :
    ∃ c : Fin n → I → k, ∀ z, (∃ i, g i z ≠ 0) → ∃ j, (∑ i, c j i * g i z) ≠ 0 := by
  classical
  cases isEmpty_or_nonempty Z with
  | inl h => exact ⟨0, fun z ↦ isEmptyElim z⟩
  | inr h =>
    let V := Submodule.span k (Set.range (axis g))
    let e := (Fintype.equivFin I).symm
    let a := axis g ∘ e
    have ha : Set.range a = Set.range (axis g) := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp [a]⟩
    obtain ⟨m, b, hb, hi, hf⟩ := linear_normalization V a
      (fun i ↦ Submodule.subset_span (Set.mem_range_self (e i))) (by rw [ha, generates])
    have hm := independent_bound g p hp b hb hi
    choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (hb j)
    let L := Fin.castLE hm
    let C : Fin n → I → k := Function.extend L c 0
    have hC (j : Fin m) : C (L j) = c j := (Fin.castLE_injective hm).extend_apply _ _ _
    let := (aeval (R := k) b).toRingHom.toAlgebra
    have hfin : Module.Finite (MvPolynomial (Fin m) k) (coneRing g) := hf
    refine ⟨C, fun z ⟨i, hi⟩ ↦ ?_⟩
    let ev := (Pi.evalAlgHom k (fun _ ↦ k) (1, z)).comp (coneRing g).val
    have hex : ∃ v ∈ V, ev v ≠ 0 := ⟨_, Submodule.subset_span (Set.mem_range_self i),
      mul_ne_zero one_ne_zero hi⟩
    obtain ⟨j, hj⟩ := (detects_vertex V (conical_span g) b hb rfl ev).mp hex
    refine ⟨L j, ?_⟩
    rw [← hc j, map_sum] at hj
    rw [hC]
    apply ne_of_eq_of_ne _ hj
    apply Finset.sum_congr rfl
    intro l hl
    rw [map_smul]
    change c j l * g l z = c j l * (1 * g l z)
    rw [one_mul]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k U D W : Type u} [Field k] [AddCommGroup U] [Module k U] [Module.Finite k U]
  [AddCommGroup D] [Module k D] [Module.Finite k D]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

private theorem det_switch (f : U →ₗ[k] D) (g : D →ₗ[k] U) :
    LinearMap.det (LinearMap.id + g ∘ₗ f) = LinearMap.det (LinearMap.id + f ∘ₗ g) := by
  let b := Module.finBasis k U
  let c := Module.finBasis k D
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c, Matrix.det_one_add_mul_comm]

-- The signed minor obtained by complementing the columns of a subspace frame.
private def joinedDet (e : U ≃ₗ[k] W × D) (f : W →ₗ[k] U) (g : D →ₗ[k] U) : k :=
  LinearMap.det (e.toLinearMap ∘ₗ f.coprod g)

-- Proportionality of complementary signed minors for the matching inclusion and quotient frames.
omit [Module.Finite k U] in
private theorem joined_proportional (e : U ≃ₗ[k] W × D) (f : W →ₗ[k] U) (p : U →ₗ[k] D)
    (hp : Function.Surjective p) (h : f.range = p.ker) :
    ∃ c : k, c ≠ 0 ∧ ∀ g : D →ₗ[k] U, joinedDet e f g = c * LinearMap.det (p ∘ₗ g) := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hx (v : D) : p (s v) = v := LinearMap.congr_fun hs v
  let u := f.coprod s
  have hu : Function.Surjective u := by
    intro x
    have hmem : x - s (p x) ∈ f.range := by rw [h, LinearMap.mem_ker, map_sub, hx, sub_self]
    obtain ⟨w, hw⟩ := hmem
    exact ⟨(w, p x), show f w + s (p x) = x by rw [hw, sub_add_cancel]⟩
  have hin : Function.Injective u := by
    have hs' : Function.Surjective (e.toLinearMap ∘ₗ u) := e.surjective.comp hu
    have hi := LinearMap.injective_iff_surjective.mpr hs'
    exact fun x y h ↦ hi (congrArg e h)
  let L := LinearEquiv.ofBijective u ⟨hin, hu⟩
  let π := LinearMap.snd k W D
  have hπ (x : U) : π (L.symm x) = p x := by
    obtain ⟨⟨w, d⟩, rfl⟩ := L.surjective x
    rw [L.symm_apply_apply]
    have hz : p (f w) = 0 := by
      apply LinearMap.mem_ker.mp; rw [← h]; exact ⟨_, rfl⟩
    change d = p (f w + s d)
    rw [map_add, hz, hx, zero_add]
  refine ⟨joinedDet e f s, ?_, fun g ↦ ?_⟩
  · apply IsUnit.ne_zero
    rw [joinedDet, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot]
    exact e.injective.comp hin
  · let v := L.symm.toLinearMap ∘ₗ (g - s)
    have he : e.toLinearMap ∘ₗ f.coprod g =
        (e.toLinearMap ∘ₗ u) ∘ₗ (LinearMap.id + v ∘ₗ π) := by
      apply LinearMap.ext
      rintro ⟨w, d⟩
      change e (f w + g d) = e (L ((w, d) + L.symm (g d - s d)))
      rw [map_add L, L.apply_symm_apply]
      change e (f w + g d) = e ((f w + s d) + (g d - s d))
      congr 1; abel
    have hd : LinearMap.id + π ∘ₗ v = p ∘ₗ g := by
      apply LinearMap.ext
      intro x
      change x + π (L.symm (g x - s x)) = p (g x)
      rw [hπ, map_sub, hx]; abel
    rw [joinedDet, he, LinearMap.det_comp, det_switch, hd]; rfl

-- Homogeneity of the joined determinant under scaling of its inclusion columns.
omit [Module.Finite k U] in
private theorem joined_scale (e : U ≃ₗ[k] W × D) (f : W →ₗ[k] U) (g : D →ₗ[k] U) (c : k) :
    joinedDet e (c • f) g = c ^ finrank k W * joinedDet e f g := by
  let v := LinearMap.prodMap (c • (LinearMap.id : W →ₗ[k] W)) (LinearMap.id : D →ₗ[k] D)
  have he : e.toLinearMap ∘ₗ (c • f).coprod g = (e.toLinearMap ∘ₗ f.coprod g) ∘ₗ v := by
    apply LinearMap.ext; rintro ⟨w, d⟩
    change e (c • f w + g d) = e (f (c • w) + g d)
    rw [map_smul]
  rw [joinedDet, he, LinearMap.det_comp, mul_comm]
  unfold v
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, mul_one]
  rfl

open MvPolynomial

-- Polynomial parametrization of the joined determinants for a linear family of frames.
omit [Module.Finite k U] in
private theorem joined_polynomial {n : ℕ} (e : U ≃ₗ[k] W × D)
    (f : (Fin n → k) →ₗ[k] W →ₗ[k] U) (g : D →ₗ[k] U) :
    ∃ p : MvPolynomial (Fin n) k, ∀ x, aeval x p = joinedDet e (f x) g := by
  let R := Algebra.adjoin k (Set.range (fun i : Fin n ↦ fun x : Fin n → k ↦ x i))
  let b := Pi.basisFun k (Fin n)
  have hl (l : (Fin n → k) →ₗ[k] k) : (fun x ↦ l x) ∈ R := by
    have he : (fun x ↦ l x) = ∑ i, (fun x : Fin n → k ↦ x i) * algebraMap k _ (l (b i)) := by
      funext x
      have he := congrArg l (b.sum_repr x)
      rw [map_sum] at he
      rw [Finset.sum_apply]
      exact he.symm.trans (Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul]; rfl))
    rw [he]; exact R.sum_mem fun i _ ↦ mul_mem (Algebra.subset_adjoin (Set.mem_range_self i))
      (R.algebraMap_mem _)
  have h : Regular R (fun x ↦ e.toLinearMap ∘ₗ (f x).coprod g) := by
    rintro ⟨w, d⟩ l
    let atW : (W →ₗ[k] U) →ₗ[k] U :=
      { toFun := fun u ↦ u w
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L := l ∘ₗ e.toLinearMap ∘ₗ atW ∘ₗ f
    have he : (fun x ↦ l ((e.toLinearMap ∘ₗ (f x).coprod g) (w, d))) =
        (fun x ↦ L x) + algebraMap k _ (l (e (g d))) := by
      funext x; change l (e (f x w + g d)) = l (e (f x w)) + l (e (g d))
      rw [map_add, map_add]
    rw [he]; exact add_mem (hl L) (R.algebraMap_mem _)
  have hd := h.det
  unfold R at hd
  rw [Algebra.adjoin_range_eq_range_aeval] at hd
  obtain ⟨p, hp⟩ := hd
  refine ⟨p, fun x ↦ ?_⟩
  let ev := Pi.evalAlgHom k (fun _ : Fin n → k ↦ k) x
  have he := comp_aeval (fun i : Fin n ↦ fun x : Fin n → k ↦ x i) ev
  exact (congrArg (fun u ↦ u p) he).symm.trans (congrFun hp x)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module MvPolynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {M D W : Submodule k K}
  [Module.Finite k M] [Module.Finite k D] {r : ℕ}

-- Multipliers from a nonzero space into a finite-dimensional space are finite-dimensional.
private theorem mult_finite (h : W ≠ ⊥) : Module.Finite k (M / W) := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let f := (LinearMap.mulRight k x ∘ₗ (M / W).subtype).codRestrict M
    (fun z ↦ z.property x hx)
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext
    (mul_right_cancel₀ hne (congrArg Subtype.val he))
  exact Module.Finite.of_injective f hi

-- A multiplier, regarded as a map from `W` to `M`.
private def multiplyFrame (W M : Submodule k K) : (M / W) →ₗ[k] W →ₗ[k] M where
  toFun z := (LinearMap.mulLeft k z.val ∘ₗ W.subtype).codRestrict M
    (fun x ↦ z.property _ x.property)
  map_add' z w := by
    apply LinearMap.ext; intro x
    exact Subtype.ext (add_mul z.val w.val x.val)
  map_smul' c z := by
    apply LinearMap.ext; intro x
    exact Subtype.ext (smul_mul_assoc c z.val x.val)

omit [Module.Finite k M] [Module.Finite k D] in
private theorem frame_range (p : M →ₗ[k] D) (z : (M / W)) (h : (z.val • W) = plane p) :
    (multiplyFrame W M z).range = p.ker := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    have hx : z.val * u.val ∈ plane p := h ▸ (show z.val * u.val ∈ (z.val • W) from
      ⟨u.val, u.property, rfl⟩)
    obtain ⟨y, hy, he⟩ := hx
    exact (show y = multiplyFrame W M z u from Subtype.ext he) ▸ hy
  · intro hx
    have hy : x.val ∈ plane p := ⟨x, hx, rfl⟩
    rw [← h] at hy
    obtain ⟨y, hy, he⟩ := hy
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

-- Polynomial parametrization in `r + 1` variables of the scaled coordinates of a class with
-- multiplier dimension `r + 1`, over an algebraically closed field.
private theorem class_parametrization [IsAlgClosed k] (M D W : Submodule k K)
    [Module.Finite k M] [Module.Finite k D] (hle : W ≤ M) (hne : W ≠ ⊥)
    (hd : finrank k W + finrank k D = finrank k M) (hr : finrank k (M / W) = r + 1) :
    ∃ f : (Fin (finrank k D) → Fin (finrank k M)) → MvPolynomial (Fin (r + 1)) k,
      ∀ p : M →ₗ[k] D, Function.Surjective p → (∃ z : K, (z • W) = plane p) → ∀ t : k,
        ∃ x : Fin (r + 1) → k, ∀ i, t * LinearMap.det (p ∘ₗ columnSet k M D i) = aeval x (f i) := by
  have := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have := mult_finite (M := M) hne
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  let e : M ≃ₗ[k] W × D := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod, hd])
  let m : (Fin (r + 1) → k) ≃ₗ[k] (M / W) := LinearEquiv.ofFinrankEq _ _ (by simp [hr])
  let F := multiplyFrame W M ∘ₗ m.toLinearMap
  choose f hf using fun i ↦ joined_polynomial e F (columnSet k M D i)
  refine ⟨f, fun p hp ⟨z, hz⟩ t ↦ ?_⟩
  have hz' : z ∈ (M / W) := Submodule.mem_div_iff_smul_subset.mpr
    (hz.le.trans (by rintro _ ⟨x, _, rfl⟩; exact x.property))
  let v : (M / W) := ⟨z, hz'⟩
  obtain ⟨c, hc, hc'⟩ := joined_proportional e (multiplyFrame W M v) p hp (frame_range p v hz)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (t / c) (Module.finrank_pos (R := k) (M := W))
  obtain ⟨x, hx⟩ := m.surjective (a • v)
  refine ⟨x, fun i ↦ ?_⟩
  have he : F x = a • multiplyFrame W M v :=
    (congrArg (multiplyFrame W M) hx).trans (map_smul _ _ _)
  rw [hf, he, joined_scale, ha, hc', ←mul_assoc, div_mul_cancel₀ _ hc]

-- Avoidance by `r + 1` linear tests for a finite family of classes of the specified dimension over
-- an algebraically closed field.
private theorem class_avoidance [IsAlgClosed k] (M D : Submodule k K) [Module.Finite k M]
    [Module.Finite k D] (S : Set (Submodule k K)) (hS : S.Finite)
    (h : ∀ W ∈ S, W ≤ M ∧ W ≠ ⊥ ∧ finrank k W + finrank k D = finrank k M ∧
      finrank k (M / W) = r + 1) :
    ∃ c : Fin (r + 1) → (Fin (finrank k D) → Fin (finrank k M)) → k,
      ∀ p : M →ₗ[k] D, Function.Surjective p → (∃ W ∈ S, ∃ z : K, (z • W) = plane p) →
        (∃ i, LinearMap.det (p ∘ₗ columnSet k M D i) ≠ 0) →
        ∃ j, (∑ i, c j i * LinearMap.det (p ∘ₗ columnSet k M D i)) ≠ 0 := by
  have : Finite S := hS
  choose f hf using fun w : S ↦ class_parametrization M D w.val (h _ w.property).1
    (h _ w.property).2.1 (h _ w.property).2.2.1 (h _ w.property).2.2.2
  let Z := {p : M →ₗ[k] D // Function.Surjective p ∧ ∃ W ∈ S, ∃ z : K, (z • W) = plane p}
  let g i (p : Z) := LinearMap.det (p.val ∘ₗ columnSet k M D i)
  have hp : PolynomialCover g f := by
    intro t p
    obtain ⟨W, hW, hz⟩ := p.property.2
    exact ⟨⟨W, hW⟩, hf ⟨W, hW⟩ p.val p.property.1 hz t⟩
  obtain ⟨c, hc⟩ := avoid_images g f hp
  exact ⟨c, fun p hp hq ↦ hc ⟨p, hp, hq⟩⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Z Y U D : Type u} [Field k]
    [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup D] [Module k D] [Module.Finite k D]

-- Indices of the maximal minors of a quotient matrix.
abbrev Columns (k U D : Type u) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup D] [Module k D] := Fin (finrank k D) → Fin (finrank k U)

-- One maximal minor of a linear map.
private def detAt (p : U →ₗ[k] D) (i : Columns k U D) := LinearMap.det (p ∘ₗ columnSet k U D i)

-- At least one maximal minor of a surjective linear map is nonzero.
private theorem nonzero_minor (p : U →ₗ[k] D) (hp : Function.Surjective p) :
    ∃ i, detAt p i ≠ 0 := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  by_contra! h
  have he := minor_expansion p s
  rw [hs, LinearMap.det_id, Finset.sum_eq_zero (fun i _ ↦ by rw [show LinearMap.det
    (p ∘ₗ columnSet k U D i) = 0 from h i, mul_zero])] at he
  exact one_ne_zero he

-- Normalization at a character nonzero on the specified scaled minor.
private theorem specialize_columns {A : Subalgebra k (Y → k)} (φ : A →ₐ[k] k)
    (p : Y → U →ₗ[k] D) (s : Y → k) (a : Columns k U D → A)
    (ha : ∀ i y, (a i).val y = s y * detAt (p y) i) (i : Columns k U D) (hi : φ (a i) ≠ 0) :
    ∃ q : Option Y → U →ₗ[k] D, Regular (specializing φ) q ∧
      q none ∘ₗ columnSet k U D i = LinearMap.id ∧ (∀ j, φ (a j) = φ (a i) * detAt (q none) j) ∧
      ∀ y, (a i).val y ≠ 0 → q (some y) ∘ₗ columnSet k U D i = LinearMap.id ∧
        (q (some y)).ker = (p y).ker := by
  have mem (g : D →ₗ[k] U) : (fun y ↦ s y * LinearMap.det (p y ∘ₗ g)) ∈ A := by
    let c (j : Columns k U D) := ∏ l, (Module.finBasis k U).repr (g (Module.finBasis k D l)) (j l)
    have he : (fun y ↦ s y * LinearMap.det (p y ∘ₗ g)) = ∑ j, c j • (a j).val := by
      funext y; rw [minor_expansion, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, ha]; exact mul_left_comm _ _ _
    rw [he]; exact A.sum_mem fun j _ ↦ A.smul_mem (a j).property _
  let b (g : D →ₗ[k] U) : A := ⟨_, mem g⟩
  have hb (j : Columns k U D) : b (columnSet k U D j) = a j :=
    Subtype.ext (funext fun y ↦ (ha _ _).symm)
  obtain ⟨q, hq, hs, h, h'⟩ := specialize_minor φ p s b (fun _ _ ↦ rfl) (columnSet k U D i)
    (by rwa [hb])
  rw [hb] at h h'
  exact ⟨q, hq, hs, fun j ↦ (congrArg φ (hb j).symm).trans (h _), h'⟩

-- Products of the two systems of maximal minors.
private def segre (p q : Z → U →ₗ[k] D) (i : Columns k U D × Columns k U D) (z : Z) : k :=
  detAt (p z) i.1 * detAt (q z) i.2

variable {R : Type u} [CommRing R] [Algebra k R] (f : R →ₐ[k] (Z → k))
  (p q : Z → U →ₗ[k] D)

-- Relative homogeneous coordinates of a pair of quotient maps.
private abbrev pairAxis (i j : Columns k U D) := relativeAxis f (segre p q) (i, j)

-- The two quotient maps specialize simultaneously on the principal Segre chart.
private theorem segre_specialize (φ : relativeCone f (segre p q) →ₐ[k] k)
    (i j : Columns k U D) (h : φ (pairAxis f p q i j) ≠ 0) :
    ∃ u v : Option (k × Z) → U →ₗ[k] D, Regular (specializing φ) u ∧
      Regular (specializing φ) v ∧ u none ∘ₗ columnSet k U D i = LinearMap.id ∧
      v none ∘ₗ columnSet k U D j = LinearMap.id ∧
      (∀ l, φ (pairAxis f p q l j) = φ (pairAxis f p q i j) * detAt (u none) l) ∧
      ∀ y, (pairAxis f p q i j).val y ≠ 0 →
        (u (some y) ∘ₗ columnSet k U D i = LinearMap.id ∧ (u (some y)).ker = (p y.2).ker) ∧
        (v (some y) ∘ₗ columnSet k U D j = LinearMap.id ∧ (v (some y)).ker = (q y.2).ker) := by
  obtain ⟨u, hu, hui, hue, hu'⟩ := specialize_columns φ (fun y ↦ p y.2)
    (fun y ↦ y.1 * detAt (q y.2) j) (fun l ↦ pairAxis f p q l j) (fun l y ↦ by
      change y.1 * (detAt (p y.2) l * detAt (q y.2) j) = _; ring) i h
  obtain ⟨v, hv, hvj, _, hv'⟩ := specialize_columns φ (fun y ↦ q y.2)
    (fun y ↦ y.1 * detAt (p y.2) i) (fun l ↦ pairAxis f p q i l) (fun l y ↦ by
      change y.1 * (detAt (p y.2) i * detAt (q y.2) l) = _; ring) j h
  exact ⟨u, v, hu, hv, hui, hvj, hue, fun y hy ↦ ⟨hu' y hy, hv' y hy⟩⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k K Z R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] {M D B : Submodule k K} {e r : ℕ}

-- A family of vector membership tests using scalar coefficients in the parameter algebra.
structure Conditions (k K R : Type u) [Field k] [Field K] [Algebra k K] [CommRing R]
    [Algebra k R] (M : Submodule k K) (ι : Type) where
  T : Type u
  coef : ι → R
  col : T → ι → M

-- The vectors specified by the parameter value all belong to the plane.
def Conditions.Fits (C : Conditions k K R M ι) (φ : R →ₐ[k] k) (W : Submodule k K) : Prop :=
  ∀ t, (∑ i, φ (C.coef i) • C.col t i : M).val ∈ W

-- The affine parameter value at one point.
def pointCharacter (f : R →ₐ[k] (Z → k)) (z : Z) : R →ₐ[k] k :=
  (Pi.evalAlgHom k _ z).comp f

private theorem specialize_conditions [Module.Finite k D] {Y : Type u}
    {A : Subalgebra k (Y → k)} (ψ : A →ₐ[k] k) {d : A} (hd : ψ d ≠ 0)
    (C : Conditions k K R M ι) (b : R →ₐ[k] A) (φ : R →ₐ[k] k) (he : ∀ x, ψ (b x) = φ x)
    (q : Option Y → M →ₗ[k] D) (hq : Regular (specializing ψ) q)
    (h : ∀ y, d.val y ≠ 0 → C.Fits (pointCharacter (A.val.comp b) y) (plane (q (some y)))) :
    C.Fits φ (plane (q none)) := by
  intro t; rw [mem_plane]
  apply (Module.evalEquiv k D).injective
  apply LinearMap.ext; intro l
  let u (i : ι) := (continued ψ (b (C.coef i))).val * (fun z ↦ l (q z (C.col t i)))
  have hu : (∑ i, u i) ∈ specializing ψ :=
    (specializing ψ).sum_mem (fun i _ ↦ mul_mem (continued ψ _).property (hq _ _))
  have hzero : (∑ i, u i) none = 0 := by
    apply specialize_eq ψ d hd hu (specializing ψ).zero_mem
    intro y hy
    have H := congrArg l ((mem_plane _ _).mp (h y hy t))
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at H
    rw [Finset.sum_apply]; exact H
  change l (q none (∑ i, φ (C.coef i) • C.col t i)) = l 0
  simp only [map_sum, map_smul, smul_eq_mul, ←he, map_zero]
  rw [Finset.sum_apply] at hzero; exact hzero

variable [Module.Finite k M] [Module.Finite k D] [Module.Finite k B]

-- A linear test in quotient minors.
private def linearTest (p : M →ₗ[k] D) (c : Columns k M D → k) : k := ∑ i, c i * detAt p i

private theorem test_specializes (f : R →ₐ[k] (Z → k)) (p q : Z → M →ₗ[k] D)
    (φ : relativeCone f (segre p q) →ₐ[k] k) (i j : Columns k M D)
    (hφ : φ (pairAxis f p q i j) ≠ 0) (u : M →ₗ[k] D)
    (hu : ∀ l, φ (pairAxis f p q l j) = φ (pairAxis f p q i j) * detAt u l)
    (c : Columns k M D → k) (h : ∀ z, linearTest (p z) c = 0) : linearTest u c = 0 := by
  have he : (∑ l, c l • pairAxis f p q l j) = 0 := by
    apply Subtype.ext; funext z
    have hh := congrArg (relativeCone f (segre p q)).val
      (rfl : (∑ l, c l • pairAxis f p q l j) = _)
    change (relativeCone f (segre p q)).val (∑ l, c l • pairAxis f p q l j) z = 0
    rw [map_sum, Finset.sum_apply]
    calc
      _ = z.1 * (linearTest (p z.2) c * detAt (q z.2) j) := by
        rw [linearTest, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        change c l * (z.1 * (detAt (p z.2) l * detAt (q z.2) j)) = _; ring
      _ = _ := by rw [h, zero_mul, mul_zero]
  have H := congrArg φ he
  rw [map_sum, map_zero] at H
  apply (mul_eq_zero.mp (show φ (pairAxis f p q i j) * linearTest u c = 0 from ?_)).resolve_left hφ
  rw [linearTest, Finset.mul_sum, ← H]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul, hu l, mul_left_comm]

-- Simultaneous specialization on a nonzero Segre chart, carrying along equivalence and the two
-- families of equations.
private theorem pair_limit (he : finrank k D = e) (hm : e < finrank k M)
    (C : Conditions k K R M ι) (f : R →ₐ[k] (Z → k)) (p q : Z → M →ₗ[k] D)
    (hp : ∀ z, plane (p z) ∈ SeriesLocus M B e r)
    (hq : ∀ z, plane (q z) ∈ SeriesLocus M B e r)
    (heq : ∀ z, ∃ w : K, w ≠ 0 ∧ (w • (plane (q z))) = plane (p z))
    (hfit : ∀ z, C.Fits (pointCharacter f z) (plane (q z)))
    (χ : R →ₐ[k] k) (φ : relativeCone f (segre p q) →ₐ[k] k)
    (hχ : ∀ b, φ (parameter f (segre p q) b) = χ b)
    (i j : Columns k M D) (hφ : φ (pairAxis f p q i j) ≠ 0) :
    ∃ (u : M →ₗ[k] D) (W : Submodule k K), Function.Surjective u ∧
      W ∈ SeriesLocus M B e r ∧ C.Fits χ W ∧ (∃ w : K, (w • W) = plane u) ∧
      ∀ c, (∀ z, linearTest (p z) c = 0) → linearTest u c = 0 := by
  obtain ⟨u, v, hu, hv, hui, hvj, hue, h⟩ := segre_specialize f p q φ i j hφ
  have pu (z) (hz : (pairAxis f p q i j).val z ≠ 0) : plane (u (some z)) = plane (p z.2) := by
    rw [plane, (h z hz).1.2]; rfl
  have qv (z) (hz : (pairAxis f p q i j).val z ≠ 0) : plane (v (some z)) = plane (q z.2) := by
    rw [plane, (h z hz).2.2]; rfl
  have hU : plane (u none) ∈ SeriesLocus M B e r := by
    apply specialize_series φ hφ he hm u hu _ hui
    exact fun z hz ↦ ⟨(h z hz).1.1, by rw [pu z hz]; exact hp _⟩
  have hV : plane (v none) ∈ SeriesLocus M B e r := by
    apply specialize_series φ hφ he hm v hv _ hvj
    exact fun z hz ↦ ⟨(h z hz).2.1, by rw [qv z hz]; exact hq _⟩
  have equal {U V} (hu : U ∈ SeriesLocus M B e r) (hv : V ∈ SeriesLocus M B e r) :
      finrank k U = finrank k V := Nat.add_right_cancel (hu.1.2.1.trans hv.1.2.1.symm)
  have nonzero {V} (hv : V ∈ SeriesLocus M B e r) : V ≠ ⊥ := by
    intro het; have hd := hv.1.2.1; rw [het, finrank_bot] at hd; omega
  refine ⟨u none, plane (v none), fun x ↦ ⟨_, LinearMap.congr_fun hui x⟩, hV, ?_, ?_,
    test_specializes f p q φ i j hφ _ hue⟩
  · apply specialize_conditions φ hφ C _ χ hχ v hv
    intro z hz; rw [qv z hz]; exact hfit z.2
  · have hh : ∃ w : K, w ≠ 0 ∧ (w • (plane (v none))) = plane (u none) := by
      apply specialize_partner φ hφ v u hv hu _ hvj (equal hV hU) (nonzero hV)
      intro z hz
      rw [pu z hz, qv z hz]
      exact ⟨(h z hz).2.1, nonzero (hq _), equal (hq _) (hp _), heq _⟩
    obtain ⟨w, _, hw⟩ := hh
    exact ⟨w, hw⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover
universe u
variable {k K R Z : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] {M D B : Submodule k K} {e r : ℕ}
  [Module.Finite k M] [Module.Finite k D] [Module.Finite k B]

-- An equation homogeneous of degree one on the cone of series.
private def cutEquation (Y : Set (Submodule k K)) (c : Columns k M D → k) : Plucker Y M D :=
  ∑ i, c i • coordinates Y M D i

private theorem cut_value (Y : Set (Submodule k K)) (c : Columns k M D → k) (t : k)
    (p : QuotientFrames Y M D) : (cutEquation Y c).val (t, p) = t * linearTest p.val c := by
  change (Plucker Y M D).val (∑ i, c i • coordinates Y M D i) (t, p) = _
  rw [map_sum, Finset.sum_apply, linearTest, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (c i) t (detAt p.val i)

variable [IsAlgClosed k] [Algebra.FiniteType k R]

private theorem no_bad_fibre (he : finrank k D = e) (hm : e < finrank k M)
    (C : Conditions k K R M ι) (f : R →ₐ[k] (Z → k)) (p q : Z → M →ₗ[k] D)
    (hp : ∀ z, plane (p z) ∈ SeriesLocus M B e r)
    (hq : ∀ z, plane (q z) ∈ SeriesLocus M B e r)
    (hs : ∀ z, Function.Surjective (p z) ∧ Function.Surjective (q z))
    (heq : ∀ z, ∃ w : K, w ≠ 0 ∧ (w • (plane (q z))) = plane (p z))
    (hfit : ∀ z, C.Fits (pointCharacter f z) (plane (q z)))
    (χ : R →ₐ[k] k) (c : Fin (r + 1) → Columns k M D → k)
    (hc : ∀ z j, linearTest (p z) (c j) = 0)
    (havoid : ∀ u : M →ₗ[k] D, Function.Surjective u → ∀ W ∈ SeriesLocus M B e r,
      C.Fits χ W → (∃ w : K, (w • W) = plane u) → ∃ j, linearTest u (c j) ≠ 0) :
    ∃ d : R, χ d = 1 ∧ ∀ z, f d z = 0 := by
  apply projective_elimination f (segre p q) χ
  · intro z
    obtain ⟨i, hi⟩ := nonzero_minor _ (hs z).1
    obtain ⟨j, hj⟩ := nonzero_minor _ (hs z).2
    exact ⟨(i, j), mul_ne_zero hi hj⟩
  · rintro ψ hψ ⟨i, j⟩
    by_contra h
    obtain ⟨u, W, hsu, hW, hF, hshift, ht⟩ := pair_limit he hm C f p q hp hq heq hfit χ ψ hψ i j h
    obtain ⟨l, hl⟩ := havoid u hsu W hW hF hshift
    exact hl (ht (c l) (fun z ↦ hc z l))

-- The points of the framed, scaled base of the series locus.
abbrev SeriesBase (M B D : Submodule k K) (e r : ℕ) :=
  k × QuotientFrames (SeriesLocus M B e r) M D

-- The `ShortBundle` criterion using a compatible parameter map, finite partner fibres and constant
-- multiplier dimension `r + 1` over an algebraically closed field of characteristic zero.
theorem bound_from_constraints [CharZero k] (he : finrank k D = e) (hm : e < finrank k M)
    (hr : ∀ W ∈ SeriesLocus M B e r, finrank k (M / W) = r + 1)
    (C : Conditions k K R M ι)
    (hfinite : ∀ χ : R →ₐ[k] k, {W | W ∈ SeriesLocus M B e r ∧ C.Fits χ W}.Finite)
    {m : ℕ} (a : Fin (m + 1) → Plucker (SeriesLocus M B e r) M D)
    (ha : ∀ ψ : Plucker (SeriesLocus M B e r) M D →ₐ[k] k,
      (∃ i, ψ (a i) ≠ 0) ↔ ∃ j, ψ (coordinates (SeriesLocus M B e r) M D j) ≠ 0)
    (P : Trivializations a r) (g : R →ₐ[k] P.totalRing)
    (h : ∀ z : Total k (SeriesBase M B D e r) r, (∃ i, (a i).val z.1 ≠ 0) →
      ∃ q : M →ₗ[k] D, Function.Surjective q ∧ plane q ∈ SeriesLocus M B e r ∧
        (∃ w : K, w ≠ 0 ∧ (w • (plane q)) = plane z.1.2.val) ∧
        C.Fits (pointCharacter (P.totalRing.val.comp g) z) (plane q)) :
    ShortBundle (SeriesLocus M B e r) M D r := by
  classical
  let Y := SeriesLocus M B e r
  have : Algebra.FiniteType k (Plucker Y M D) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  refine ⟨m, a, ha, P,
    P.short_of_separates g (fun ψ hh ↦ plucker_character he hm ψ ((ha ψ).mp hh)) ?_⟩
  intro χ
  let S := {W | W ∈ Y ∧ C.Fits χ W}
  have hS (W) (hW : W ∈ S) : W ≤ M ∧ W ≠ ⊥ ∧ finrank k W + finrank k D = finrank k M ∧
      finrank k (M / W) = r + 1 := by
    have hd := hW.1.1.2.1
    refine ⟨hW.1.1.1, ?_, by rwa [he], hr W hW.1⟩
    intro heq; rw [heq, finrank_bot] at hd; omega
  obtain ⟨c, hc⟩ := class_avoidance M D S (hfinite χ) hS
  let b := fun j ↦ cutEquation Y (c j)
  let Bad := {z : Total k (SeriesBase M B D e r) r //
    (∃ i, (a i).val z.1 ≠ 0) ∧ ∀ j, (b j).val z.1 = 0}
  let p (z : Bad) := z.val.1.2.val
  choose q hq hq' heq hfit using fun z : Bad ↦ h z.val z.property.1
  let f : R →ₐ[k] (Bad → k) := AlgHom.pi fun z ↦ pointCharacter (P.totalRing.val.comp g) z.val
  have hzero (z : Bad) (j) : linearTest (p z) (c j) = 0 := by
    let ev := (Pi.evalAlgHom k _ z.val.1).comp (Plucker Y M D).val
    obtain ⟨l, hl⟩ := (ha ev).mp z.property.1
    have ht : z.val.1.1 ≠ 0 := left_ne_zero_of_mul
      (show z.val.1.1 * detAt (p z) l ≠ 0 from hl)
    exact (mul_eq_zero.mp ((cut_value Y (c j) _ _).symm.trans (z.property.2 j))).resolve_left ht
  obtain ⟨d, hd, hd'⟩ := no_bad_fibre he hm C f p q (fun z ↦ z.val.1.2.property.2)
    hq' (fun z ↦ ⟨z.val.1.2.property.1, hq z⟩) heq hfit χ c hzero
    (fun u hu W hW hF hw ↦ hc u hu ⟨W, ⟨hW, hF⟩, hw⟩ (nonzero_minor u hu))
  refine ⟨b, d, hd, fun ψ hψ j ↦ ?_, fun z hz hb ↦ hd' ⟨z, hz, hb⟩⟩
  have hv (i) : ψ (coordinates Y M D i) = 0 := by
    by_contra hn
    obtain ⟨l, hl⟩ := (ha ψ).mpr ⟨i, hn⟩
    exact hl (hψ l)
  unfold b cutEquation
  rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hv, smul_zero]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
