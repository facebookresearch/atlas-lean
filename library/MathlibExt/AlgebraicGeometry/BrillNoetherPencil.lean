/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import MathlibExt.AlgebraicGeometry.BrillNoetherChartHeight
public import MathlibExt.AlgebraicGeometry.BrillNoetherConstraints
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters

open scoped Pointwise

@[expose] public noncomputable section

/-!
# The pencil and its characteristic polynomial

On a smooth proper integral curve over an algebraically closed field, given a point condition and
twists satisfying `Twists`, `pencil_exists` supplies pencil data on the series locus. For
finite-dimensional `M`, `B` and `D` over an algebraically closed field of characteristic zero,
assume `e = dim D < dim M` and constant multiplier dimension `r + 1` into `M`. Then `of_family`
gives `ShortBundle` from `Pencil` and `HasFamily`, using the characteristic polynomial of the
quotient operator on partners whose planes are not contained in `H`.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Cover MvPolynomial
universe u
variable {k Z : Type u} [Field k] {A : Subalgebra k (Z → k)}

-- Gluing local fractions on a principal open of a finite-type algebra over an algebraically closed
-- field when characters there are evaluations.
theorem local_fractions [IsAlgClosed k] [Algebra.FiniteType k A] (d : A)
    (hpoint : ∀ φ : A →ₐ[k] k, φ d ≠ 0 → ∃ z, ∀ x, φ x = x.val z)
    (f : Z → k) (h : ∀ z, d.val z ≠ 0 → ∃ b : A, b.val z ≠ 0 ∧ f ∈ fraction A b) :
    f ∈ fraction A d := by
  let I : Ideal A :=
    { carrier := {a | a.val * f ∈ A}
      zero_mem' := by change (0 : Z → k) * f ∈ A; simp
      add_mem' := by
        intro a b ha hb
        change (a.val + b.val) * f ∈ A
        rw [add_mul]; exact add_mem ha hb
      smul_mem' := by
        intro a b hb
        change a.val * b.val * f ∈ A
        rw [mul_assoc]; exact mul_mem a.property hb }
  have := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hd : d ∈ I.radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) m
    have hφ : RingHom.ker φ = m := heqPoint
    by_contra hn
    rw [← hφ, RingHom.mem_ker] at hn
    obtain ⟨z, hz⟩ := hpoint φ hn
    obtain ⟨b, hb, n, t, ht, he⟩ := h z (by rwa [← hz])
    have hmem : b ^ (n + 1) ∈ I := by
      change (b.val ^ (n + 1)) * f ∈ A
      have hh : (b.val ^ (n + 1)) * f = b.val * t := by
        funext y
        simp only [Pi.mul_apply, Pi.pow_apply, pow_succ', mul_assoc]
        by_cases hy : b.val y = 0
        · rw [hy, zero_mul, zero_mul]
        · rw [he y hy]
      rw [hh]; exact mul_mem b.property ht
    have hx := hle hmem
    rw [←hφ, RingHom.mem_ker, map_pow, hz] at hx
    exact pow_ne_zero _ hb hx
  obtain ⟨m, hm⟩ := hd
  exact ⟨m, _, hm, fun _ _ ↦ rfl⟩

-- Inside a principal open, nonvanishing of a fraction defines another principal open.
theorem subopen (d : A) {u : Z → k} (hu : u ∈ fraction A d) :
    ∃ b : A, (∀ z, b.val z ≠ 0 ↔ d.val z ≠ 0 ∧ u z ≠ 0) ∧
      fraction A d ≤ fraction A b ∧ u⁻¹ ∈ fraction A b := by
  obtain ⟨m, v, hv, he⟩ := hu
  let c : A := ⟨v, hv⟩
  refine ⟨d * c, fun z ↦ ?_, refine_fraction _ _, ?_⟩
  · change d.val z * v z ≠ 0 ↔ _
    by_cases hz : d.val z = 0
    · simp [hz]
    · rw [← he z hz]; simp [hz]
  · refine ⟨1, _, A.pow_mem d.property (m + 1), fun z hz ↦ ?_⟩
    have hd := left_ne_zero_of_mul (show d.val z * v z ≠ 0 from hz)
    have hc := right_ne_zero_of_mul (show d.val z * v z ≠ 0 from hz)
    rw [← he z hd] at hc
    change (d.val z * v z) ^ 1 * (u z)⁻¹ = d.val z ^ (m + 1)
    rw [← he z hd, pow_one, pow_succ', mul_assoc, mul_assoc, mul_inv_cancel₀
      (right_ne_zero_of_mul hc), mul_one]

namespace Cover.Trivializations

variable {ι : Type} [Fintype ι] {r : ℕ} {a : ι → A} (P : Trivializations a r)

-- The affine coordinate ring of the base times a fixed affine fibre.
def productRing (A : Subalgebra k (Z → k)) (r : ℕ) : Subalgebra k (Total k Z r → k) :=
  ((evaluate k Z r).comp (mapAlgHom A.val)).range

-- Base functions pulled to the product ring.
def fromBase (r : ℕ) : A →ₐ[k] productRing A r where
  toFun b := ⟨fun z ↦ b.val z.1, C b, by
    change evaluate k Z r (map A.val.toRingHom (C b)) = _
    rw [map_C]; exact evaluate_C _⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

-- Each coordinate of the fibre is a function on the product.
def fromFibre (A : Subalgebra k (Z → k)) (j : Fin r) : productRing A r :=
  ⟨fun z ↦ z.2 j, X j, by
    change evaluate k Z r (map A.val.toRingHom (X j)) = _
    rw [map_X]; funext z; change eval₂Hom _ _ (X j) = _; simp⟩

-- Realization of product-ring characters above evaluations on the base.
private theorem product_point (d : A) (h : ∀ φ : A →ₐ[k] k, φ d ≠ 0 → ∃ z, ∀ b, φ b = b.val z)
    (φ : productRing A r →ₐ[k] k) (hφ : φ (fromBase r d) ≠ 0) :
    ∃ z, ∀ b, φ b = b.val z := by
  obtain ⟨z, hz⟩ := h (φ.comp (fromBase r)) hφ
  let v := fun j : Fin r ↦ φ (fromFibre A j)
  let U : MvPolynomial (Fin r) A →ₐ[k] productRing A r :=
    ((evaluate k Z r).comp (mapAlgHom A.val)).rangeRestrict
  have he (p : MvPolynomial (Fin r) A) : φ (U p) = (U p).val (z, v) := by
    induction p using MvPolynomial.induction_on with
    | C b =>
      have hc : U (C b) = fromBase r b := by
        apply Subtype.ext
        change evaluate k Z r (map A.val.toRingHom (C b)) = _
        rw [map_C]; exact evaluate_C _
      rw [hc]; exact hz b
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
    | mul_X p i hp =>
      have hx : U (X i) = fromFibre A i := by
        apply Subtype.ext
        change evaluate k Z r (map A.val.toRingHom (X i)) = _
        rw [map_X]; funext t; change eval₂Hom _ _ (X i) = _; simp [fromFibre]
      rw [map_mul, map_mul, hx, Subalgebra.coe_mul, Pi.mul_apply, hp]; rfl
  refine ⟨(z, v), fun b ↦ ?_⟩
  obtain ⟨p, rfl⟩ := ((evaluate k Z r).comp (mapAlgHom A.val)).rangeRestrict_surjective b
  exact he p

-- Finite type after adjoining the affine fibre to a finite-type base.
private theorem product_finite [Algebra.FiniteType k A] (r : ℕ) :
    Algebra.FiniteType k (productRing A r) := by
  have : Algebra.FiniteType k (MvPolynomial (Fin r) A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let f := (evaluate k Z r).comp (mapAlgHom A.val)
  exact Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective

end Cover.Trivializations
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Y T M D : Type u} [Field k] [AddCommGroup D] [Module k D] [Module.Finite k D]
    [AddCommGroup M] [Module k M] [Module.Finite k M] [AddCommGroup T] [Module k T]
    {A : Subalgebra k (Y → k)}

-- Regularity of the characteristic polynomial coefficients of a regular finite-dimensional family.
private theorem Regular.charpoly {F : Y → D →ₗ[k] D} (h : Regular A F) (i : ℕ) :
    (fun y ↦ (F y).charpoly.coeff i) ∈ A := by
  let ev (y : Y) := (Pi.evalRingHom (fun _ : Y ↦ k) y).comp A.val.toRingHom
  have he (y : Y) : h.matrix.map (ev y) =
      LinearMap.toMatrix (Module.finBasis k D) (Module.finBasis k D) (F y) := by
    ext a b; rw [LinearMap.toMatrix_apply]; rfl
  have e : (fun y ↦ (F y).charpoly.coeff i) = (h.matrix.charpoly.coeff i).val := by
    funext y
    change _ = ev y (h.matrix.charpoly.coeff i)
    rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, he, LinearMap.charpoly_toMatrix]
  rw [e]; exact Subtype.property _

private theorem intertwine_charpoly (F G H : D →ₗ[k] D) (hH : Function.Surjective H)
    (h : H ∘ₗ G = F ∘ₗ H) : G.charpoly = F.charpoly := by
  let e := LinearEquiv.ofBijective H ⟨LinearMap.injective_iff_surjective.mpr hH, hH⟩
  have he : e.conj G = F := by
    apply LinearMap.ext
    intro x
    change H (G (e.symm x)) = F x
    exact (LinearMap.congr_fun h _).trans (congrArg F (e.apply_symm_apply x))
  exact (e.charpoly_conj G).symm.trans (congrArg LinearMap.charpoly he)

private theorem complete_quotient (p : M →ₗ[k] D) (s : T →ₗ[k] M)
    (G : M →ₗ[k] M) (h : G.range = p.ker) (hs : Function.Surjective (p ∘ₗ s)) :
    ∃ (r : D →ₗ[k] T) (W : M →ₗ[k] M) (π : M →ₗ[k] D),
      G ∘ₗ W + (s ∘ₗ r) ∘ₗ π = LinearMap.id := by
  obtain ⟨r, hr⟩ := (p ∘ₗ s).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hsur : Function.Surjective (G.coprod (s ∘ₗ r)) := by
    intro x
    have hx : x - s (r (p x)) ∈ G.range := by
      rw [h, LinearMap.mem_ker, map_sub,
        show p (s (r (p x))) = p x from LinearMap.congr_fun hr _, sub_self]
    obtain ⟨t, ht⟩ := hx
    exact ⟨(t, p x), show G t + s (r (p x)) = x by rw [ht, sub_add_cancel]⟩
  obtain ⟨U, hU⟩ := (G.coprod (s ∘ₗ r)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsur)
  exact ⟨r, LinearMap.fst _ _ _ ∘ₗ U, LinearMap.snd _ _ _ ∘ₗ U, hU⟩

private theorem charpoly_near {d : A} (G : Y → M →ₗ[k] M) (hG : Regular (fraction A d) G)
    (s t : T →ₗ[k] M) (p : Y → M →ₗ[k] D) (F : Y → D →ₗ[k] D)
    (h : ∀ y, d.val y ≠ 0 → (G y).range = (p y).ker ∧ Function.Surjective (p y ∘ₗ s) ∧
      F y ∘ₗ (p y ∘ₗ s) = p y ∘ₗ t) (i : ℕ) (x : Y) (hx : d.val x ≠ 0) :
    ∃ b : A, b.val x ≠ 0 ∧ (fun y ↦ (F y).charpoly.coeff i) ∈ fraction A b := by
  let R := fraction A d
  obtain ⟨r, W, π, hπ⟩ := complete_quotient (p x) s (G x) (h x hx).1 (h x hx).2.1
  let L := fun y ↦ G y ∘ₗ W + (s ∘ₗ r) ∘ₗ π
  have hl : Regular R L := (hG.comp (Regular.const _ W)).add (Regular.const _ _)
  obtain ⟨e, H, he, hH, hh⟩ := hl.clear (p := x) hπ
  obtain ⟨b, hb, hle, hinv⟩ := subopen d e.property
  let B := fraction A b
  let J (y : Y) := (e.val y)⁻¹ • (π ∘ₗ H y)
  have hj : Regular B J := by
    intro v l
    have heq : (fun y ↦ l (J y v)) = e.val⁻¹ * (fun y ↦ (l ∘ₗ π) (H y v)) := by
      funext y; simp only [J, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, Pi.mul_apply,
        Pi.inv_apply, smul_eq_mul]
    rw [heq]; exact B.mul_mem hinv (hle (hH v _))
  let V (y : Y) := J y ∘ₗ t ∘ₗ r
  have hV : Regular B V := hj.comp (Regular.const B (t ∘ₗ r))
  refine ⟨b, (hb x).mpr ⟨hx, he.symm ▸ one_ne_zero⟩, restrict_eq b ?_ (hV.charpoly i)⟩
  intro y hy
  obtain ⟨hd, hn⟩ := (hb y).mp hy
  obtain ⟨hr, hs, ht⟩ := h y hd
  let U := p y ∘ₗ s ∘ₗ r
  have hu (v : M) : U (J y v) = p y v := by
    have hz : p y (G y (W (H y v))) = 0 := LinearMap.mem_ker.mp
      (hr.le (LinearMap.mem_range_self _ _))
    have h₁ := congrArg (p y) (LinearMap.congr_fun (hh y) v)
    change p y (G y (W (H y v)) + s (r (π (H y v)))) = p y (e.val y • v) at h₁
    rw [map_add, hz, zero_add, map_smul] at h₁
    change U ((e.val y)⁻¹ • π (H y v)) = p y v
    rw [map_smul, show U (π (H y v)) = _ from h₁, inv_smul_smul₀ hn]
  have hsur : Function.Surjective U := by
    intro z; obtain ⟨v, rfl⟩ := hs z; exact ⟨J y (s v), hu _⟩
  have hint : U ∘ₗ V y = F y ∘ₗ U := by
    apply LinearMap.ext
    intro z
    exact (hu (t (r z))).trans (LinearMap.congr_fun ht (r z)).symm
  rw [intertwine_charpoly _ _ _ hsur hint]

-- Regularity of quotient characteristic coefficients under the generator, intertwining and
-- character hypotheses on the given open, over an algebraically closed field.
private theorem charpoly_regular [IsAlgClosed k] [Algebra.FiniteType k A] (d : A)
    (ha : ∀ φ : A →ₐ[k] k, φ d ≠ 0 → ∃ z, ∀ b, φ b = b.val z)
    (G : Y → M →ₗ[k] M) (hG : Regular (fraction A d) G)
    (s t : T →ₗ[k] M) (p : Y → M →ₗ[k] D) (F : Y → D →ₗ[k] D)
    (h : ∀ y, d.val y ≠ 0 → (G y).range = (p y).ker ∧ Function.Surjective (p y ∘ₗ s) ∧
      F y ∘ₗ (p y ∘ₗ s) = p y ∘ₗ t) (i : ℕ) :
    (fun y ↦ (F y).charpoly.coeff i) ∈ fraction A d :=
  local_fractions d ha _ (charpoly_near G hG s t p F h i)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

open MvPolynomial
universe u
variable {k Z : Type u} [Field k] {A : Subalgebra k (Z → k)}
    {r : ℕ} {ι : Type} [Fintype ι] {a : ι → A}

private theorem fraction_inclusion (d : A) : A ≤ fraction A d :=
  fun _ h ↦ ⟨0, _, h, fun _ _ ↦ by rw [pow_zero, one_mul]⟩

-- Pulling a fraction on the affine product through a coordinate frame gives a polynomial family
-- over the localized coefficient ring.
private theorem polynomial_on_chart (d : A) (F : Axes k Z r) (f : Total k Z r → k)
    (hf : f ∈ fraction (productRing A r) (fromBase r d)) :
    ∃ p ∈ (F.chart (fraction A d)).f.range, ∀ z : Total k Z r, d.val z.1 ≠ 0 →
      evaluate k Z r p z = f (z.1, F.atPoint z.1 z.2) := by
  obtain ⟨n, u, hu, he⟩ := hf
  obtain ⟨q, hq⟩ := hu
  let J := Subalgebra.inclusion (fraction_inclusion d)
  let inv : fraction A d := ⟨(d.val ^ n)⁻¹, n, 1, one_mem _, fun z hz ↦ by simp [hz]⟩
  let p : MvPolynomial (Fin r) (fraction A d) := C inv * map J.toRingHom q
  let U := F.chart (fraction A d)
  refine ⟨U.f p, ⟨p, rfl⟩, fun z hz ↦ ?_⟩
  let y : Total k Z r := (z.1, F.atPoint z.1 z.2)
  let φ := (Pi.evalRingHom (fun _ : Z ↦ k) z.1).comp (fraction A d).val.toRingHom
  have hval : eval₂Hom φ y.2 (map J.toRingHom q) = u y := by
    rw [← hq]
    change eval₂Hom φ y.2 (map J.toRingHom q) =
      eval₂Hom (Pi.evalRingHom _ z.1) y.2 (map A.val.toRingHom q)
    rw [eval₂Hom_map_hom, eval₂Hom_map_hom]; rfl
  change eval₂Hom (Pi.evalRingHom _ z.1) z.2 ((F.chart (fraction A d)).f p) = _
  rw [F.eval_chart]
  change eval₂Hom φ y.2 (C inv * map J.toRingHom q) = f y
  rw [map_mul, eval₂Hom_C, hval, ← he y hz]
  change (d.val z.1 ^ n)⁻¹ * (d.val z.1 ^ n * f y) = f y
  exact inv_mul_cancel_left₀ (pow_ne_zero _ hz) _

private theorem chart_agreement [Infinite k] [CharZero k] (d : A) (F : Axes k Z r)
    (hF : F.LeftFrame) {p q : Family k Z r} (hp : p ∈ (F.chart (fraction A d)).f.range)
    (he : ∀ z : Total k Z r, d.val z.1 ≠ 0 → evaluate k Z r q z = evaluate k Z r p z) :
    q ∈ (F.chart (fraction A d)).f.range := by
  let P := F.chart (fraction A d)
  have eq : C d.val * q = C d.val * p := by
    apply evaluate_injective
    funext z; rw [map_mul, map_mul, evaluate_C, Pi.mul_apply, Pi.mul_apply]
    by_cases h : d.val z.1 = 0
    · simp [h]
    · rw [he z h]
  have hm : C d.val ∈ P.f.range :=
    ⟨C (⟨_, fraction_inclusion d d.property⟩ : fraction A d), P.constants _⟩
  have hmem : C d.val * q ∈ P.f.range := by rw [eq]; exact mul_mem hm hp
  obtain ⟨v, hv⟩ := hmem
  let x : Tuple (Fin r) (Family k Z r) 0 := fun _ ↦ q
  have ht : (C (d.val ^ 1) : Family k Z r) • x ∈ P.forms 0 := by
    rw [pow_one]
    exact P.mem_forms.mpr ⟨fun _ ↦ v, by trivial, funext fun _ ↦ hv⟩
  obtain ⟨w, _, hw⟩ := P.mem_forms.mp (F.saturated hF d x (by trivial) 1 ht)
  exact ⟨w Fin.elim0, congrFun hw Fin.elim0⟩

-- A function in the total algebra which agrees above the cover with one given by compatible
-- fractions in the affine fibre coordinates, in characteristic zero.
private theorem total_function [Infinite k] [CharZero k] (P : Trivializations a r)
    (g : Total k Z r → k)
    (h : ∀ s : Set ι, s.Nonempty → ∃ f ∈ fraction (productRing A r) (fromBase r (denominator a s)),
      ∀ z : Total k Z r, (denominator a s).val z.1 ≠ 0 →
      f (z.1, (P.F s).atPoint z.1 z.2) = g z) :
    ∃ b : P.totalRing, ∀ z : Total k Z r, (∃ i, (a i).val z.1 ≠ 0) → b.val z = g z := by
  classical
  let T := {s : Set ι // s.Nonempty}
  have hex (t : T) : ∃ p ∈ ((P.F t.val).chart (base a t.val)).f.range,
      ∀ z : Total k Z r, (denominator a t.val).val z.1 ≠ 0 → evaluate k Z r p z = g z := by
    obtain ⟨f, hf, hf'⟩ := h t.val t.property
    obtain ⟨p, hp, he⟩ := polynomial_on_chart _ (P.F t.val) _ hf
    exact ⟨p, hp, fun z hz ↦ (he z hz).trans (hf' z hz)⟩
  choose p hp he using hex
  let onBase (z : Z) := ∃ i, (a i).val z ≠ 0
  have good (z : Z) (hz : onBase z) : ∃ t : T, (denominator a t.val).val z ≠ 0 := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨⟨{i}, Set.singleton_nonempty _⟩, ?_⟩
    change (denominator a {i}).val z ≠ 0
    simpa [denominator] using hi
  let active (z : Z) : Option T := if hz : onBase z then some (good z hz).choose else none
  let w (t : T) (z : Z) : k := if active z = some t then 1 else 0
  let q := ∑ t : T, C (w t) * p t
  have hq (z : Total k Z r) (hz : onBase z.1) : evaluate k Z r q z = g z := by
    unfold q; rw [map_sum, Finset.sum_apply]
    let u := (good z.1 hz).choose
    have ht : active z.1 = some u := dite_eq_left hz
    simp only [map_mul, evaluate_C, Pi.mul_apply, w, ht, Option.some.injEq,
      ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact he u z (good z.1 hz).choose_spec
  have hreg : q ∈ P.functions := by
    intro s hs
    apply chart_agreement (denominator a s) (P.F s) (P.left _ hs) (hp ⟨s, hs⟩)
    intro z hz
    have hs' := hs
    obtain ⟨i, hi⟩ := hs'
    obtain ⟨c, hc⟩ := divides (a := a) (Set.singleton_subset_iff.mpr hi)
    have hi' : (denominator a {i}).val z.1 ≠ 0 := by rw [hc] at hz; exact left_ne_zero_of_mul hz
    have hi'' : (a i).val z.1 ≠ 0 := by simpa [denominator] using hi'
    exact (hq z ⟨i, hi''⟩).trans (he ⟨s, hs⟩ z hz).symm
  exact ⟨⟨_, q, hreg, rfl⟩, hq⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- Lattice containment after repeatedly imposing one point condition.
private theorem shorten_pow (P : Condition hf) (m : J) (n : ℕ) :
    space hf (m * P.t ^ n) ≤ space hf m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ←mul_assoc]; exact (space_mono hf (shorten hf _ P)).trans ih

private theorem unit_identity (P : Condition hf) (a m : J) (ha : Below hf a m)
    (h : ¬space hf a ≤ space hf (m * P.t)) :
    ∃ (c : k) (w : ∀ x, O x) (z : K), z ∈ space hf a ∧
      ∀ x, 1 = c • (m.inv.val x * z) + P.t.val.val x * (w x).val := by
  obtain ⟨z, hz, hn⟩ := IsConcreteLE.not_le_iff_exists.mp h
  let b : ∀ x, O x := fun x ↦ ⟨_, (space_mono hf ha hz) x⟩
  have hb : P.ev b ≠ 0 := by
    intro he
    obtain ⟨u, hu⟩ := (P.zero_iff b).mp he
    apply hn; intro x
    have he' : P.t.val.val x * (u x).val = m.inv.val x * z := by
      rw [P.integral]; exact congrArg (fun v ↦ (v x).val) hu
    change (P.t.inv.val x * m.inv.val x) * z ∈ O x
    rw [mul_assoc, ←he', ←mul_assoc, coord_inv, one_mul]; exact (u x).property
  let c := P.ev 1 / P.ev b
  have he : P.ev (1 - c • b) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb, sub_self]
  obtain ⟨w, hw⟩ := (P.zero_iff _).mp he
  refine ⟨c, w, z, hz, fun x ↦ ?_⟩
  have eq : 1 = c • b + P.c * w := by rw [hw, add_sub_cancel]
  rw [P.integral]; exact congrArg (fun v ↦ (v x).val) eq

-- Section-space intersection for a nested pair separated at the marked point.
private theorem separated_inter (P : Condition hf) (a m : J) (ha : Below hf a m)
    (h : ¬space hf a ≤ space hf (m * P.t)) (n : ℕ) :
    space hf a ⊓ space hf (m * P.t ^ n) ≤ space hf (a * P.t ^ n) := by
  obtain ⟨c, w, z, hz, he⟩ := unit_identity hf P a m ha h
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx y
    have h₁ : (P.t ^ n).inv.val y * a.inv.val y * x ∈ O y := ih
      ⟨hx.1, by
        have ht := hx.2
        rw [pow_succ, ←mul_assoc] at ht
        exact space_mono hf (shorten hf _ P) ht⟩ y
    have h₂ : (P.t ^ (n + 1)).inv.val y * m.inv.val y * x ∈ O y := hx.2 y
    change (P.t ^ (n + 1)).inv.val y * a.inv.val y * x ∈ O y
    let u := (P.t ^ (n + 1)).inv.val y * a.inv.val y * x
    have eq : u = c • ((a.inv.val y * z) * ((P.t ^ (n + 1)).inv.val y * m.inv.val y * x)) +
        (w y).val * ((P.t ^ n).inv.val y * a.inv.val y * x) := by
      have ht : (P.t ^ (n + 1)).inv.val y * P.t.val.val y = (P.t ^ n).inv.val y := by
        rw [pow_succ']
        change (P.t ^ n).inv.val y * P.t.inv.val y * P.t.val.val y = _
        rw [mul_assoc, coord_inv, mul_one]
      calc
        u = u * (c • (m.inv.val y * z) + P.t.val.val y * (w y).val) := by rw [← he, mul_one]
        _ = _ := by unfold u; rw [← ht, mul_add, mul_smul_comm]; simp only [Algebra.smul_def]; ring
    change u ∈ O y
    rw [eq]
    exact add_mem ((O y).smul_mem (mul_mem (hz y) h₂) c) (mul_mem (w y).property h₁)

variable [IsProperCurve f] [HasConstantGlobalSections f]

-- Finiteness of the complete subspaces at a prescribed depth containing a fixed nonzero section.
private theorem finite_subseries (pts : ∀ x : Ordinary X, Mark hf x.val) (m : J) (v : K)
    (hv : v ≠ 0) (n : ℕ) :
    {W : Submodule k K | v ∈ W ∧ ∃ a : J, Below hf a m ∧ deg hf a = deg hf m - n ∧
      W = space hf a}.Finite := by
  induction n generalizing m with
  | zero =>
    apply (Set.finite_singleton (space hf m)).subset
    rintro _ ⟨_, a, ha, hd, rfl⟩
    exact space_eq_of_below hf ha (by omega)
  | succ n ih =>
    by_cases hm : v ∈ space hf m
    · let S := {x : Ordinary X | value hf (pts x) m ⟨v, hm⟩ = 0}
      have hS : S.Finite := value_finite hf pts m _ hv
      let T := fun x : Ordinary X ↦ {W : Submodule k K | v ∈ W ∧ ∃ a : J,
        Below hf a (m * (pts x).t) ∧ deg hf a = deg hf (m * (pts x).t) - n ∧ W = space hf a}
      apply (hS.biUnion (fun x _ ↦ (show (T x).Finite from ih _))).subset
      rintro W ⟨hw, a, ha, hd, rfl⟩
      obtain ⟨x, hx⟩ := find_cut hf pts ha (by omega)
      have hx' : x ∈ S := (value_zero hf (pts x) m _).mpr (space_mono hf hx hw)
      exact Set.mem_biUnion hx' ⟨hw, a, hx, by rw [deg_product, deg_t]; omega, rfl⟩
    · apply (Set.finite_empty).subset
      rintro _ ⟨hw, a, ha, _, rfl⟩; exact (hm (space_mono hf ha hw)).elim

-- The degree of a lattice after imposing a point with multiplicity.
omit [HasConstantGlobalSections f] in
private theorem deg_cut_pow (P : Condition hf) (m : J) (n : ℕ) :
    deg hf (m * P.t ^ n) = deg hf m - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, deg_product, deg_t, ih]; omega

-- Spanning by a separated lattice and the point cut under the specified degree bound.
private theorem separated_span [SmoothOfRelativeDimension 1 f] (P : Condition hf) (hg : 0 < genus f)
    (a m : J) (ha : Below hf a m) (h : ¬space hf a ≤ space hf (m * P.t)) (n : ℕ)
    (hd : 2 * (genus f : ℤ) - 2 < deg hf a - n) :
    space hf a ⊔ space hf (m * P.t ^ n) = space hf m := by
  have := finite_space hf m
  have := finite_space hf a
  have := finite_space hf (m * P.t ^ n)
  have := finite_space hf (a * P.t ^ n)
  apply Submodule.eq_of_le_of_finrank_le (sup_le (space_mono hf ha) (shorten_pow hf P m n))
  have hm := deg_mono hf ha
  have h₁ := high hf P hg a (by omega)
  have h₂ := high hf P hg m (by omega)
  have h₃ := high hf P hg (a * P.t ^ n) (by rw [deg_cut_pow]; omega)
  have h₄ := high hf P hg (m * P.t ^ n) (by rw [deg_cut_pow]; omega)
  rw [deg_cut_pow] at h₃ h₄
  have hi := Submodule.finrank_mono (separated_inter hf P a m ha h n)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (space hf a) (space hf (m * P.t ^ n))
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {M H B D : Submodule k K} {e r : ℕ}

-- Pencil data with a chain of sections, finiteness through nonzero sections and conditions for
-- descent to the quotient.
structure Pencil (M B H : Submodule k K) (e r : ℕ) where
  T : Type u
  [add : AddCommGroup T]
  [scalar : Module k T]
  s : T →ₗ[k] M
  t : T →ₗ[k] M
  v : Fin (e + 1) → M
  step : ∀ i : Fin e, ∃ x, s x = v i.castSucc ∧ t x = v i.succ
  independent : ∀ c : Fin (e + 1) → k, c (Fin.last e) = 1 → ∑ i, c i • v i ≠ 0
  finite : ∀ x : M, x ≠ 0 → {W | W ∈ SeriesLocus M B e r ∧ x.val ∈ W}.Finite
  span : ∀ W ∈ SeriesLocus M B e r, ¬W ≤ H → ∀ x : M, ∃ y, (x - s y).val ∈ W
  preserve : ∀ W ∈ SeriesLocus M B e r, ¬W ≤ H → ∀ x, (s x).val ∈ W → (t x).val ∈ W

attribute [instance] Pencil.add Pencil.scalar

namespace Pencil

variable (P : Pencil M B H e r)

-- The coefficients of the universal monic polynomial as affine functions.
private def coeffs (k : Type u) [Field k] (e : ℕ) (i : Fin (e + 1)) : MvPolynomial (Fin e) k :=
  if h : i.val < e then MvPolynomial.X ⟨i.val, h⟩ else 1

-- The linear constraint on a partner associated to a monic polynomial.
private def equations : Conditions k K (MvPolynomial (Fin e) k) M (Fin (e + 1)) where
  T := PUnit
  coef := coeffs k e
  col _ := P.v

-- Finiteness of the pencil constraint fibre at a coefficient character.
private theorem fits_finite (χ : MvPolynomial (Fin e) k →ₐ[k] k) :
    {W | W ∈ SeriesLocus M B e r ∧ P.equations.Fits χ W}.Finite := by
  let c := fun i ↦ χ (coeffs k e i)
  have hc : c (Fin.last e) = 1 := by simp [c, coeffs]
  exact (P.finite _ (P.independent c hc)).subset (fun _ hw ↦ ⟨hw.1, hw.2 PUnit.unit⟩)

-- The quotient endomorphism for a surjective quotient in the pencil locus avoiding `H`.
private theorem operator (q : M →ₗ[k] D) (hq : Function.Surjective q)
    (hw : plane q ∈ SeriesLocus M B e r) (hh : ¬plane q ≤ H) :
    Function.Surjective (q ∘ₗ P.s) ∧ ∃ F : D →ₗ[k] D, F ∘ₗ (q ∘ₗ P.s) = q ∘ₗ P.t := by
  have hs : Function.Surjective (q ∘ₗ P.s) := by
    intro y; obtain ⟨x, rfl⟩ := hq y
    obtain ⟨z, hz⟩ := P.span _ hw hh x
    rw [mem_plane, map_sub, sub_eq_zero] at hz
    exact ⟨z, hz.symm⟩
  obtain ⟨L, hL⟩ := (q ∘ₗ P.s).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨hs, (q ∘ₗ P.t) ∘ₗ L, LinearMap.ext fun x ↦ ?_⟩
  have he : (P.s (L (q (P.s x)) - x)).val ∈ plane q := by
    rw [mem_plane, map_sub, map_sub, show q (P.s (L (q (P.s x)))) = _ from LinearMap.congr_fun hL _,
      LinearMap.id_apply, sub_self]
  have h := P.preserve _ hw hh _ he
  rw [mem_plane, map_sub, map_sub, sub_eq_zero] at h
  exact h

variable [Module.Finite k D]

-- Cayley–Hamilton puts the section prescribed by the characteristic polynomial in the partner
-- plane.
private theorem fits (hd : finrank k D = e) (q : M →ₗ[k] D) (F : D →ₗ[k] D)
    (hF : F ∘ₗ (q ∘ₗ P.s) = q ∘ₗ P.t) (χ : MvPolynomial (Fin e) k →ₐ[k] k)
    (hc : ∀ i : Fin e, χ (MvPolynomial.X i) = F.charpoly.coeff i.val) :
    P.equations.Fits χ (plane q) := by
  have hdeg : F.charpoly.natDegree = e := by rw [LinearMap.charpoly_natDegree, hd]
  have he (i : Fin (e + 1)) : χ (coeffs k e i) = F.charpoly.coeff i.val := by
    obtain ⟨i, rfl⟩|rfl := i.eq_castSucc_or_eq_last
    · simp [coeffs, i.isLt, hc]
    · have htop := F.charpoly_monic.coeff_natDegree
      rw [hdeg] at htop
      simp [coeffs, htop]
  have hv (i : Fin (e + 1)) : q (P.v i) = (F ^ i.val) (q (P.v 0)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      obtain ⟨x, hx, hy⟩ := P.step i
      have hh := LinearMap.congr_fun hF x
      change F (q (P.s x)) = q (P.t x) at hh
      rw [hx, hy, ih] at hh
      rw [Fin.val_succ, pow_succ', mul_apply_eq_comp]; exact hh.symm
  intro _
  rw [mem_plane, map_sum]
  change ∑ i, q (χ (coeffs k e i) • P.v i) = 0
  have h := F.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, hdeg, ← Fin.sum_univ_eq_sum_range] at h
  have heq := LinearMap.congr_fun h (q (P.v 0))
  rw [LinearMap.sum_apply] at heq
  refine Eq.trans (Finset.sum_congr rfl ?_) heq
  intro i _; rw [he, map_smul, hv i]; rfl

end Pencil
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

private theorem transcendent {F : Type u} [Field F] [Algebra k F] (V : Submodule k F)
    (h : 1 < finrank k V) : ∃ z ∈ V, Transcendental k z := by
  by_contra! hn
  have hle : V ≤ (Algebra.linearMap k F).range := by
    intro z hz
    have ha : IsAlgebraic k z := not_not.mp (hn z hz)
    have := Algebra.finite_adjoin_simple_of_isIntegral ha.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := Algebra.adjoin k ({z} : Set F))).2 ⟨z, Algebra.self_mem_adjoin_singleton k z⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hdim := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)
  rw [finrank_self] at hdim; exact h.not_ge hdim

omit [IsAlgClosed k] in
private theorem powers_independent {F : Type u} [Field F] [Algebra k F]
    (z v : F) (hz : Transcendental k z) (hv : v ≠ 0) {e : ℕ}
    (c : Fin (e + 1) → k) (hc : c (Fin.last e) = 1) :
    ∑ i, c i • (z ^ i.val * v) ≠ 0 := by
  let p := ∑ i : Fin (e + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun q : Polynomial k ↦ q.coeff e) h
    simp only [p, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hh
    rw [Finset.sum_eq_single (Fin.last e)] at hh
    · simp [hc] at hh
    · intro i _ hi
      exact ite_eq_right fun h ↦ hi (Fin.ext h.symm)
    · simp
  have hne : Polynomial.aeval z p ≠ 0 := fun he ↦ hz ⟨p, hp, he⟩
  have he : Polynomial.aeval z p * v = ∑ i, c i • (z ^ i.val * v) := by
    simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Finset.sum_mul, Algebra.smul_def, mul_assoc]
  rw [← he]; exact mul_ne_zero hne hv

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  [IsProperCurve f] [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

omit [IsAlgClosed k] [IsProperCurve f] [HasConstantGlobalSections f]
  [SmoothOfRelativeDimension 1 f] in
private theorem divided_mul (m d : J) {z v : K} (hz : z ∈ space hf d⁻¹)
    (hv : v ∈ space hf (m * d)) : z * v ∈ space hf m := by
  have := space_mul hf hz hv
  rwa [mul_left_comm, inv_mul_cancel, mul_one] at this

omit [IsAlgClosed k] [IsProperCurve f] [HasConstantGlobalSections f]
  [SmoothOfRelativeDimension 1 f] in
private theorem successive (m d : J) {z v : K} (hz : z ∈ space hf d⁻¹)
    (e : ℕ) (hv : v ∈ space hf (m * d ^ e)) (i : ℕ) (hi : i ≤ e) :
    z ^ i * v ∈ space hf (m * d ^ (e - i)) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have h := ih (by omega)
    rw [show e - i = (e - (i + 1)) + 1 by omega, pow_succ, ←mul_assoc] at h
    rw [pow_succ', mul_assoc]
    exact divided_mul hf _ _ hz h

-- Pencil data from twists satisfying `Twists` on a smooth proper integral curve over an
-- algebraically closed field.
theorem pencil_exists (P : Condition hf) (e r : ℕ) (m b c : J) (h : Twists hf e m b c) :
    Nonempty (Pencil (space hf m) (space hf b) (space hf (m * P.t)) e r) := by
  classical
  let N := 2 * genus f
  let d := P.t ^ N
  let M := space hf m
  let T := space hf (m * d)
  have hg := h.genus_pos
  have hd : deg hf d⁻¹ = (N : ℤ) := by
    have ht : ((isAdelic_localRings hf).degree P.t).toAdd = -1 := deg_t hf P
    simp [deg, d, ht]
  have hz' := high hf P hg d⁻¹ (by rw [hd]; unfold N; omega)
  obtain ⟨z, hz, htr⟩ := transcendent (space hf d⁻¹) (by rw [hd] at hz'; unfold N at *; omega)
  have hm : 2 * (genus f : ℤ) ≤ deg hf (m * d ^ e) := by
    unfold d; rw [← pow_mul, deg_cut_pow]
    have := h.pencil_bound; unfold N; omega
  have hv' := high hf P hg (m * d ^ e) (by omega)
  have := finite_space hf (m * d ^ e)
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := space hf (m * d ^ e))).mp
    (by omega)
  have hs (i : Fin (e + 1)) : z ^ i.val * v.val ∈ M := by
    have ht := successive hf m d hz e v.property i.val (by omega)
    unfold d at ht; rw [← pow_mul] at ht
    exact shorten_pow hf P m _ ht
  let s : T →ₗ[k] M := Submodule.inclusion (shorten_pow hf P m N)
  let t := (LinearMap.mulLeft k z ∘ₗ T.subtype).codRestrict M
    (fun y ↦ divided_mul hf m d hz y.property)
  let w := fun i ↦ (⟨_, hs i⟩ : M)
  refine ⟨⟨T, s, t, w, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have ht := successive hf m d hz e v.property i.val (by omega)
    have ht' : z ^ i.val * v.val ∈ T := by
      rw [show e - i.val = 1 + (e - i.val - 1) by omega, pow_add, pow_one, ←mul_assoc] at ht
      unfold d at ht; rw [←pow_mul] at ht
      exact shorten_pow hf P _ _ ht
    exact ⟨⟨_, ht'⟩, rfl, Subtype.ext (show z * (z ^ i.val * v.val) = z ^ (i.val + 1) * v.val by
      rw [pow_succ', mul_assoc])⟩
  · intro u hu hzero
    apply powers_independent z v.val htr (fun hv' ↦ hv (Subtype.ext hv')) u hu
    have hh := congrArg M.subtype hzero
    rw [map_sum, map_zero] at hh
    simp only [map_smul] at hh
    exact hh
  · intro x hx
    let pts := fun y : Ordinary X ↦ (mark_exists hf y.val y.property).some
    apply (finite_subseries hf pts m x.val (fun he ↦ hx (Subtype.ext he)) e).subset
    exact fun W hW ↦ ⟨hW.2, (divisor_form hf P h W).mp hW.1.1⟩
  · intro W hW hH x
    obtain ⟨a, ha, hdeg, rfl⟩ := (divisor_form hf P h W).mp hW.1
    have ht := h.very_positive
    have he := separated_span hf P hg a m ha hH N (by unfold N; omega)
    obtain ⟨u, hu, y, hy, heq⟩ := Submodule.mem_sup.mp (he.symm ▸ x.property :
      x.val ∈ space hf a ⊔ space hf (m * P.t ^ N))
    refine ⟨⟨y, hy⟩, ?_⟩
    change x.val - y ∈ space hf a
    rw [←heq, add_sub_cancel_right]; exact hu
  · intro W hW hH x hx
    obtain ⟨a, ha, _, rfl⟩ := (divisor_form hf P h W).mp hW.1
    exact divided_mul hf a d hz (separated_inter hf P a m ha hH N ⟨hx, x.property⟩)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module Cover Cover.Trivializations
universe u
variable {k Z : Type u} [Field k] {ι : Type} [Fintype ι] {A : Subalgebra k (Z → k)}
    {a : ι → A} {r e : ℕ} {K : Type u} [Field K] [Algebra k K]
    {M D B H : Submodule k K} [Module.Finite k M] [Module.Finite k D]

-- A family of quotient maps admitting regular generators of the kernels on every affine-bundle
-- chart.
structure MovingQuotients (P : Trivializations a r) (M D : Submodule k K)
    [Module.Finite k M] where
  q : Total k Z r → M →ₗ[k] D
  onto : ∀ z, Function.Surjective (q z)
  generators : ∀ s : Set ι, s.Nonempty →
    ∃ G : Total k Z r → M →ₗ[k] M,
      Regular (fraction (productRing A r) (fromBase r (denominator a s))) G ∧
      ∀ z : Total k Z r, (denominator a s).val z.1 ≠ 0 →
        (G (z.1, (P.F s).atPoint z.1 z.2)).range = (q z).ker

namespace MovingQuotients

variable {P : Trivializations a r} (Q : MovingQuotients P M D)

private theorem den_nonzero (s : Set ι) (hs : s.Nonempty) (χ : A →ₐ[k] k)
    (hχ : χ (denominator a s) ≠ 0) : ∃ i, χ (a i) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hs
  unfold denominator at hχ
  rw [map_prod] at hχ
  exact ⟨i, (Finset.prod_ne_zero_iff.mp hχ) _ (Set.mem_toFinset.mpr hi)⟩

-- The global polynomial parameter map satisfying the partner constraints under the quotient,
-- character and pencil hypotheses, over an algebraically closed field of characteristic zero.
private theorem global_coeff [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    (hd : finrank k D = e)
    (ha : ∀ χ : A →ₐ[k] k, (∃ i, χ (a i) ≠ 0) → ∃ z, ∀ b, χ b = b.val z)
    (L : Pencil M B H e r)
    (h : ∀ z, plane (Q.q z) ∈ SeriesLocus M B e r ∧ ¬plane (Q.q z) ≤ H) :
    ∃ g : MvPolynomial (Fin e) k →ₐ[k] P.totalRing,
      ∀ z, (∃ i, (a i).val z.1 ≠ 0) →
        L.equations.Fits (pointCharacter (P.totalRing.val.comp g) z) (plane (Q.q z)) := by
  have hs (z) := L.operator _ (Q.onto z) (h z).1 (h z).2
  choose F hF using fun z ↦ (hs z).2
  have hx (i : Fin e) : ∃ b : P.totalRing, ∀ z : Total k Z r, (∃ i, (a i).val z.1 ≠ 0) →
      b.val z = (F z).charpoly.coeff i.val := by
    apply P.total_function
    intro s hne
    let d := denominator a s
    obtain ⟨G, hG, hG'⟩ := Q.generators s hne
    obtain ⟨J, hJ⟩ := P.left s hne
    obtain ⟨J', hJ'⟩ := P.right s hne
    have hr (z v) : (P.F s).atPoint z (J.atPoint z v) = v := by
      have eq : J.atPoint z v = J'.atPoint z v := by
        rw [← hJ z (J'.atPoint z v), hJ' z v]
      rw [eq, hJ']
    let inv : Total k Z r → Total k Z r := fun z ↦ (z.1, J.atPoint z.1 z.2)
    have : Algebra.FiniteType k (productRing A r) := product_finite r
    have hect (y : Total k Z r) (hy : (fromBase r d).val y ≠ 0) :
        (G y).range = (Q.q (inv y)).ker ∧ Function.Surjective (Q.q (inv y) ∘ₗ L.s) ∧
          F (inv y) ∘ₗ (Q.q (inv y) ∘ₗ L.s) = Q.q (inv y) ∘ₗ L.t := by
      refine ⟨?_, (hs _).1, hF _⟩
      have hh := hG' (inv y) hy
      simpa only [inv, hr, Prod.mk.eta] using hh
    have hc := charpoly_regular (fromBase r d)
      (product_point d (fun χ hχ ↦ ha χ (den_nonzero s hne χ hχ))) G hG L.s L.t
      (Q.q ∘ inv) (F ∘ inv) hect i.val
    exact ⟨_, hc, fun z _ ↦ by simp only [Function.comp_apply, inv, hJ, Prod.mk.eta]⟩
  choose g hg using hx
  refine ⟨MvPolynomial.aeval g, fun z hz ↦ L.fits hd _ (F z) (hF z) _ ?_⟩
  intro i
  change (MvPolynomial.aeval g (MvPolynomial.X i)).val z = _
  rw [MvPolynomial.aeval_X, hg i z hz]

end MovingQuotients

-- The concrete bundle data needed on the series locus: a cover and compatible affine
-- coordinates, together with equivalent moving quotients whose planes are not contained in `H`.
def HasFamily (M B H D : Submodule k K) [Module.Finite k M] [Module.Finite k D] (e r : ℕ) : Prop :=
  ∃ (m : ℕ) (a : Fin (m + 1) → Plucker (SeriesLocus M B e r) M D),
    (∀ ψ : Plucker (SeriesLocus M B e r) M D →ₐ[k] k,
      (∃ i, ψ (a i) ≠ 0) ↔ ∃ j, ψ (coordinates (SeriesLocus M B e r) M D j) ≠ 0) ∧
    ∃ (P : Trivializations a r) (Q : MovingQuotients P M D),
      ∀ z, plane (Q.q z) ∈ SeriesLocus M B e r ∧ ¬plane (Q.q z) ≤ H ∧
      ∃ w : K, w ≠ 0 ∧ (w • (plane (Q.q z))) = plane z.1.2.val

-- The `ShortBundle` criterion from `HasFamily` and `Pencil` with the indicated dimension and
-- multiplier hypotheses over an algebraically closed field of characteristic zero.
theorem of_family [Module.Finite k B] [IsAlgClosed k] [CharZero k] (hd : finrank k D = e)
    (hm : e < finrank k M) (hr : ∀ V ∈ SeriesLocus M B e r, finrank k (M / V) = r + 1)
    (L : Pencil M B H e r) (h : HasFamily M B H D e r) :
      ShortBundle (SeriesLocus M B e r) M D r := by
  obtain ⟨m, a, ha, P, Q, hQ⟩ := h
  have : Algebra.FiniteType k (Plucker (SeriesLocus M B e r) M D) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨g, hg⟩ := Q.global_coeff hd (fun χ hχ ↦ plucker_character hd hm χ ((ha χ).mp hχ))
    L (fun z ↦ ⟨(hQ z).1, (hQ z).2.1⟩)
  exact bound_from_constraints hd hm hr L.equations L.fits_finite a ha P g
    (fun z hz ↦ ⟨Q.q z, Q.onto z, (hQ z).1, (hQ z).2.2, hg z hz⟩)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
