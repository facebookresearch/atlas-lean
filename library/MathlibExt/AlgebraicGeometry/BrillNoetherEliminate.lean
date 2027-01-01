/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import MathlibExt.AlgebraicGeometry.BrillNoetherLower
public import MathlibExt.AlgebraicGeometry.BrillNoetherTotal
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters

noncomputable section

/-!
# Elimination over an affine parameter space

For a finite family of principal opens with compatible affine frames over an algebraically closed
field of characteristic zero, `short_of_separates` gives the local radical condition `Short` from
`Separates`. It assumes finite-type base and parameter algebras and realization of base characters
on the union of the opens. Over an algebraically closed field, `projective_elimination` separates
a parameter character from the image of a family with finitely many homogeneous coordinates,
nonzero as a tuple at each point, under the stated empty-fibre hypothesis for the relative cone
and finite-type hypothesis on the parameter algebra.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u
variable {k Z B R : Type u} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] {ι : Type}

-- Radical membership from a character test for a finite-type algebra over an algebraically closed
-- field.
private theorem radical_character [IsAlgClosed k] [Algebra.FiniteType k B] (d g : B) (b : ι → B)
    (h : ∀ φ : B →ₐ[k] k, φ d ≠ 0 → (∀ j, φ (b j) = 0) → φ g = 0) :
    d * g ∈ (Ideal.span (Set.range b)).radical := by
  have := isJacobsonRing_of_finiteType (A := k) (B := B)
  rw [Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro I ⟨hle, hI⟩
  obtain ⟨φ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) I
  have hφ : RingHom.ker φ = I := heqPoint
  rw [← hφ, RingHom.mem_ker, map_mul]
  by_cases hd : φ d = 0
  · rw [hd, zero_mul]
  · refine mul_eq_zero.mpr (Or.inr (h φ hd (fun j ↦ ?_)))
    change b j ∈ RingHom.ker φ
    rw [hφ]; exact hle (Ideal.subset_span (Set.mem_range_self j))

-- Radical membership after clearing denominators under the specified map from a finite-type algebra
-- over an algebraically closed field.
private theorem clear_radical [IsAlgClosed k] [Algebra.FiniteType k B] (A : Subalgebra k (Z → k))
    (u : B →ₐ[k] A) (t : B) (d : A) (ht : u t = d)
    (hu : ∀ a : A, ∃ n : ℕ, ∃ y : B, u y = d ^ n * a)
    (hpoint : ∀ φ : B →ₐ[k] k, φ t ≠ 0 → ∃ z, ∀ x, φ x = (u x).val z)
    (g : A) (b : ι → A) (h : ∀ z, d.val z ≠ 0 → (∀ i, (b i).val z = 0) → g.val z = 0) :
    d * g ∈ (Ideal.span (Set.range b)).radical := by
  classical
  choose n p hp using fun j ↦ (show ∃ n : ℕ, ∃ x, u x = d ^ n * b j from hu (b j))
  obtain ⟨m, q, hq⟩ : ∃ n : ℕ, ∃ x, u x = d ^ n * g := hu g
  have he : t * q ∈ (Ideal.span (Set.range p)).radical := by
    apply radical_character (k := k)
    intro φ hd hb
    obtain ⟨z, hz⟩ := hpoint φ hd
    rw [hz, ht] at hd
    have hb' (i : ι) : (b i).val z = 0 := by
      have hh := hb i
      rw [hz, hp, Subalgebra.coe_mul, Subalgebra.coe_pow, Pi.mul_apply, Pi.pow_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hd)
    rw [hz, hq, Subalgebra.coe_mul, Pi.mul_apply, h z hd hb', mul_zero]
  let I := Ideal.span (Set.range b)
  have hl : Ideal.span (Set.range p) ≤ I.comap u.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change u (p i) ∈ I
    rw [hp]; exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  have hh : u (t * q) ∈ I.radical := by
    obtain ⟨s, hs⟩ := he
    exact ⟨s, by rw [← map_pow]; exact hl hs⟩
  rw [map_mul, ht, hq, ←mul_assoc, ←pow_succ'] at hh
  have he' : (d * g) ^ (m + 1) ∈ I.radical := by
    rw [mul_pow, pow_succ' g, ←mul_assoc]
    exact I.radical.mul_mem_right _ hh
  have : d * g ∈ I.radical.radical := ⟨m + 1, he'⟩
  rwa [Ideal.radical_idem] at this

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

universe u
variable {k Z : Type u} [Field k] {r : ℕ} {ι : Type} [Fintype ι]
  {A : Subalgebra k (Z → k)} {a : ι → A} (P : Trivializations a r)
open MvPolynomial

-- Pullback from the base to global functions on the affine bundle.
private def pullBase : A →ₐ[k] P.totalRing where
  toFun := P.lift
  map_one' := Subtype.ext (by rw [show (P.lift 1).val = _ from evaluate_C _]; rfl)
  map_zero' := Subtype.ext (by rw [show (P.lift 0).val = _ from evaluate_C _]; rfl)
  map_add' b c := by
    apply Subtype.ext
    change evaluate k Z r (C (b.val + c.val)) = evaluate k Z r (C b.val) + evaluate k Z r (C c.val)
    rw [map_add, map_add]
  map_mul' b c := by
    apply Subtype.ext
    change evaluate k Z r (C (b.val * c.val)) = evaluate k Z r (C b.val) * evaluate k Z r (C c.val)
    rw [map_mul, map_mul]
  commutes' c := Subtype.ext (evaluate_C _)

-- Evaluation of a function pulled back from the base.
private theorem pullBase_apply (b : A) (z : Total k Z r) : (P.pullBase b).val z = b.val z.1 :=
  congrFun (evaluate_C b.val) z

-- Evaluating fibre variables and restricting all coefficients by pullback.
private def polynomialMap (w : Fin r → P.totalRing) : MvPolynomial (Fin r) A →ₐ[k] P.totalRing :=
  ((aeval (R := P.totalRing) w).restrictScalars k).comp (mapAlgHom P.pullBase)

private theorem polynomialMap_C (w : Fin r → P.totalRing) (b : A) :
    P.polynomialMap w (C b) = P.pullBase b := by
  change aeval (R := P.totalRing) w (map P.pullBase.toRingHom (C b)) = _
  rw [map_C, aeval_C]; rfl

private theorem polynomialMap_X (w : Fin r → P.totalRing) (j : Fin r) :
    P.polynomialMap w (X j) = w j := by
  change aeval (R := P.totalRing) w (map P.pullBase.toRingHom (X j)) = _
  rw [map_X, aeval_X]

-- Each coordinate on a nonempty affine fibre chart extends after multiplication by a power of the
-- chart equation, in characteristic zero.
private theorem scaled [Infinite k] [CharZero k] (s : Set ι) (hs : s.Nonempty) (j : Fin r) :
    ∃ (m : ℕ) (b : P.totalRing), ∀ z : Total k Z r,
      b.val z = (denominator a s).val z.1 ^ m * (P.F s).atPoint z.1 z.2 j := by
  let Q := (P.F s).chart (base a s)
  let p := Q.f (X j)
  have hp : (fun _ : Fin 0 → Fin r ↦ p) ∈ P.regular 0 s :=
    Q.mem_forms.mpr ⟨fun _ ↦ X j, by trivial, rfl⟩
  obtain ⟨m, hm⟩ := P.global_clear s hs hp
  let q : Family k Z r := C ((denominator a s).val ^ m) * p
  have hq : q ∈ P.functions := by
    intro t ht
    obtain ⟨f, _, he⟩ := (Change.mem_forms _).mp (hm t ht)
    exact ⟨f Fin.elim0, congrFun he Fin.elim0⟩
  refine ⟨m, ⟨_, q, hq, rfl⟩, fun z ↦ ?_⟩
  change evaluate k Z r (C _ * p) z = _
  rw [map_mul, evaluate_C, Pi.mul_apply, Pi.pow_apply]
  congr 1
  change eval₂Hom (Pi.evalRingHom _ z.1) z.2 (((P.F s).chart (base a s)).f (X j)) = _
  rw [Axes.eval_chart]; simp

variable (s : Set ι) (w : Fin r → P.totalRing) (N : Fin r → ℕ)
  (hw : ∀ i, ∀ z : Total k Z r, (w i).val z =
    (denominator a s).val z.1 ^ N i * (P.F s).atPoint z.1 z.2 i)

include hw in
private theorem clear_polynomialMap
    (p : MvPolynomial (Fin r) (base a s)) :
    ∃ m : ℕ, ∃ q, ∀ z : Total k Z r, (denominator a s).val z.1 ≠ 0 →
      (P.polynomialMap w q).val z = (denominator a s).val z.1 ^ m *
        evaluate k Z r (((P.F s).chart (base a s)).f p) z := by
  let d := denominator a s
  let F := (P.F s).chart (base a s)
  let U := P.polynomialMap w
  have hd (z : Total k Z r) : (U (C d)).val z = d.val z.1 := by
    unfold U; rw [P.polynomialMap_C, P.pullBase_apply]
  induction p using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨m, t, ht, he⟩ := b.property
    refine ⟨m, C (⟨t, ht⟩ : A), fun z hz ↦ ?_⟩
    rw [P.polynomialMap_C, P.pullBase_apply, Change.constants, evaluate_C]
    exact (he z.1 hz).symm
  | add p q hp hq =>
    obtain ⟨l, b, hb⟩ := hp
    obtain ⟨m, c, hc⟩ := hq
    refine ⟨l + m, C d ^ m * b + C d ^ l * c, fun z hz ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_pow, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hb z hz, hc z hz,
      polynomialMap_C, pullBase_apply, d, pow_add]; ring
  | mul_X p j hp =>
    obtain ⟨m, b, hb⟩ := hp
    refine ⟨m + N j, b * X j, fun z hz ↦ ?_⟩
    have he : evaluate k Z r (F.f (X j)) z = (P.F s).atPoint z.1 z.2 j := by
      change eval₂Hom (Pi.evalRingHom _ z.1) z.2 (((P.F s).chart (base a s)).f (X j)) = _
      rw [Axes.eval_chart]; simp
    simp only [map_mul, Subalgebra.coe_mul, Pi.mul_apply, polynomialMap_X, hb z hz, hw, pow_add]
    rw [he]; ring

include hw in
private theorem clearedMap (hs : s.Nonempty) (x : P.totalRing) :
    ∃ n : ℕ, (P.pullBase (denominator a s)) ^ n * x ∈ (P.polynomialMap w).range := by
  obtain ⟨q, hq, hx⟩ := x.property
  obtain ⟨p, hp⟩ := hq s hs
  obtain ⟨m, b, hb⟩ := P.clear_polynomialMap s w N hw p
  refine ⟨m + 1, C (denominator a s) * b, ?_⟩
  apply Subtype.ext; funext z
  change (P.polynomialMap w (_ * b)).val z = _
  simp only [map_mul, polynomialMap_C, Subalgebra.coe_mul, Subalgebra.coe_pow,
    Pi.mul_apply, Pi.pow_apply, pullBase_apply, pow_succ']
  by_cases hz : (denominator a s).val z.1 = 0
  · simp [hz]
  · change ((P.F s).chart (base a s)).f p = q at hp
    change evaluate k Z r q = x.val at hx
    rw [hb z hz, hp, hx, mul_assoc]

include hw in
private theorem characters (hs : s.Nonempty)
    (hA : ∀ φ : A →ₐ[k] k, φ (denominator a s) ≠ 0 → ∃ z, ∀ b, φ b = b.val z)
    (φ : MvPolynomial (Fin r) A →ₐ[k] k) (hφ : φ (C (denominator a s)) ≠ 0) :
    ∃ z, ∀ x, φ x = (P.polynomialMap w x).val z := by
  let χ := φ.comp (IsScalarTower.toAlgHom k A (MvPolynomial (Fin r) A))
  obtain ⟨z, hz⟩ := hA χ hφ
  have hd : (denominator a s).val z ≠ 0 := by rw [← hz]; exact hφ
  obtain ⟨G, hG⟩ := P.right s hs
  let v (j : Fin r) := φ (X j) / ((denominator a s).val z ^ N j)
  let t : Total k Z r := (z, G.atPoint z v)
  refine ⟨t, fun x ↦ ?_⟩
  induction x using MvPolynomial.induction_on with
  | C c => rw [P.polynomialMap_C, P.pullBase_apply]; exact hz c
  | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, Pi.mul_apply, hp, P.polynomialMap_X, hw]
    change _ = _ * ((denominator a s).val z ^ N i * (P.F s).atPoint z (G.atPoint z v) i)
    rw [hG, show v i = _ from rfl, mul_div_cancel₀ _ (pow_ne_zero _ hd)]

private theorem via_polynomials {Z' : Type u} {S : Subalgebra k (Z' → k)}
    [IsAlgClosed k] [Algebra.FiniteType k A] (u : MvPolynomial (Fin r) A →ₐ[k] S)
    (e : A) (d : S) (he : u (C e) = d)
    (hu : ∀ x : S, ∃ n : ℕ, ∃ y : MvPolynomial (Fin r) A, u y = d ^ n * x)
    (hp : ∀ φ : MvPolynomial (Fin r) A →ₐ[k] k, φ (C e) ≠ 0 → ∃ z, ∀ x, φ x = (u x).val z)
    {κ : Type} (g : S) (b : κ → S)
    (h : ∀ z, d.val z ≠ 0 → (∀ j, (b j).val z = 0) → g.val z = 0) :
    d * g ∈ (Ideal.span (Set.range b)).radical := by
  have : Algebra.FiniteType k (MvPolynomial (Fin r) A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  exact clear_radical S u (C e) d he hu hp g b h

private theorem charts (hs : s.Nonempty) [Infinite k] [CharZero k]
    (hA : ∀ φ : A →ₐ[k] k, φ (denominator a s) ≠ 0 → ∃ z, ∀ b, φ b = b.val z) :
    ∃ u : MvPolynomial (Fin r) A →ₐ[k] P.totalRing,
      u (C (denominator a s)) = P.pullBase (denominator a s) ∧
      (∀ x : P.totalRing, ∃ n : ℕ, P.pullBase (denominator a s) ^ n * x ∈ u.range) ∧
      ∀ φ : MvPolynomial (Fin r) A →ₐ[k] k, φ (C (denominator a s)) ≠ 0 →
        ∃ z, ∀ x, φ x = (u x).val z := by
  choose M W hW using P.scaled s hs
  exact ⟨P.polynomialMap W, P.polynomialMap_C W _, P.clearedMap s W M hW hs,
    P.characters s W M hW hs hA⟩

-- Radical membership on the total space from tests on the nonvanishing locus of a chart equation,
-- over an algebraically closed field of characteristic zero.
private theorem total_radical [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    (hs : s.Nonempty)
    (hA : ∀ φ : A →ₐ[k] k, φ (denominator a s) ≠ 0 → ∃ z, ∀ b, φ b = b.val z)
    {κ : Type} (g : P.totalRing) (b : κ → P.totalRing)
    (h : ∀ z : Total k Z r, (denominator a s).val z.1 ≠ 0 → (∀ j, (b j).val z = 0) → g.val z = 0) :
    P.pullBase (denominator a s) * g ∈ (Ideal.span (Set.range b)).radical := by
  obtain ⟨u, he, hu, hp⟩ := P.charts s hs hA
  exact via_polynomials u _ _ he hu hp g b (fun z hz ↦ h z (by rwa [P.pullBase_apply] at hz))

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

universe u
variable {k Z R : Type u} [Field k] {r : ℕ} {ι : Type} [Fintype ι]
  {A : Subalgebra k (Z → k)} {a : ι → A} (P : Trivializations a r)
  [CommRing R] [Algebra k R]

-- Separation by a family of `r+1` base functions above a neighbourhood of each point of the
-- affine parameter space.
@[expose]
public def Separates (g : R →ₐ[k] P.totalRing) : Prop :=
  ∀ φ : R →ₐ[k] k, ∃ (b : Fin (r + 1) → A) (d : R), φ d = 1 ∧
    (∀ χ : A →ₐ[k] k, (∀ i, χ (a i) = 0) → ∀ j, χ (b j) = 0) ∧
    ∀ z : Total k Z r, (∃ i, (a i).val z.1 ≠ 0) → (∀ j, (b j).val z.1 = 0) → (g d).val z = 0

private theorem denom_single (a : ι → A) (i : ι) : denominator a {i} = a i := by
  classical
  have h (s : Set ι) (hs : s = {i}) : denominator a s = a i := by
    have he : s.toFinset = {i} := by
      ext j; rw [Set.mem_toFinset, hs, Finset.mem_singleton, Set.mem_singleton_iff]
    unfold denominator; rw [he, Finset.prod_singleton]
  exact h _ rfl

private theorem lift_radical [IsAlgClosed k] [Algebra.FiniteType k A] (c : A)
    (hc : ∀ χ : A →ₐ[k] k, (∀ i, χ (a i) = 0) → χ c = 0) :
    P.pullBase c ∈ (Ideal.span (Set.range P.up)).radical := by
  have h := radical_character (k := k) 1 c a (fun φ _ ↦ hc φ)
  rw [one_mul] at h
  let I := Ideal.span (Set.range P.up)
  have hle : Ideal.span (Set.range a) ≤ I.comap P.pullBase.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← map_pow]; exact hle hn⟩

-- The local radical condition from separation over the finite-type parameter algebra under the
-- given realization of characters, over an algebraically closed field of characteristic zero.
public theorem short_of_separates [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    [Algebra.FiniteType k R] (g : R →ₐ[k] P.totalRing)
    (ha : ∀ χ : A →ₐ[k] k, (∃ i, χ (a i) ≠ 0) → ∃ z, ∀ b, χ b = b.val z)
    (h : P.Separates g) : P.Short := by
  intro I hI
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (I.comap g.toRingHom)
    ((Ideal.comap_isPrime g.toRingHom I).ne_top)
  obtain ⟨φ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) J
  have hφ : RingHom.ker φ = J := heqPoint
  obtain ⟨b, d, hd, hb, he⟩ := h φ
  have hne : g d ∉ I := by
    intro hi
    have hh : d ∈ J := hle hi
    rw [← hφ, RingHom.mem_ker, hd] at hh
    exact one_ne_zero hh
  refine ⟨g d, hne, P.pullBase ∘ b, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hχ (χ : A →ₐ[k] k) (hc : χ (denominator a {i}) ≠ 0) : ∃ z, ∀ b, χ b = b.val z :=
      ha χ ⟨i, by rwa [denom_single] at hc⟩
    have ht := P.total_radical {i} (Set.singleton_nonempty i) hχ (g d) (P.pullBase ∘ b)
      (fun z hz hz' ↦ he z ⟨i, by rwa [denom_single] at hz⟩
        (fun j ↦ (P.pullBase_apply (b j) z).symm.trans (hz' j)))
    rw [denom_single, mul_comm] at ht
    exact ht
  · exact Ideal.mul_mem_left _ _ (P.lift_radical (b j) (fun χ hχ ↦ hb χ hχ j))

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover.Trivializations

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u
variable {k Z R : Type u} [Field k] [CommRing R] {A : Subalgebra k (Z → k)} [Algebra R A]

private theorem select_degree (k : Type u) [Field k] [Infinite k] (n : ℕ) :
    ∃ L : (k → k) →ₗ[k] k, ∀ m : ℕ, L (fun c ↦ c ^ m) = if n = m then 1 else 0 := by
  let f : Polynomial k →ₗ[k] (k → k) := LinearMap.pi (fun c ↦ Polynomial.leval c)
  have hin : Function.Injective f := fun p q h ↦ Polynomial.funext (fun c ↦ congrFun h c)
  let e := LinearEquiv.ofInjective f hin
  obtain ⟨L, h⟩ := ((Polynomial.lcoeff k n) ∘ₗ e.symm.toLinearMap).exists_extend
  refine ⟨L, fun m ↦ ?_⟩
  have he : (fun c : k ↦ c ^ m) = f (Polynomial.X ^ m) := by
    funext c; change _ = Polynomial.eval c (Polynomial.X ^ m); simp
  rw [he]
  have H := LinearMap.congr_fun h (e (Polynomial.X ^ m))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at H
  exact H.trans (Polynomial.coeff_X_pow _ _)

-- A scaling action with prescribed behaviour on generators and parameters.
private structure Scaling (R : Type u) [CommRing R] (A : Subalgebra k (Z → k)) [Algebra R A]
    (V : Submodule R A) where
  act : k → Z → Z
  fix : ∀ r : R, ∀ c z, (algebraMap R A r).val (act c z) = (algebraMap R A r).val z
  linear : ∀ v ∈ V, ∀ c z, v.val (act c z) = c * v.val z
  generate : Algebra.adjoin R (V : Set A) = ⊤

namespace Scaling

variable {V : Submodule R A} (S : Scaling R A V)

private theorem homogeneous {n : ℕ} (x : A) (hx : x ∈ V ^ n) (c : k) (z : Z) :
    x.val (S.act c z) = c ^ n * x.val z := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    rw [S.fix, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun u ↦ u.val (S.act c z) =
      c ^ (n + 1) * u.val z) hx ?_ ?_
    · intro x hx y hy
      simp only [Subalgebra.coe_mul, Pi.mul_apply, ih x hx, S.linear y hy, pow_succ]; ring
    · intro a b ha hb; simp only [Subalgebra.coe_add, Pi.add_apply, ha, hb, mul_add]

private def extract (L : (k → k) →ₗ[k] k) (x : A) : Z → k :=
  fun z ↦ L (fun c ↦ x.val (S.act c z))

private theorem extract_smul (L : (k → k) →ₗ[k] k) (x : A) (r : R) :
    S.extract L (r • x) = (algebraMap R A r).val * S.extract L x := by
  funext z
  unfold extract
  rw [Algebra.smul_def]
  simp only [Subalgebra.coe_mul, Pi.mul_apply, S.fix]
  exact L.map_smul ((algebraMap R A r).val z) _

private theorem extract_add (L : (k → k) →ₗ[k] k) (x y : A) :
    S.extract L (x + y) = S.extract L x + S.extract L y := by
  funext z
  exact L.map_add (fun c ↦ x.val (S.act c z)) (fun c ↦ y.val (S.act c z))

private theorem extract_pow {n m : ℕ} (L : (k → k) →ₗ[k] k)
    (hL : ∀ m : ℕ, L (fun c ↦ c ^ m) = if n = m then 1 else 0)
    {x : A} (hx : x ∈ V ^ m) : S.extract L x = if n = m then x.val else 0 := by
  funext z
  have he : (fun c ↦ x.val (S.act c z)) = x.val z • (fun c : k ↦ c ^ m) := by
    funext c; rw [S.homogeneous x hx]; exact mul_comm _ _
  unfold extract
  rw [he, map_smul, hL]; split <;> simp

private theorem closure_pow {x : A} (hx : x ∈ Submonoid.closure (V : Set A)) :
    ∃ n : ℕ, x ∈ V ^ n := by
  induction hx using Submonoid.closure_induction with
  | mem x h => exact ⟨1, by rw [pow_one]; exact h⟩
  | one => exact ⟨0, by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, by rw [pow_add]; exact Submodule.mul_mem_mul hn hm⟩

private theorem extract_all {n : ℕ} (L : (k → k) →ₗ[k] k)
    (hL : ∀ m : ℕ, L (fun c ↦ c ^ m) = if n = m then 1 else 0) (x : A) :
    ∃ y ∈ V ^ n, S.extract L x = y.val := by
  have hx : x ∈ (Algebra.adjoin R (V : Set A)).toSubmodule := by
    rw [S.generate]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m, hm⟩ := closure_pow (V := V) h
    rw [S.extract_pow L hL hm]
    split
    · subst m; exact ⟨x, hm, rfl⟩
    · exact ⟨0, zero_mem _, rfl⟩
  | zero => exact ⟨0, zero_mem _, funext fun _ ↦ L.map_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, he⟩ := hx
    obtain ⟨b, hb, hf⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [S.extract_add, he, hf]; rfl⟩
  | smul r x _ hx =>
    obtain ⟨b, hb, hf⟩ := hx
    exact ⟨r • b, (V ^ n).smul_mem r hb, by rw [S.extract_smul, hf, Algebra.smul_def]; rfl⟩

include S in
private theorem degree_part [Infinite k] (I : Ideal R) (n : ℕ) (x : A) (hx : x ∈ V ^ n)
    (hi : x ∈ I.map (algebraMap R A)) : x ∈ I • (V ^ n) := by
  obtain ⟨L, hL⟩ := select_degree k n
  have aux (a : A) (ha : a ∈ I.map (algebraMap R A)) :
      ∀ y : A, ∃ b ∈ I • (V ^ n), S.extract L (a * y) = b.val := by
    change a ∈ Submodule.span A (algebraMap R A '' (I : Set R)) at ha
    induction ha using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, hr, rfl⟩ := hu
      intro y
      obtain ⟨b, hb, he⟩ := S.extract_all L hL y
      refine ⟨r • b, Submodule.smul_mem_smul hr hb, ?_⟩
      rw [← Algebra.smul_def, S.extract_smul, he, Algebra.smul_def]; rfl
    | zero => intro y; rw [zero_mul]; exact ⟨0, zero_mem _, funext fun _ ↦ L.map_zero⟩
    | add u v _ _ hu hv =>
      intro y
      obtain ⟨b, hb, he⟩ := hu y
      obtain ⟨c, hc, hf⟩ := hv y
      exact ⟨b + c, add_mem hb hc, by rw [add_mul, S.extract_add, he, hf]; rfl⟩
    | smul r u _ hu => intro y; rw [smul_eq_mul, mul_comm r, mul_assoc]; exact hu _
  obtain ⟨b, hb, he⟩ := aux x hi 1
  rw [mul_one, S.extract_pow L hL hx, ite_eq_left rfl] at he
  exact (show x = b from Subtype.ext he).symm ▸ hb

include S in
-- An element congruent to one modulo `I` annihilating the `n`-th powers of elements of `V`, under
-- the finite-generation, scaling and fibre-vanishing hypotheses over an infinite field.
private theorem annihilate [Infinite k] (I : Ideal R) (hfg : V.FG)
    (h : ∀ x ∈ V, x ∈ (I.map (algebraMap R A)).radical) :
    ∃ d : R, d - 1 ∈ I ∧ ∃ n : ℕ, ∀ x ∈ V, d • (x ^ n) = 0 := by
  let J := Ideal.span (V : Set A)
  have hj : J.FG := by
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s, le_antisymm ?_ ?_⟩
    · apply Ideal.span_le.mpr
      exact fun x hx ↦ Ideal.subset_span (show x ∈ V from hs ▸ Submodule.subset_span hx)
    · apply Ideal.span_le.mpr
      intro x hx
      change x ∈ V at hx
      rw [← hs] at hx
      have hs' : Submodule.span R (s : Set A) ≤ (Ideal.span (s : Set A)).restrictScalars R :=
        Submodule.span_le.mpr fun _ h ↦ Ideal.subset_span h
      exact hs' hx
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.mpr h) hj
  have hm (m : ℕ) : V ^ m ≤ (J ^ m).restrictScalars R := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact fun _ _ ↦ by simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun _ hx _ hy ↦ Ideal.mul_mem_mul (ih hx) (Ideal.subset_span hy)
  have hl : V ^ n ≤ I • V ^ n := fun x hx ↦ S.degree_part I n x hx (hn (hm n hx))
  obtain ⟨d, hd, he⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I _ (hfg.pow n) hl
  refine ⟨d, hd, n, fun x hx ↦ he _ ?_⟩
  exact V.pow_mem_pow hx n

include S in
-- Separation by a parameter when the homogeneous coordinates vanish over the specified character,
-- under the finite generation and scaling assumptions over an algebraically closed field.
private theorem eliminate [IsAlgClosed k] [Algebra k R] [IsScalarTower k R A]
    [Algebra.FiniteType k A]
    (φ : R →ₐ[k] k) (hfg : V.FG)
    (h : ∀ ψ : A →ₐ[k] k, (∀ y, ψ (algebraMap R A y) = φ y) → ∀ x ∈ V, ψ x = 0) :
    ∃ d : R, φ d = 1 ∧ ∀ z, (∃ x ∈ V, x.val z ≠ 0) → (algebraMap R A d).val z = 0 := by
  let I := RingHom.ker φ
  have := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hi (x : A) (hx : x ∈ V) : x ∈ (I.map (algebraMap R A)).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hle, hJ⟩
    obtain ⟨ψ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) J
    have hψ : RingHom.ker ψ = J := heqPoint
    rw [← hψ, RingHom.mem_ker]
    apply h ψ _ x hx
    intro y
    have hh : y - algebraMap k R (φ y) ∈ I := by
      rw [show I = RingHom.ker φ from rfl, RingHom.mem_ker, map_sub,
        AlgHom.commutes]; exact sub_self _
    have he := hle (Ideal.mem_map_of_mem (algebraMap R A) hh)
    rw [←hψ, RingHom.mem_ker, map_sub,
      ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes] at he
    exact sub_eq_zero.mp he
  obtain ⟨d, hd, n, hn⟩ := S.annihilate I hfg hi
  rw [show I = RingHom.ker φ from rfl, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hd
  refine ⟨d, hd, ?_⟩
  rintro z ⟨x, hx, hz⟩
  have he := hn x hx
  rw [Algebra.smul_def] at he
  exact (mul_eq_zero.mp (show (algebraMap R A d).val z * x.val z ^ n = 0 from
    congrFun (congrArg Subtype.val he) z)).resolve_right (pow_ne_zero _ hz)

end Scaling
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u
variable {k Z R : Type u} [Field k] [CommRing R] [Algebra k R] {ι : Type*}
  (f : R →ₐ[k] (Z → k)) (x : ι → Z → k)

-- The relative cone over the affine parameters `f` with projective coordinates `x`.
@[expose]
public def relativeCone : Subalgebra k (k × Z → k) :=
  Algebra.adjoin k (Set.range (fun y : R ↦ fun u : k × Z ↦ f y u.2) ∪
    Set.range (fun i ↦ fun u : k × Z ↦ u.1 * x i u.2))

-- The parameter map to the coordinate algebra of the relative cone.
@[expose]
public def parameter : R →ₐ[k] relativeCone f x := by
  let g : R →ₐ[k] (k × Z → k) :=
    { toFun := fun y u ↦ f y u.2
      map_one' := funext fun u ↦ congrFun (map_one f) u.2
      map_mul' := fun y z ↦ funext fun u ↦ congrFun (map_mul f y z) u.2
      map_zero' := funext fun u ↦ congrFun (map_zero f) u.2
      map_add' := fun y z ↦ funext fun u ↦ congrFun (map_add f y z) u.2
      commutes' := fun c ↦ funext fun u ↦ congrFun (f.commutes c) u.2 }
  exact g.codRestrict _ fun y ↦ Algebra.subset_adjoin (Or.inl (Set.mem_range_self y))

-- A homogeneous coordinate on the relative cone.
@[expose]
public def relativeAxis (i : ι) : relativeCone f x :=
  ⟨fun u ↦ u.1 * x i u.2, Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))⟩

-- Projective elimination for the given finite system of homogeneous coordinates over an
-- algebraically closed field and a finite-type parameter algebra.
public theorem projective_elimination [IsAlgClosed k] [Algebra.FiniteType k R] [Finite ι]
    (φ : R →ₐ[k] k) (hne : ∀ z, ∃ i, x i z ≠ 0)
    (hempty : ∀ ψ : relativeCone f x →ₐ[k] k, (∀ y, ψ (parameter f x y) = φ y) →
      ∀ i, ψ (relativeAxis f x i) = 0) :
    ∃ d : R, φ d = 1 ∧ ∀ z, f d z = 0 := by
  let A := relativeCone f x
  let := (parameter f x).toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq
    (fun c ↦ ((parameter f x).commutes c).symm)
  let V := Submodule.span R (Set.range (relativeAxis f x))
  have gen : Algebra.adjoin R (Set.range (relativeAxis f x)) = ⊤ := by
    let T := Algebra.adjoin R (Set.range (relativeAxis f x))
    let U := (T.restrictScalars k).map A.val
    have hu : A ≤ U := by
      apply Algebra.adjoin_le
      rintro _ (⟨y, rfl⟩|⟨i, rfl⟩)
      · exact ⟨parameter f x y, T.algebraMap_mem y, rfl⟩
      · exact ⟨relativeAxis f x i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩
    apply top_unique
    intro y _
    obtain ⟨z, hz, he⟩ := hu y.property
    exact (show z = y from Subtype.ext he) ▸ hz
  have : Algebra.FiniteType R A := ⟨⟨(Set.finite_range (relativeAxis f x)).toFinset,
    by simpa using gen⟩⟩
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let act := fun (c : k) (u : k × Z) ↦ (c * u.1, u.2)
  have S : Scaling R A V := by
    refine ⟨act, fun _ _ _ ↦ rfl, ?_, ?_⟩
    · intro v hv c z
      induction hv using Submodule.span_induction with
      | mem v h => obtain ⟨i, rfl⟩ := h; exact mul_assoc _ _ _
      | zero => simp
      | add u v _ _ h₁ h₂ => simp only [Subalgebra.coe_add, Pi.add_apply, h₁, h₂, mul_add]
      | smul r v _ h =>
        rw [Algebra.smul_def]
        change f r z.2 * v.val (act c z) = c * (f r z.2 * v.val z)
        rw [h, mul_left_comm]
    · unfold V; rw [Algebra.adjoin_span]; exact gen
  have hx (ψ : A →ₐ[k] k) (hψ : ∀ y, ψ (algebraMap R A y) = φ y) :
      ∀ v ∈ V, ψ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨i, rfl⟩ := h; exact hempty ψ hψ i
    | zero => exact map_zero _
    | add u v _ _ h₁ h₂ => rw [map_add, h₁, h₂, zero_add]
    | smul r v _ h => rw [Algebra.smul_def, map_mul, h, mul_zero]
  obtain ⟨d, hd, he⟩ := S.eliminate φ (Submodule.fg_span (Set.finite_range _)) hx
  refine ⟨d, hd, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := hne z
  exact he (1, z) ⟨_, Submodule.subset_span (Set.mem_range_self i), mul_ne_zero one_ne_zero hi⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
