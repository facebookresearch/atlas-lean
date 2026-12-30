/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Nodal hypersurfaces in ℙ⁴ with fewer than (d-1)² nodes are factorial (AIM, Cheltsov)

AIM workshop Numerical invariants of singularities and higher-dimensional algebraic varieties,
problem list, Problem 18 (Cheltsov): let `Xₙ ⊂ ℙ⁴` be a hypersurface of degree `n` with a finite
number of isolated ordinary double points. When is `Xₙ` factorial (`Cl(Xₙ) = ℤ`)? If `|Sing Xₙ| <
(n-1)²`, then is `Cl(Xₙ) = ℤ`? (A further question asks about generic projections `ℙ⁴ ⇢ ℙ²` of `Sing
Xₙ`.)
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector
import MathlibExt.LinearAlgebra.Matrix.HomogeneousDeterminant
import MathlibExt.RingTheory.Ideal.ColonSpanDet
import MathlibExt.RingTheory.RegularLocalRing.UFD

namespace MathlibExt.AlgebraicGeometry.FactorialHypersurfacesAIMAlgebraicGeometryProblem318Wanted

/-!
Source: AIM workshop Numerical invariants of singularities and higher-dimensional algebraic
varieties, problem list, Problem 18 (Cheltsov). UnsolvedMath record UM-20000318
(`AIM-ALGEBRAIC_GEOMETRY-0318`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The second question is formalized. Factoriality (every Weil divisor Cartier, `Cl(X) = ℤ`) is stated
as: the homogeneous coordinate ring `ℂ[x₀, …, x₄] / (f)` is a unique factorization domain, an
equivalence recorded in Cheltsov's Remark 1.2; a UFD is a domain in which every nonzero element is
associated to a product of primes. Singular points are the points of `ℙ⁴` where all partial
derivatives of `f` vanish; an ordinary double point is one where the Hessian of `f` has rank `4`
(the point spans its kernel by Euler's formula); 'a finite number of isolated ordinary double
points' means finitely many singular points, all of them nodes. The degree is `d ≥ 3`, as in
Cheltsov's theorem. Not formalized: the open-ended first question and the projection question, whose
range of `k` and hypotheses on `Xₙ` are not stated.
-/

open MvPolynomial

@[expose] public section

/-- The points `P` of `ℙ⁴(ℂ)` at which all partial derivatives of `f` vanish at the fixed
representative `P.rep`. For nonzero `f` homogeneous of positive degree this is the singular locus
of the hypersurface `{f = 0}`: the condition does not depend on the representative, and these
points lie on the hypersurface by Euler's formula. For other `f` the test can depend on the
representative: for `f = x₀² - x₀` the gradient vanishes at `(1/2, 0, 0, 0, 0)` but not at
`(1, 0, 0, 0, 0)`, which represent the same point. -/
def singularLocus (f : MvPolynomial (Fin 5) ℂ) : Set (Projectivization ℂ (Fin 5 → ℂ)) :=
  {P | ∀ i, eval P.rep (pderiv i f) = 0}

/-- The Hessian matrix `(∂²f / ∂xᵢ ∂xⱼ)(a)` of `f` at `a ∈ ℂ⁵`. -/
noncomputable def hessianAt (f : MvPolynomial (Fin 5) ℂ) (a : Fin 5 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => eval a (pderiv j (pderiv i f))

/-- Finitely many points lie in `singularLocus f`, and at each of them the Hessian of `f` at the
representative has rank `4`. For nonzero `f` homogeneous of positive degree this says that the
hypersurface `{f = 0} ⊆ ℙ⁴` has at most isolated ordinary double points, and `4` is the maximum
rank at a singular point, since the representative lies in the kernel of the Hessian by Euler's
formula. Without homogeneity the rank can be `5`: for a fixed representative `a`, the polynomial
`∑ᵢ (xᵢ - aᵢ)²` has zero gradient and twice the identity matrix as Hessian at `a`. -/
def HasOnlyFinitelyManyNodes (f : MvPolynomial (Fin 5) ℂ) : Prop :=
  (singularLocus f).Finite ∧ ∀ P ∈ singularLocus f, (hessianAt f P.rep).rank = 4

/-- Cheltsov's theorem in the form asked in the AIM list: a hypersurface `X = {f = 0} ⊆ ℙ⁴` of
degree `d ≥ 3` with at most isolated ordinary double points, fewer than `(d - 1)²` of them, is
factorial, i.e. (equivalently, by Cheltsov's Remark 1.2) its homogeneous coordinate ring
`ℂ[x₀, …, x₄] / (f)` is a unique factorization domain: a domain in which every nonzero element is
associated to a product of primes. -/
def factorialBelowBound : Prop :=
  ∀ (d : ℕ) (f : MvPolynomial (Fin 5) ℂ), 3 ≤ d → f.IsHomogeneous d → HasOnlyFinitelyManyNodes f →
    (singularLocus f).ncard < (d - 1) ^ 2 →
    IsDomain (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) ∧
      ∀ a : MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}, a ≠ 0 →
        ∃ m : Multiset (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}),
          (∀ p ∈ m, Prime p) ∧ Associated m.prod a

end

noncomputable section

/-! ### Powers of a space of linear forms -/

namespace Postulation
open Module LinearMap

section Pencil

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- If no member of the pencil `g - c • f` has a range of larger dimension than `f`, then a vector
outside the range of `f` is outside the range of infinitely many members. -/
private lemma pencil_good (f g : E →ₗ[ℂ] F) [FiniteDimensional ℂ (range f)] (b : F)
    (hb : b ∉ range f) (hmax : ∀ c : ℂ, FiniteDimensional ℂ (range (g - c • f)) ∧
      finrank ℂ (range (g - c • f)) ≤ finrank ℂ (range f)) :
    {c : ℂ | b ∉ range (g - c • f)}.Infinite := by
  let S : Submodule ℂ F := Submodule.span ℂ {b}
  let j := S.mkQ.comp (range f).subtype
  have hj : ker j = ⊥ := by
    rw [ker_eq_bot']
    intro x hx
    have he : x.val ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
    by_cases h0 : a = 0
    · apply Subtype.ext
      simpa [h0] using ha.symm
    · exfalso
      apply hb
      have hm := (range f).smul_mem a⁻¹ x.property
      rwa [← ha, inv_smul_smul₀ h0] at hm
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective hj
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let P := p.comp S.mkQ
  have Pb : P b = 0 := by
    have hq : S.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span (Set.mem_singleton _))
    exact (congrArg p hq).trans (map_zero p)
  have Pr (x : range f) : P (f (r x)) = x := by
    have h : f.rangeRestrict (r x) = x := DFunLike.congr_fun hr x
    change (p.comp j) (f.rangeRestrict (r x)) = x
    rw [hp, h]; rfl
  let T : Module.End ℂ (range f) := P.comp (g.comp r)
  apply (Set.infinite_univ.sdiff T.finite_hasEigenvalue).mono
  intro c hc
  let k := g - c • f
  have he (x : range f) (hx : P (k (r x)) = 0) : x = 0 := by
    have hne : T.eigenspace c = ⊥ := not_ne_iff.mp
        (fun h => hc.2 (Module.End.hasEigenvalue_iff.mpr h))
    have hx' : x ∈ T.eigenspace c := by
      rw [Module.End.mem_eigenspace_iff]
      change P (g (r x) - c • f (r x)) = 0 at hx
      rw [map_sub, map_smul, Pr, sub_eq_zero] at hx
      exact hx
    rwa [hne, Submodule.mem_bot] at hx'
  have inj : Function.Injective (k.comp r) := ker_eq_bot.mp <| ker_eq_bot'.mpr fun x hx =>
    he x ((congrArg P hx).trans (map_zero P))
  have hfd : FiniteDimensional ℂ (range k) := (hmax c).1
  have hEq : range (k.comp r) = range k := Submodule.eq_of_le_of_finrank_le
    (range_comp_le_range r k) (by rw [finrank_range_of_inj inj]; exact (hmax c).2)
  change b ∉ range k
  rw [← hEq]
  rintro ⟨x, hx⟩
  have hz := he x ((congrArg P hx).trans Pb)
  rw [hz, map_zero] at hx
  exact hb (hx ▸ (range f).zero_mem)

end Pencil

section Green

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The multiples `x * u` of `x` with `u ∈ W`. -/
private def layer (W : Submodule ℂ A) (x : A) := W.map (LinearMap.mul ℂ A x)

/-- If `U` contains `x ^ (t + 1)` for all `x ∈ V`, it contains `y * x ^ t` for all `x, y ∈ V`. -/
private lemma polarize (V U : Submodule ℂ A) (t : ℕ) (h : ∀ x ∈ V, x ^ (t + 1) ∈ U)
    {x y : A} (hx : x ∈ V) (hy : y ∈ V) : y * x ^ t ∈ U := by
  by_contra ht
  obtain ⟨f, hne, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let a := fun i => f (y ^ i * x ^ (t + 1 - i) * ↑((t + 1).choose i))
  let p := ∑ i ∈ Finset.range (t + 2), Polynomial.C (a i) * Polynomial.X ^ i
  have hp : p = 0 := by
    apply Polynomial.funext
    intro c
    have hz : f ((c • y + x) ^ (t + 1)) = 0 := by
      have := Submodule.mem_map_of_mem (f := f) (h _ (V.add_mem (V.smul_mem c hy) hx))
      rwa [hf, Submodule.mem_bot] at this
    rw [Polynomial.eval_zero, ← hz, add_pow, map_sum]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul, a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, show 1 < t + 2 by omega, ↓reduceIte,
    Polynomial.coeff_zero] at h1
  have h2 : ((t + 1 : ℕ) : ℂ) • f (y * x ^ t) = 0 := by
    rw [← map_smul, Algebra.smul_def]
    simpa [a, mul_comm] using h1
  exact hne ((smul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (by omega)))

/-- If `U` contains `x ^ t` for all `x ∈ V`, it contains `V ^ t`. -/
private lemma powers_span (V U : Submodule ℂ A) (t : ℕ) (h : ∀ x ∈ V, x ^ t ∈ U) : V ^ t ≤ U := by
  induction t generalizing U with
  | zero =>
    rw [pow_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hz
    simpa [Algebra.smul_def] using U.smul_mem c (h 0 V.zero_mem)
  | succ t ih =>
    rw [pow_succ', Submodule.mul_le]
    intro y hy x hx
    exact ih (U.comap (LinearMap.mul ℂ A y)) (fun z hz => polarize V U t h hz hy) hx

private lemma mem_layer {W : Submodule ℂ A} {x z : A} : z ∈ layer W x ↔ ∃ u ∈ W, x * u = z :=
  Iff.rfl

private lemma layer_le {V : Submodule ℂ A} {x : A} (hx : x ∈ V) (t : ℕ) :
    layer (V ^ t) x ≤ V ^ (t + 1) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [pow_succ']
  exact Submodule.mul_mem_mul hx hu

private lemma pencil_growth_aux (V : Submodule ℂ A) (t : ℕ) [FiniteDimensional ℂ ↥(V ^ (t + 1))]
    {x y : A} (hx : x ∈ V) (hy : y ∈ V) (k : ℕ) {p : A} (hp : p ∈ V ^ (t + 1 - k))
    (hk : k ≤ t + 1) (hi : {c : ℂ | p * y ^ k ∉ layer (V ^ t) (y - c • x)}.Infinite) :
    k + 1 ≤ finrank ℂ ↥(layer (V ^ k) p) := by
  have le : layer (V ^ k) p ≤ V ^ (t + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    have h := Submodule.mul_mem_mul hp hz
    rw [← pow_add, Nat.sub_add_cancel hk] at h
    exact h
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨c, hc⟩ := hi.nonempty
  change p * y ^ k ∉ layer (V ^ t) (y - c • x) at hc
  have hm : p * y ^ k ∈ layer (V ^ k) p := mem_layer.mpr ⟨_, V.pow_mem_pow hy k, rfl⟩
  induction k generalizing p c with
  | zero =>
    have hn : p * y ^ 0 ≠ 0 := fun h => hc (h.symm ▸ Submodule.zero_mem _)
    have : Nontrivial ↥(layer (V ^ 0) p) := ⟨⟨⟨_, hm⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩
    exact finrank_pos
  | succ k ih =>
    let z := y - c • x
    have hz : z ∈ V := V.sub_mem hy (V.smul_mem _ hx)
    have hp' : p * z ∈ V ^ (t + 1 - k) := by
      have h := Submodule.mul_mem_mul hp hz
      rwa [← pow_succ, show t + 1 - (k + 1) + 1 = t + 1 - k by omega] at h
    have part (d : ℂ) : p * (y - d • x) * y ^ k ∈ layer (V ^ t) (y - d • x) := by
      refine mem_layer.mpr ⟨p * y ^ k, ?_, by ring⟩
      have h := Submodule.mul_mem_mul hp (V.pow_mem_pow hy k)
      rwa [← pow_add, show t + 1 - (k + 1) + k = t by omega] at h
    have hi' : {d : ℂ | p * z * y ^ k ∉ layer (V ^ t) (y - d • x)}.Infinite := by
      apply (hi.sdiff (Set.finite_singleton c)).mono
      intro d hd hbad
      have hd' : d ≠ c := hd.2
      let W := layer (V ^ t) (y - d • x)
      have hh : (d - c) • (p * y ^ (k + 1)) ∈ W := by
        have h := W.sub_mem (W.smul_mem d hbad) (W.smul_mem c (part d))
        convert h using 1
        simp only [z, Algebra.smul_def, map_sub]; ring
      exact hd.1 (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr hd')] using W.smul_mem (d - c)⁻¹ hh)
    have incl : layer (V ^ k) (p * z) ≤ layer (V ^ (k + 1)) p := by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_layer.mpr ⟨z * u, by rw [pow_succ']; exact Submodule.mul_mem_mul hz hu,
        (mul_assoc _ _ _).symm⟩
    have lt : finrank ℂ ↥(layer (V ^ k) (p * z)) < finrank ℂ ↥(layer (V ^ (k + 1)) p) := by
      by_contra! hn
      rw [← Submodule.eq_of_le_of_finrank_le incl hn] at hm
      obtain ⟨u, hu, he⟩ := mem_layer.mp hm
      apply hc
      refine mem_layer.mpr ⟨p * u, ?_, ?_⟩
      · have h := Submodule.mul_mem_mul hp hu
        rwa [← pow_add, show t + 1 - (k + 1) + k = t by omega] at h
      · rw [← he]; dsimp [z]; ring
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hp' (by omega) hi' (incl.trans le)
      (Submodule.finiteDimensional_of_le incl) (Classical.choose hi'.nonempty)
      (Classical.choose_spec hi'.nonempty) (mem_layer.mpr ⟨_, V.pow_mem_pow hy k, rfl⟩)) lt)

/-- If `y ^ (t + 1)` is outside `(y - c • x) V ^ t` for infinitely many `c`, then `V ^ (t + 1)` has
dimension at least `t + 2`. -/
private lemma pencil_growth (V : Submodule ℂ A) (t : ℕ) [FiniteDimensional ℂ ↥(V ^ (t + 1))]
    {x y : A} (hx : x ∈ V) (hy : y ∈ V)
    (hi : {c : ℂ | y ^ (t + 1) ∉ layer (V ^ t) (y - c • x)}.Infinite) :
    t + 2 ≤ finrank ℂ ↥(V ^ (t + 1)) := by
  have h := pencil_growth_aux V t hx hy (t + 1) (p := 1)
    (by rw [Nat.sub_self, pow_zero]; exact Submodule.one_le.mp le_rfl)
    le_rfl (by simpa only [one_mul] using hi)
  have eq : layer (V ^ (t + 1)) 1 = V ^ (t + 1) := by
    ext z
    simp [mem_layer]
  rw [eq] at h
  exact h

/-- If `V ^ (t + 1)` has dimension at most `t + 1`, then it is `x V ^ t` for some `x ∈ V`. -/
private theorem green (V : Submodule ℂ A) (t : ℕ) [FiniteDimensional ℂ ↥(V ^ (t + 1))]
    (hd : finrank ℂ ↥(V ^ (t + 1)) ≤ t + 1) :
    ∃ x ∈ V, V ^ (t + 1) = layer (V ^ t) x := by
  let L (x : A) := (LinearMap.mul ℂ A x).domRestrict (V ^ t)
  have hr (x : A) : range (L x) = layer (V ^ t) x := range_domRestrict _ _
  let D := (fun x => finrank ℂ (range (L x))) '' (V : Set A)
  have bound : BddAbove D := by
    refine ⟨t + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change finrank ℂ (range (L x)) ≤ _
    rw [hr]; exact (Submodule.finrank_mono (layer_le hx t)).trans hd
  obtain ⟨x, hx, hxD⟩ := Nat.sSup_mem (s := D) ⟨_, 0, V.zero_mem, rfl⟩ bound
  change finrank ℂ (range (L x)) = sSup D at hxD
  refine ⟨x, hx, le_antisymm (powers_span _ _ _ ?_) (layer_le hx t)⟩
  intro y hy
  by_contra h
  rw [← hr] at h
  have : FiniteDimensional ℂ (range (L x)) := by
    rw [hr]; exact Submodule.finiteDimensional_of_le (layer_le hx t)
  have hb (c : ℂ) : L y - c • L x = L (y - c • x) := by
    ext u; change y * u.val - c • (x * u.val) = (y - c • x) * u.val
    rw [sub_mul, smul_mul_assoc]
  have hi := pencil_good (L x) (L y) _ h (fun c => by
    rw [hb]
    have hz := V.sub_mem hy (V.smul_mem c hx)
    refine ⟨?_, ?_⟩
    · rw [hr]; exact Submodule.finiteDimensional_of_le (layer_le hz t)
    · rw [hxD]; exact le_csSup bound ⟨_, hz, rfl⟩)
  simp only [hb, hr] at hi
  exact (Nat.not_succ_le_self _) ((pencil_growth V t hx hy hi).trans hd)

end Green

section Decrease

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Multiplication by `x ∈ V`, from `V ^ k` to `V ^ (k + 1)`. -/
private def step (V : Submodule ℂ A) (k : ℕ) (x : V) : ↥(V ^ k) →ₗ[ℂ] ↥(V ^ (k + 1)) :=
  ((LinearMap.mul ℂ A x.val).domRestrict (V ^ k)).codRestrict _
    (fun u => layer_le x.property k (mem_layer.mpr ⟨_, u.property, rfl⟩))

private lemma step_onto {V : Submodule ℂ A} {k : ℕ} {x : V}
    (h : V ^ (k + 1) = layer (V ^ k) x.val) : Function.Surjective (step V k x) := by
  intro z
  obtain ⟨u, hu, he⟩ := mem_layer.mp (show z.val ∈ layer (V ^ k) x.val from h ▸ z.property)
  exact ⟨⟨u, hu⟩, Subtype.ext he⟩

private lemma next_onto {V : Submodule ℂ A} {k : ℕ} {x : V}
    (h : V ^ (k + 1) = layer (V ^ k) x.val) :
    V ^ (k + 2) = layer (V ^ (k + 1)) x.val := by
  refine le_antisymm ?_ (layer_le x.property _)
  rw [pow_succ, Submodule.mul_le]
  intro u hu v hv
  rw [h] at hu
  obtain ⟨z, hz, rfl⟩ := mem_layer.mp hu
  exact mem_layer.mpr ⟨z * v, by rw [pow_succ]; exact Submodule.mul_mem_mul hz hv, by ring⟩

/-- If `V ^ (k + 1) = x V ^ k` and `V ^ (k + 2)` is nonzero and of the same dimension as
`V ^ (k + 1)`, then `V` has a point in degree `k + 1` in the sense of `PointAt` below. -/
private lemma plateau {V : Submodule ℂ A} {k : ℕ} {x : V}
    [FiniteDimensional ℂ ↥(V ^ (k + 1))] [FiniteDimensional ℂ ↥(V ^ (k + 2))]
    (hs : V ^ (k + 1) = layer (V ^ k) x.val)
    (hd : finrank ℂ ↥(V ^ (k + 1)) = finrank ℂ ↥(V ^ (k + 2)))
    (hpos : 0 < finrank ℂ ↥(V ^ (k + 2))) :
    ∃ φ : A →ₗ[ℂ] ℂ, φ (x.val ^ (k + 2)) ≠ 0 ∧
      ∀ y ∈ V, ∃ c : ℂ, ∀ z ∈ V ^ (k + 1), φ (y * z) = c * φ (x.val * z) := by
  let B := V ^ (k + 2)
  have hx := step_onto (next_onto hs)
  let e := LinearEquiv.ofBijective (step V (k + 1) x)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hx, hx⟩
  let T (y : V) : Module.End ℂ B := (step V (k + 1) y).comp e.symm.toLinearMap
  have te (y : V) (u : ↥(V ^ (k + 1))) : T y (e u) = step V (k + 1) y u := by
    change step V (k + 1) y (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  have swap (y : V) (u : ↥(V ^ k)) :
      step V (k + 1) y (step V k x u) = e (step V k y u) :=
    Subtype.ext (show y.val * (x.val * u.val) = x.val * (y.val * u.val) from mul_left_comm ..)
  have tc (y z : V) (v : B) : T y (T z v) = T z (T y v) := by
    obtain ⟨u, rfl⟩ := e.surjective v
    obtain ⟨u, rfl⟩ := step_onto hs u
    rw [te, te, swap, swap, te, te]
    exact Subtype.ext (show y.val * (z.val * u.val) = z.val * (y.val * u.val) from mul_left_comm ..)
  have td (y z : V) (f : Dual ℂ B) :
      (T y).dualMap ((T z).dualMap f) = (T z).dualMap ((T y).dualMap f) := by
    ext v
    simp only [dualMap_apply, tc z y]
  have : Nontrivial B := finrank_pos_iff.mp hpos
  have : Nontrivial (Dual ℂ B) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : B)
    obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero ℂ hv
    exact ⟨⟨f, 0, fun h => hf (by rw [h]; rfl)⟩⟩
  obtain ⟨χ, f, hf, hφ⟩ := Module.End.exists_common_eigenvector_of_commute
    (fun y => (T y).dualMap) (fun y z => LinearMap.ext (td y z))
  obtain ⟨p, hp⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let φ := f.comp p
  have extφ (v : B) : φ v.val = f v := congrArg f (DFunLike.congr_fun hp v)
  have he (y : A) (hy : y ∈ V) : ∃ c : ℂ, ∀ z ∈ V ^ (k + 1), φ (y * z) = c * φ (x.val * z) := by
    refine ⟨χ ⟨y, hy⟩, fun z hz => ?_⟩
    let v : ↥(V ^ (k + 1)) := ⟨z, hz⟩
    change φ (step V (k + 1) ⟨y, hy⟩ v).val = χ ⟨y, hy⟩ * φ (e v).val
    rw [extφ, extφ, ← te]
    exact DFunLike.congr_fun (hφ ⟨y, hy⟩) (e v)
  refine ⟨φ, ?_, he⟩
  intro hzero
  apply hf
  have hle : B ≤ ker φ := by
    apply powers_span
    intro y hy
    obtain ⟨c, hc⟩ := he y hy
    suffices hh : ∀ i j : ℕ, i + j = k + 2 → φ (y ^ i * x.val ^ j) = 0 by
      simpa using hh (k + 2) 0 (by omega)
    intro i
    induction i with
    | zero => intro j hj; simp [show j = k + 2 by omega, hzero]
    | succ i ih =>
      intro j hj
      have hm := Submodule.mul_mem_mul (V.pow_mem_pow hy i) (V.pow_mem_pow x.property j)
      rw [← pow_add, show i + j = k + 1 by omega] at hm
      rw [pow_succ', mul_assoc, hc _ hm, mul_left_comm x.val, ← pow_succ', ih (j + 1) (by omega),
        mul_zero]
  ext v
  rw [← extφ]
  exact hle v.property

/-- `V` has a point in degree `n`: there are `x ∈ V` and a functional `φ` with `φ (x ^ (n + 1)) ≠ 0`
such that each `y ∈ V` has a value `c` with `φ (y * z) = c * φ (x * z)` for all `z ∈ V ^ n`. -/
private def PointAt (V : Submodule ℂ A) (n : ℕ) :=
  ∃ x ∈ V, ∃ φ : A →ₗ[ℂ] ℂ, φ (x ^ (n + 1)) ≠ 0 ∧
    ∀ y ∈ V, ∃ c : ℂ, ∀ z ∈ V ^ n, φ (y * z) = c * φ (x * z)

private lemma point_down {V : Submodule ℂ A} {n r : ℕ} (hr : r ≤ n) (h : PointAt V n) :
    PointAt V r := by
  obtain ⟨x, hx, φ, hφ, he⟩ := h
  refine ⟨x, hx, φ.comp (LinearMap.mul ℂ A (x ^ (n - r))), ?_, ?_⟩
  · change φ (x ^ (n - r) * x ^ (r + 1)) ≠ 0
    rwa [← pow_add, show n - r + (r + 1) = n + 1 by omega]
  intro y hy
  obtain ⟨c, hc⟩ := he y hy
  refine ⟨c, fun z hz => ?_⟩
  have h := Submodule.mul_mem_mul (V.pow_mem_pow hx (n - r)) hz
  rw [← pow_add, Nat.sub_add_cancel hr] at h
  change φ (x ^ (n - r) * (y * z)) = c * φ (x ^ (n - r) * (x * z))
  rw [mul_left_comm _ y, mul_left_comm _ x, hc _ h]

variable (V : Submodule ℂ A) (fd : ∀ n : ℕ, FiniteDimensional ℂ ↥(V ^ n))

/-- The dimension of `V ^ n`. -/
private def hilb (n : ℕ) := finrank ℂ ↥(V ^ n)

include fd in
/-- Let `V` have no point in degree `r`. Once `V ^ (t + 1)` has dimension at most `t + 1`, the
dimensions of the nonzero powers no longer grow, and they drop from degree `r` on. -/
private lemma decrease {r t : ℕ} (hn : ¬ PointAt V r) (ht : hilb V (t + 1) ≤ t + 1)
    (hpos : 0 < hilb V (t + 2)) :
    hilb V (t + 2) ≤ hilb V (t + 1) ∧ (r ≤ t + 1 → hilb V (t + 2) < hilb V (t + 1)) := by
  have := fd (t + 1)
  have := fd (t + 2)
  obtain ⟨x, hx, he⟩ := green V t ht
  let u : V := ⟨x, hx⟩
  have le : hilb V (t + 2) ≤ hilb V (t + 1) :=
    finrank_le_finrank_of_surjective (step_onto (next_onto (x := u) he))
  refine ⟨le, fun hr => lt_of_le_of_ne le ?_⟩
  intro e
  exact hn (point_down hr ⟨x, hx, plateau (x := u) he e.symm hpos⟩)

include fd in
/-- If `V` has no point in degree `r` and `V ^ (2 * r) ≠ 0`, then `V ^ i` has dimension at least
`i + 1` for all `i ≤ r`. -/
private theorem hilb_lower {r : ℕ} (hn : ¬ PointAt V r) (hD : V ^ (2 * r) ≠ ⊥) :
    ∀ i ≤ r, i + 1 ≤ hilb V i := by
  have pos (j : ℕ) (hj : j ≤ 2 * r) : 0 < hilb V j := by
    have := fd j
    refine finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
    intro he
    apply hD
    rw [← Nat.add_sub_of_le hj, pow_add, he]
    exact zero_mul _
  intro i hi
  by_contra! hsmall
  cases i with
  | zero => exact (Nat.not_lt_of_ge (pos 0 (Nat.zero_le _))) hsmall
  | succ i =>
    have small (j : ℕ) (hj : i + 1 ≤ j) (hj' : j ≤ 2 * r) :
        hilb V j ≤ i + 1 ∧ (r ≤ j → hilb V j + j ≤ i + 1 + r) := by
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j hj ih =>
        obtain ⟨a, b⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        change j = t + 1 at ht
        subst j
        have ⟨c, d⟩ := decrease V fd hn (t := t) (by omega) (pos _ hj')
        change hilb V (t + 2) ≤ i + 1 ∧ (r ≤ t + 2 → hilb V (t + 2) + (t + 2) ≤ i + 1 + r)
        omega
    have := (small (2 * r) (by omega) le_rfl).2 (by omega)
    have := pos (2 * r) le_rfl
    omega

end Decrease

end Postulation

/-! ### Unique factorization in graded rings -/

/-- The polynomial ring `ℂ[x₀, …, x₄]`. -/
private abbrev Forms := MvPolynomial (Fin 5) ℂ

/-- The homogeneous coordinate ring `ℂ[x₀, …, x₄] / (f)`. -/
private abbrev Cone (f : Forms) := Forms ⧸ Ideal.span {f}

section Grading

variable {R : Type} [CommRing R] [IsDomain R]

/-- For a grading of `R` given by the map `s` that sends an element with components `xₙ` to
`∑ₙ xₙ Tⁿ`: the difference of the largest and the smallest degree of a component of `x`. -/
private def spread (s : R →+* Polynomial R) (x : R) : ℕ :=
  (s x).natDegree - (s x).natTrailingDegree

private lemma spread_mul {s : R →+* Polynomial R} (hs : Function.Injective s)
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : spread s (x * y) = spread s x + spread s y := by
  have h₁ : s x ≠ 0 := (map_ne_zero_iff s hs).mpr hx
  have h₂ : s y ≠ 0 := (map_ne_zero_iff s hs).mpr hy
  unfold spread
  rw [map_mul, Polynomial.natDegree_mul h₁ h₂, Polynomial.natTrailingDegree_mul h₁ h₂]
  have := (s x).natTrailingDegree_le_natDegree
  have := (s y).natTrailingDegree_le_natDegree
  omega

omit [IsDomain R] in
private lemma spread_monomial {s : R →+* Polynomial R} {x : R} {n : ℕ}
    (hx : x ≠ 0) (h : s x = Polynomial.monomial n x) : spread s x = 0 := by
  unfold spread
  rw [h, Polynomial.natDegree_monomial_eq n hx, Polynomial.natTrailingDegree_monomial hx,
    Nat.sub_self]

/-- Cancelling the top component of `b` against that of an `a` of no larger spread lowers the spread
of `b`. -/
private lemma spread_reduce {s : R →+* Polynomial R} (hs : Function.Injective s)
    (hl : ∀ x, s (s x).leadingCoeff = Polynomial.monomial (s x).natDegree (s x).leadingCoeff)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hw : spread s a ≤ spread s b)
    (hr : (s a).leadingCoeff * b - (s b).leadingCoeff * a ≠ 0) :
    spread s ((s a).leadingCoeff * b - (s b).leadingCoeff * a) < spread s b := by
  have A := (map_ne_zero_iff s hs).mpr ha
  have B := (map_ne_zero_iff s hs).mpr hb
  have U := Polynomial.leadingCoeff_ne_zero.mpr A
  have V := Polynomial.leadingCoeff_ne_zero.mpr B
  let p := s (s a).leadingCoeff * s b
  let q := s (s b).leadingCoeff * s a
  have A' := (map_ne_zero_iff s hs).mpr U
  have B' := (map_ne_zero_iff s hs).mpr V
  have p0 : p ≠ 0 := mul_ne_zero A' B
  have q0 : q ≠ 0 := mul_ne_zero B' A
  have r0 := (map_ne_zero_iff s hs).mpr hr
  rw [map_sub, map_mul, map_mul] at r0
  change p - q ≠ 0 at r0
  have dp : p.natDegree = (s a).natDegree + (s b).natDegree := by
    dsimp [p]
    rw [Polynomial.natDegree_mul A' B, hl, Polynomial.natDegree_monomial_eq _ U]
  have dq : q.natDegree = (s a).natDegree + (s b).natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_mul B' A, hl, Polynomial.natDegree_monomial_eq _ V, add_comm]
  have de : p.degree = q.degree := by
    rw [Polynomial.degree_eq_natDegree p0, Polynomial.degree_eq_natDegree q0, dp, dq]
  have lc : p.leadingCoeff = q.leadingCoeff := by
    dsimp [p, q]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hl, hl,
      Polynomial.leadingCoeff_monomial, Polynomial.leadingCoeff_monomial, mul_comm]
  have dr := Polynomial.degree_sub_lt_left de p0 lc
  rw [Polynomial.degree_eq_natDegree r0, Polynomial.degree_eq_natDegree p0, dp] at dr
  norm_cast at dr
  have tp : p.natTrailingDegree = (s a).natDegree + (s b).natTrailingDegree := by
    dsimp [p]
    rw [Polynomial.natTrailingDegree_mul A' B, hl, Polynomial.natTrailingDegree_monomial U]
  have tq : q.natTrailingDegree = (s b).natDegree + (s a).natTrailingDegree := by
    dsimp [q]
    rw [Polynomial.natTrailingDegree_mul B' A, hl, Polynomial.natTrailingDegree_monomial V]
  have ta := (s a).natTrailingDegree_le_natDegree
  have tb := (s b).natTrailingDegree_le_natDegree
  unfold spread at hw ⊢
  have tr : (s a).natDegree + (s b).natTrailingDegree ≤ (p - q).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree r0
    intro i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) (by omega),
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := q) (by omega), sub_zero]
  rw [map_sub, map_mul, map_mul]
  change (p - q).natDegree - (p - q).natTrailingDegree < _
  have := (p - q).natTrailingDegree_le_natDegree
  omega

/-- An irreducible element that is not homogeneous divides `b` if it divides `c * b` for a nonzero
homogeneous `c`. -/
private lemma cancel_pure [IsNoetherianRing R] {s : R →+* Polynomial R} (hs : Function.Injective s)
    (hp : ∀ x, Irreducible x → spread s x = 0 → Prime x)
    {a b c : R} (ha : Irreducible a) (hw : spread s a ≠ 0)
    (hc : c ≠ 0) (h : spread s c = 0) (hd : a ∣ c * b) : a ∣ b := by
  induction c using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hc rfl).elim
  | unit u hu => simpa only [hu.dvd_mul_left, hu.dvd_mul_right] using hd
  | mul c i hc' hi ih =>
    rw [spread_mul hs hi.ne_zero hc', Nat.add_eq_zero_iff] at h
    rw [mul_assoc] at hd
    apply ih hc' h.2
    apply ((hp i hi h.1).left_dvd_or_dvd_right_of_dvd_mul hd).resolve_left
    intro hia
    obtain ⟨z, hz⟩ := hi.dvd_symm ha hia
    have hz0 : z ≠ 0 := by rintro rfl; simp [hi.ne_zero] at hz
    have hiw := h.1
    rw [hz, spread_mul hs ha.ne_zero hz0] at hiw
    exact hw (Nat.add_eq_zero_iff.mp hiw).1

/-- A nonzero element of a prime ideal has an irreducible factor in the ideal, and its spread is no
larger. -/
private lemma irred_in_ideal [IsNoetherianRing R] {s : R →+* Polynomial R}
    (hs : Function.Injective s) {I : Ideal R} (hI : I.IsPrime) {x : R} (hx : x ∈ I) (h0 : x ≠ 0) :
    ∃ a ∈ I, Irreducible a ∧ spread s a ≤ spread s x := by
  induction x using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h0 rfl).elim
  | unit u hu => exact (hI.ne_top (I.eq_top_of_isUnit_mem hx hu)).elim
  | mul c i hc hi ih =>
    rw [spread_mul hs hi.ne_zero hc]
    rcases hI.mem_or_mem hx with h | h
    · exact ⟨i, h, hi, Nat.le_add_right _ _⟩
    · obtain ⟨a, ha, hir, hw⟩ := ih h hc
      exact ⟨a, ha, hir, hw.trans (Nat.le_add_left _ _)⟩

/-- A Noetherian graded domain whose homogeneous irreducible elements are prime is a unique
factorization domain. -/
private theorem graded_ufd [IsNoetherianRing R] (s : R →+* Polynomial R)
    (hs : Function.Injective s)
    (hl : ∀ x, s (s x).leadingCoeff = Polynomial.monomial (s x).natDegree (s x).leadingCoeff)
    (hp : ∀ x, Irreducible x → spread s x = 0 → Prime x) :
    UniqueFactorizationMonoid R := by
  classical
  rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
  intro I h0 hI
  have hex : ∃ n, ∃ x ∈ I, x ≠ (0 : R) ∧ spread s x = n := by
    obtain ⟨x, hx, hx0⟩ := I.ne_bot_iff.mp h0
    exact ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨x, hx, hx0, hxw⟩ := Nat.find_spec hex
  obtain ⟨a, ha, hir, hw⟩ := irred_in_ideal hs hI hx hx0
  refine ⟨a, ha, ?_⟩
  by_cases hwa : spread s a = 0
  · exact hp a hir hwa
  have hmin (b : R) (hb : b ∈ I) (hb0 : b ≠ 0) : spread s a ≤ spread s b :=
    hw.trans (hxw.le.trans (Nat.find_min' hex ⟨b, hb, hb0, rfl⟩))
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff s hs).mpr hir.ne_zero)
  suffices heq : I = Ideal.span {a} by
    exact (Ideal.span_singleton_prime hir.ne_zero).mp (heq ▸ hI)
  apply le_antisymm _ (I.span_singleton_le_iff_mem.mpr ha)
  intro b hb
  rw [Ideal.mem_span_singleton]
  induction b using (measure (spread s)).wf.induction with
  | h b ih =>
    by_cases hb0 : b = 0
    · rw [hb0]; exact dvd_zero _
    apply cancel_pure hs hp hir hwa hlead (spread_monomial hlead (hl a))
    rw [← dvd_sub_left (dvd_mul_left a (s b).leadingCoeff)]
    by_cases hr : (s a).leadingCoeff * b - (s b).leadingCoeff * a = 0
    · rw [hr]; exact dvd_zero _
    exact ih _ (spread_reduce hs hl hir.ne_zero hb0 (hmin b hb hb0) hr)
      (I.sub_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha))

omit [IsDomain R] in
private lemma eq_lead_of_spread_zero (s : R →+* Polynomial R) (hs : Function.Injective s)
    (hl : ∀ x, s (s x).leadingCoeff = Polynomial.monomial (s x).natDegree (s x).leadingCoeff)
    {x : R} (hx : spread s x = 0) : x = (s x).leadingCoeff := by
  apply hs
  rw [hl]
  ext i
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with heq
  · rw [← heq]; rfl
  · unfold spread at hx
    rcases lt_or_gt_of_ne heq with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)

end Grading

section Scale

variable {R : Type} [CommRing R] (q : Forms →+* R)

/-- The map `p ↦ ∑ₙ q(pₙ) Tⁿ`, where `pₙ` is the component of `p` of degree `n`. -/
private def scale : Forms →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp (q.comp C)) (fun i => Polynomial.X * Polynomial.C (q (X i)))

private lemma scale_pure {p : Forms} {n : ℕ} (hp : p.IsHomogeneous n) :
    scale q p = Polynomial.monomial n (q p) := by
  have e : eval₂Hom (Polynomial.C.comp (q.comp C)) (fun i => Polynomial.C (q (X i))) =
      Polynomial.C.comp q := by ext <;> simp
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
  change _ = Polynomial.X ^ n * (Polynomial.C.comp q) p
  rw [← e]
  simp only [scale, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr! 1 with x hx
  rw [hp.degree_eq_sum_deg_support hx, mul_left_comm]

private lemma eval_scale (p : Forms) : Polynomial.eval 1 (scale q p) = q p := by
  have e : (Polynomial.evalRingHom 1).comp (scale q) = q := by ext <;> simp [scale]
  exact DFunLike.congr_fun e p

/-- The coefficients of `scale q p` are images of forms. -/
private lemma scale_lift (p : Forms) (n : ℕ) :
    ∃ g : Forms, g.IsHomogeneous n ∧ (scale q p).coeff n = q g := by
  have e := sum_homogeneousComponent p
  rw [← e, map_sum, Polynomial.finsetSum_coeff]
  by_cases h : n ∈ Finset.range (p.totalDegree + 1)
  · refine ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [Finset.sum_eq_single_of_mem n h]
    · rw [scale_pure q (homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
    · intro i _ hi
      rw [scale_pure q (homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hi]
  · refine ⟨0, (homogeneousSubmodule (Fin 5) ℂ n).zero_mem, ?_⟩
    rw [map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [scale_pure q (homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (show i ≠ n from fun e => h (e ▸ hi))]

private lemma scale_lead (s : R →+* Polynomial R) (hq : Function.Surjective q)
    (h : ∀ p, s (q p) = scale q p) (x : R) :
    s (s x).leadingCoeff = Polynomial.monomial (s x).natDegree (s x).leadingCoeff := by
  obtain ⟨p, rfl⟩ := hq x
  rw [h]
  obtain ⟨g, hg, e⟩ := scale_lift q p (scale q p).natDegree
  rw [Polynomial.leadingCoeff, e, h, scale_pure q hg]

end Scale

/-! ### The coordinate ring is a domain -/

/-- The substitution of `0` for the first `k` variables. -/
private def truncateVars (k : ℕ) : Forms →+* Forms :=
  eval₂Hom C (fun i => if i.val < k then 0 else X i)

private lemma trunc_lt {k : ℕ} (hk : k < 5) :
    RingHom.ker (truncateVars k) < RingHom.ker (truncateVars (k + 1)) := by
  have hcomp : (truncateVars (k + 1)).comp (truncateVars k) = truncateVars (k + 1) := by
    ext x
    · simp [truncateVars]
    · by_cases h : x.val < k
      · simp [truncateVars, h, h.le]
      · simp [truncateVars, h]
  apply lt_of_le_not_ge
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    exact (DFunLike.congr_fun hcomp p).symm.trans (by simp [hp])
  · intro h
    have ht : X (⟨k, hk⟩ : Fin 5) ∈ RingHom.ker (truncateVars (k + 1)) := by
      simp [RingHom.mem_ker, truncateVars]
    have := h ht
    simp [RingHom.mem_ker, truncateVars, X_ne_zero] at this

private lemma trunc_height (k : ℕ) (hk : k ≤ 5) :
    (k : ℕ∞) ≤ (RingHom.ker (truncateVars k)).height := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := RingHom.ker_isPrime (truncateVars k)
    have := RingHom.ker_isPrime (truncateVars (k + 1))
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (by omega)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (trunc_lt hk))

/-- Fewer than five polynomials that vanish at the origin have another common zero. -/
private theorem exists_common_zero_of_finite (S : Set Forms) (hs : S.Finite) (hc : S.ncard < 5)
    (hz : ∀ p ∈ S, eval 0 p = 0) :
    ∃ v : Fin 5 → ℂ, v ≠ 0 ∧ ∀ p ∈ S, eval v p = 0 := by
  have hle : Ideal.span S ≤ RingHom.ker (eval (0 : Fin 5 → ℂ)) :=
    Ideal.span_le.mpr fun p hp => RingHom.mem_ker.mpr (hz p hp)
  have htop := ne_top_of_le_ne_top (RingHom.ker_isPrime _).ne_top hle
  have hu := Ideal.height_span_le_ncard_of_span_ne_top hs htop
  by_contra h
  have hlow : RingHom.ker (truncateVars 5) ≤ (Ideal.span S).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro p hp
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    have hv' : ∀ g ∈ S, eval v g = 0 := by
      simpa only [Set.mem_ofPred_eq, aeval_eq_eval] using hv
    have hv0 : v = 0 := by_contra fun hv0 => h ⟨v, hv0, hv'⟩
    have he : (eval (0 : Fin 5 → ℂ)).comp (truncateVars 5) = eval (0 : Fin 5 → ℂ) := by
      ext <;> simp [truncateVars]
    rw [aeval_eq_eval, hv0, ← he, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  have hl : (5 : ℕ∞) ≤ (Ideal.span S).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    apply le_iInf₂
    intro J hJ
    exact (trunc_height 5 le_rfl).trans (Ideal.height_mono
      (hlow.trans (hJ.isPrime.radical_le_iff.mpr hJ.le)))
  exact (not_le.mpr hc) (by exact_mod_cast hl.trans hu)

private theorem exists_common_zero {g h : Forms} (hg : eval 0 g = 0) (hh : eval 0 h = 0) :
    ∃ v : Fin 5 → ℂ, v ≠ 0 ∧ eval v g = 0 ∧ eval v h = 0 := by
  have hc : ({g, h} : Set Forms).ncard < 5 := by
    have := Set.ncard_insert_le g {h}
    simp only [Set.ncard_singleton] at this
    omega
  obtain ⟨v, hv, he⟩ := exists_common_zero_of_finite {g, h} (by simp) hc (by
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | heq
    · exact hg
    · rw [Set.mem_singleton_iff.mp heq]; exact hh)
  exact ⟨v, hv, he g (by simp), he h (by simp)⟩

/-- A factor of a nonzero form is a form. -/
private lemma pure_factor {g h : Forms} {d : ℕ} (hf : (g * h).IsHomogeneous d)
    (h0 : g * h ≠ 0) : ∃ n, g.IsHomogeneous n := by
  let s := scale (RingHom.id Forms)
  have hs : Function.Injective s :=
    (show Function.LeftInverse (Polynomial.eval 1) s from eval_scale (RingHom.id Forms)).injective
  have hl := scale_lead (RingHom.id Forms) s Function.surjective_id (fun _ => rfl)
  have hw : spread s (g * h) = 0 := spread_monomial h0 (scale_pure (RingHom.id Forms) hf)
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp h0
  rw [spread_mul hs hg hh, Nat.add_eq_zero_iff] at hw
  have he := eq_lead_of_spread_zero s hs hl hw.1
  obtain ⟨p, hp, heq⟩ := scale_lift (RingHom.id Forms) g (s g).natDegree
  have e : g = p := he.trans heq
  exact ⟨_, e.symm ▸ hp⟩

private lemma pure_nonunit_zero {p : Forms} {n : ℕ} (hp : p.IsHomogeneous n)
    (hp0 : p ≠ 0) (hu : ¬IsUnit p) : eval 0 p = 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    have e := homogeneousComponent_eq_self hp
    rw [homogeneousComponent_zero] at e
    have hn : p.coeff 0 ≠ 0 := fun hz => hp0 (by rw [← e, hz, map_zero])
    exact hu (e ▸ (isUnit_iff_ne_zero.mpr hn).map (C : ℂ →+* Forms))
  simpa [zero_pow hn] using hp.eval_smul 0 (0 : Fin 5 → ℂ)

/-- At a common zero of `g` and `h` the Hessian of `g * h` has rank at most two. -/
private lemma product_rank {g h : Forms} {v : Fin 5 → ℂ} (hg : eval v g = 0) (hh : eval v h = 0) :
    (hessianAt (g * h) v).rank ≤ 2 := by
  let u := fun i => eval v (pderiv i g)
  let w := fun i => eval v (pderiv i h)
  let A : Matrix (Fin 5) (Fin 2) ℂ := fun i => ![u i, w i]
  let B : Matrix (Fin 2) (Fin 5) ℂ := ![w, u]
  have e : hessianAt (g * h) v = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hessianAt, hg, hh, A, B, u, w, add_comm]
  rw [e]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

/-- A form with only finitely many nodes is not a product of two nonunits. -/
private lemma no_product {d : ℕ} {g h : Forms} (hf : (g * h).IsHomogeneous d)
    (h0 : g * h ≠ 0) (hn : HasOnlyFinitelyManyNodes (g * h)) : IsUnit g ∨ IsUnit h := by
  by_contra! hu
  obtain ⟨m, hmg⟩ := pure_factor hf h0
  obtain ⟨n, hnh⟩ := pure_factor (g := h) (h := g) (d := d)
    (by rwa [mul_comm]) (by rwa [mul_comm])
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp h0
  obtain ⟨v, hv, hv₁, hv₂⟩ := exists_common_zero (pure_nonunit_zero hmg hg hu.1)
    (pure_nonunit_zero hnh hh hu.2)
  let P := Projectivization.mk ℂ v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have e : P.rep = (c : ℂ) • v := hc.symm
  have e₁ : eval P.rep g = 0 := by rw [e, hmg.eval_smul, hv₁, mul_zero]
  have e₂ : eval P.rep h = 0 := by rw [e, hnh.eval_smul, hv₂, mul_zero]
  have hP : P ∈ singularLocus (g * h) := by
    intro i
    simp [e₁, e₂]
  have ht := product_rank e₁ e₂
  rw [hn.2 P hP] at ht
  omega

/-- The coordinate ring of a hypersurface of degree at least three with only finitely many nodes is
a domain. -/
private theorem isDomain_cone {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) : IsDomain (Cone f) := by
  have hpr : (Ideal.span {f}).IsPrime := by
    by_cases h0 : f = 0
    · rw [h0, Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance
    have hir : Irreducible f := by
      constructor
      · intro hu
        have hz := hf.eval_smul 0 (0 : Fin 5 → ℂ)
        have e : eval 0 f = 0 := by simpa [zero_pow (show d ≠ 0 by omega)] using hz
        exact (hu.map (eval 0)).ne_zero e
      · rintro a b rfl
        exact no_product hf h0 hn
    exact (Ideal.span_singleton_prime h0).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir)
  infer_instance

/-- The coordinate ring is a unique factorization domain if the classes of forms that are
irreducible are prime. -/
private theorem cone_ufd {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d) [IsDomain (Cone f)]
    (hp : ∀ (n : ℕ) (g : Forms), g.IsHomogeneous n →
      Irreducible (Ideal.Quotient.mk (Ideal.span {f}) g) →
      Prime (Ideal.Quotient.mk (Ideal.span {f}) g)) :
    UniqueFactorizationMonoid (Cone f) := by
  let q : Forms →+* Cone f := Ideal.Quotient.mk (Ideal.span {f})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hzero : ∀ p ∈ Ideal.span {f}, scale q p = 0 := by
    intro p h
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp h
    have e : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_mul, scale_pure q hf, e, map_zero, zero_mul]
  let s : Cone f →+* Polynomial (Cone f) := Ideal.Quotient.lift _ (scale q) hzero
  have h (p : Forms) : s (q p) = scale q p := rfl
  have hs : Function.Injective s := by
    suffices Function.LeftInverse (Polynomial.eval 1) s from this.injective
    intro x
    obtain ⟨p, rfl⟩ := hq x
    rw [h, eval_scale]
  have hl := scale_lead q s hq h
  apply graded_ufd s hs hl
  intro x hi hw
  have e := eq_lead_of_spread_zero s hs hl hw
  obtain ⟨p, rfl⟩ := hq x
  rw [h, Polynomial.leadingCoeff] at e
  obtain ⟨g, hg, eg⟩ := scale_lift q p (scale q p).natDegree
  rw [eg] at e
  rw [e] at hi ⊢
  exact hp _ g hg hi

/-! ### The nodes impose independent conditions -/

open Postulation Module

section Interpolation

/-- The points of `ℙ⁴(ℂ)`. -/
private abbrev PP := Projectivization ℂ (Fin 5 → ℂ)

/-- The forms of degree `n`. -/
private abbrev H (n : ℕ) := homogeneousSubmodule (Fin 5) ℂ n

private lemma finiteDimensional_H (n : ℕ) : FiniteDimensional ℂ (H n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg _ _ n)

private lemma dim_step {D E F : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (f : D →ₗ[ℂ] F) (g : D →ₗ[ℂ] E) (W : Submodule ℂ E) (u : E →ₗ[ℂ] E)
    (hu : Function.Injective u) (hf : LinearMap.ker g ≤ LinearMap.ker f)
    (h : ∀ x ∈ W, ∃ z, g z = u x ∧ f z = 0) :
    finrank ℂ (LinearMap.range f) + finrank ℂ W ≤ finrank ℂ (LinearMap.range g) := by
  let k := g.domRestrict (LinearMap.ker f)
  have ile : LinearMap.range (u.domRestrict W) ≤ LinearMap.range k := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, h0⟩ := h _ x.property
    exact ⟨⟨z, h0⟩, hz⟩
  have le := Submodule.finrank_mono ile
  rw [LinearMap.finrank_range_of_inj (show Function.Injective (u.domRestrict W) from
    fun x y hxy => Subtype.ext (hu hxy))] at le
  let j := Submodule.inclusion hf
  have hl : LinearMap.range j ≤ LinearMap.ker k := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  have lm := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hf)] at lm
  have := k.finrank_range_add_finrank_ker
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

variable {ι : Type}

/-- Evaluation at the representatives of the points `p i`. -/
private def EV (p : ι → PP) : Forms →ₐ[ℂ] (ι → ℂ) :=
  AlgHom.pi fun i => aeval (p i).rep

@[simp] private lemma ev_apply (p : ι → PP) (g : Forms) (i : ι) :
    EV p g i = eval (p i).rep g := by simp [EV, aeval_eq_eval]

/-- The image of the forms of degree `n` under `q`. -/
private def piece {A : Type} [CommRing A] [Algebra ℂ A] (q : Forms →ₐ[ℂ] A) (n : ℕ) :=
  (H n).map q.toLinearMap

private lemma piece_pow {A : Type} [CommRing A] [Algebra ℂ A] (q : Forms →ₐ[ℂ] A) (n : ℕ) :
    (piece q 1) ^ n = piece q n := by
  unfold piece H
  rw [← Submodule.map_pow, homogeneousSubmodule_one_pow]

private lemma piece_mem {A : Type} [CommRing A] [Algebra ℂ A] {q : Forms →ₐ[ℂ] A} {n : ℕ} {x : A} :
    x ∈ piece q n ↔ ∃ g : Forms, g.IsHomogeneous n ∧ q g = x := Iff.rfl

private lemma piece_fd {A : Type} [CommRing A] [Algebra ℂ A] (q : Forms →ₐ[ℂ] A) (n : ℕ) :
    FiniteDimensional ℂ ↥(piece q 1 ^ n) := by
  have := finiteDimensional_H n
  rw [piece_pow, piece, ← LinearMap.range_domRestrict]
  infer_instance

/-- If no unit vector is the evaluation of a form of degree `a + b`, the evaluations of the forms of
degree `a` and of degree `b` form spaces whose dimensions add up to at most the number of points. -/
private lemma upper_sum [Fintype ι] [DecidableEq ι] (p : ι → PP) (a b : ℕ)
    (hs : ∀ i, Pi.single i 1 ∉ piece (EV p) (a + b)) :
    finrank ℂ (piece (EV p) a) + finrank ℂ (piece (EV p) b) ≤ Fintype.card ι := by
  classical
  let W := piece (EV p) (a + b)
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun i => W.mkQ (Pi.single i 1)) (fun i => mt (Submodule.Quotient.mk_eq_zero W).mp (hs i))
  let ψ := φ.comp W.mkQ
  let T : (ι → ℂ) →ₗ[ℂ] Dual ℂ (ι → ℂ) :=
    (LinearMap.llcomp ℂ (ι → ℂ) (ι → ℂ) ℂ ψ).comp (LinearMap.mul ℂ (ι → ℂ))
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext i
    have e : ψ (x * Pi.single i 1) = 0 := DFunLike.congr_fun hx (Pi.single i 1)
    have hmul : x * Pi.single i 1 = x i • (Pi.single i 1 : ι → ℂ) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hmul, map_smul, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (hφ i)
  let U := piece (EV p) a
  let V := piece (EV p) b
  have le : LinearMap.range (T.domRestrict V) ≤ U.dualAnnihilator := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    obtain ⟨g, hg, rfl⟩ := piece_mem.mp hu
    obtain ⟨f, hf, he⟩ := piece_mem.mp v.property
    change φ (W.mkQ (v.val * EV p g)) = 0
    have hz : v.val * EV p g ∈ W := piece_mem.mpr ⟨g * f, hg.mul hf, by rw [map_mul, he, mul_comm]⟩
    exact (congrArg φ ((Submodule.Quotient.mk_eq_zero W).mpr hz)).trans (map_zero φ)
  have hl := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj (show Function.Injective (T.domRestrict V) from
    fun x y hxy => Subtype.ext (hinj hxy))] at hl
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.finrank_pi] at h
  exact (Nat.add_le_add_left hl _).trans_eq h

/-- The ideal generated by `L` and the forms that vanish at all points `p i`. -/
private def cut (p : ι → PP) (L : Forms) : Ideal Forms :=
  RingHom.ker (scale (EV p).toRingHom) ⊔ Ideal.span {L}

/-- The quotient map by `cut p L`. -/
private abbrev cutMap (p : ι → PP) (L : Forms) := Ideal.Quotient.mkₐ ℂ (cut p L)

private lemma cut_zero {p : ι → PP} {L g : Forms} {n : ℕ} (hg : g.IsHomogeneous n)
    (h : EV p g = 0) : cutMap p L g = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (show RingHom.ker (scale (EV p).toRingHom) ≤ cut p L from le_sup_left)
  rw [RingHom.mem_ker, scale_pure _ hg]
  change Polynomial.monomial n (EV p g) = 0
  rw [h, map_zero]

private lemma cut_linear (p : ι → PP) (L : Forms) : cutMap p L L = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (show Ideal.span {L} ≤ cut p L from le_sup_right) (Ideal.subset_span (by simp))

private lemma cut_rel {p : ι → PP} {L g : Forms} {n : ℕ} (hL : L.IsHomogeneous 1)
    (hg : g.IsHomogeneous (n + 1)) (h : cutMap p L g = 0) :
    ∃ z : Forms, z.IsHomogeneous n ∧ EV p g = EV p L * EV p z := by
  have hm : g ∈ cut p L := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
  let s := scale (EV p).toRingHom
  have eu : s u = 0 := RingHom.mem_ker.mp hu
  obtain ⟨z, hz, ez⟩ := scale_lift (EV p).toRingHom w n
  refine ⟨z, hz, ?_⟩
  have he : s (u + L * w) = Polynomial.monomial 1 (EV p L) * s w := by
    rw [map_add, eu, zero_add, map_mul]; exact congrArg (· * s w) (scale_pure _ hL)
  rw [show s (u + L * w) = Polynomial.monomial (n + 1) (EV p (u + L * w)) from
    scale_pure _ hg] at he
  have eh := congrArg (fun q : Polynomial (ι → ℂ) => q.coeff (n + 1)) he
  change (s w).coeff n = EV p z at ez
  simpa only [Polynomial.coeff_monomial_mul, Polynomial.coeff_monomial,
    Finsupp.single_eq_same, ez] using eh

/-- From degree `n` to degree `n + 1` the number of conditions that the points `p i` impose grows at
least by the dimension of the forms of degree `n + 1` modulo `cut p L`. -/
private lemma lower_step {p : ι → PP} {L : Forms} (hL : L.IsHomogeneous 1)
    (hne : ∀ i, EV p L i ≠ 0) (n : ℕ) :
    hilb (piece (cutMap p L) 1) (n + 1) + finrank ℂ (piece (EV p) n) ≤
      finrank ℂ (piece (EV p) (n + 1)) := by
  have := finiteDimensional_H (n + 1)
  let q := cutMap p L
  unfold hilb
  rw [piece_pow]
  change finrank ℂ (piece q (n + 1)) + _ ≤ _
  unfold piece
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  apply dim_step _ _ _ (LinearMap.mul ℂ _ (EV p L))
  · intro x y hxy
    exact funext fun i => mul_left_cancel₀ (hne i) (congrFun hxy i)
  · intro x hx
    exact cut_zero (show x.val.IsHomogeneous _ from x.property) hx
  · rintro _ ⟨z, rfl⟩
    refine ⟨⟨L * z.val, show (L * z.val).IsHomogeneous (n + 1) from
      by rw [add_comm]; exact hL.mul z.property⟩, map_mul (EV p) _ _, ?_⟩
    change q (L * z.val) = 0
    rw [map_mul, cut_linear, zero_mul]

/-- If the linear forms modulo `cut p L` have no point in degree `r` and their power `2 * r` is
nonzero, the points `p i` impose at least `(i + 1) * (i + 2) / 2` conditions on the forms of degree
`i ≤ r`. -/
private lemma lower_h [Finite ι] {p : ι → PP} {L : Forms} (hL : L.IsHomogeneous 1)
    (hne : ∀ i, EV p L i ≠ 0) {r : ℕ} (hn : ¬ PointAt (piece (cutMap p L) 1) r)
    (hD : (piece (cutMap p L) 1) ^ (2 * r) ≠ ⊥) :
    ∀ i ≤ r, (i + 1) * (i + 2) ≤ 2 * finrank ℂ (piece (EV p) i) := by
  have l := hilb_lower _ (piece_fd _) hn hD
  intro i hi
  induction i with
  | zero =>
    have : Nonempty ι := by
      by_contra! he
      apply hD
      rw [piece_pow]
      apply eq_bot_iff.mpr
      intro z hz
      obtain ⟨g, hg, rfl⟩ := piece_mem.mp hz
      exact (Submodule.mem_bot _).mpr (cut_zero hg (Subsingleton.elim ..))
    have h₁ : (1 : ι → ℂ) ∈ piece (EV p) 0 :=
      piece_mem.mpr ⟨1, isHomogeneous_one _ _, map_one _⟩
    have h₂ : piece (EV p) 0 ≠ ⊥ := (piece (EV p) 0).ne_bot_iff.mpr ⟨1, h₁, one_ne_zero⟩
    have ht : 0 < finrank ℂ (piece (EV p) 0) :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h₂)
    omega
  | succ i ih =>
    have step := lower_step hL hne i
    have hl := l (i + 1) hi
    have hr := ih (by omega)
    change (i + 1 + 1) * (i + 1 + 2) ≤ 2 * finrank ℂ (piece (EV p) (i + 1))
    nlinarith

/-- A point in degree `r` of the images of the linear forms comes from a nonzero `v ∈ ℂ⁵` at which
the forms of degree at most `r + 1` in the kernel of `q` vanish. -/
private lemma point_eval {A : Type} [CommRing A] [Algebra ℂ A] (q : Forms →ₐ[ℂ] A) {r : ℕ}
    (h : PointAt (piece q 1) r) :
    ∃ v : Fin 5 → ℂ, v ≠ 0 ∧ ∀ n ≤ r + 1, ∀ g : Forms, g.IsHomogeneous n →
      q g = 0 → eval v g = 0 := by
  obtain ⟨x, hx, φ, hφ, he⟩ := h
  let V := piece q 1
  have hX (i : Fin 5) : q (X i) ∈ V := piece_mem.mpr ⟨_, isHomogeneous_X ℂ i, rfl⟩
  choose v hv using fun i => he _ (hX i)
  have hlin (g : Forms) (hg : g ∈ H 1) (z : A) (hz : z ∈ V ^ r) :
      φ (q g * z) = eval v g * φ (x * z) := by
    rw [H, homogeneousSubmodule_one_eq_span_X] at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [eval_X]; exact hv i z hz
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb]
    | smul c a ha ih =>
      rw [map_smul, smul_mul_assoc, map_smul, ih, smul_eq_mul, smul_eq_C_mul,
        map_mul (eval v), eval_C, mul_assoc]
  have aux (n j : ℕ) (hj : n + j = r + 1) (g : Forms) (hg : g ∈ H n) :
      φ (q g * x ^ j) = eval v g * φ (x ^ (r + 1)) := by
    induction n generalizing j g with
    | zero =>
      rw [H, homogeneousSubmodule_zero] at hg
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hg
      rw [show j = r + 1 by omega, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      simp [algebraMap_eq]
    | succ n ih =>
      have hs : H (n + 1) = H 1 * H n := by
        unfold H
        rw [← homogeneousSubmodule_one_pow ℂ (n + 1), pow_succ', homogeneousSubmodule_one_pow]
      rw [hs] at hg
      induction hg using Submodule.mul_induction_on' with
      | add a _ b _ ha hb => simp only [map_add, add_mul, ha, hb]
      | mem_mul_mem a ha b hb =>
        have hm : q b ∈ V ^ n := by
          dsimp [V]; rw [piece_pow]; exact piece_mem.mpr ⟨b, hb, rfl⟩
        have ht := Submodule.mul_mem_mul hm (V.pow_mem_pow hx j)
        rw [← pow_add, show n + j = r by omega] at ht
        rw [map_mul q, map_mul (eval v), mul_assoc, hlin a ha _ ht, mul_left_comm x, ← pow_succ',
          ih (j + 1) (by omega) b hb, mul_assoc]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    obtain ⟨l, hl, hq⟩ := piece_mem.mp hx
    have e := aux 1 r (by omega) l hl
    have hz : eval v l = 0 := by rw [hv0]; simpa using hl.eval_smul 0 (0 : Fin 5 → ℂ)
    rw [hq, ← pow_succ', hz, zero_mul] at e
    exact hφ e
  · intro n hnr g hg hq
    have e := aux n (r + 1 - n) (by omega) g hg
    rw [hq, zero_mul, map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hφ

private lemma linear_as_form (u : Dual ℂ (Fin 5 → ℂ)) :
    ∃ L : Forms, L.IsHomogeneous 1 ∧ ∀ v, eval v L = u v := by
  let e := fun i : Fin 5 => (Pi.single i 1 : Fin 5 → ℂ)
  refine ⟨∑ i : Fin 5, C (u (e i)) * X i, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℂ i).C_mul _)
  intro v
  have he : (∑ i, v i • e i) = v := by
    ext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  calc
    _ = u (∑ i, v i • e i) := by simp [mul_comm]
    _ = u v := congrArg u he

/-- Some linear form vanishes at no point of a finite set. -/
private lemma avoid {S : Set PP} (hs : S.Finite) :
    ∃ L : Forms, L.IsHomogeneous 1 ∧ ∀ P ∈ S, eval P.rep L ≠ 0 := by
  have := hs.to_subtype
  obtain ⟨u, hu⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun i : S => i.val.rep) (fun i => i.val.rep_ne_zero)
  obtain ⟨L, hL, he⟩ := linear_as_form u
  exact ⟨L, hL, fun P hP => (he P.rep).symm ▸ hu ⟨P, hP⟩⟩

/-- Some linear form vanishes at `Q` and not at `P`. -/
private lemma separate_two {P Q : PP} (h : P ≠ Q) :
    ∃ L : Forms, L.IsHomogeneous 1 ∧ eval P.rep L ≠ 0 ∧ eval Q.rep L = 0 := by
  have hm : P.rep ∉ Submodule.span ℂ {Q.rep} := by
    intro hh
    have e := (Projectivization.mk_eq_mk_iff' ℂ P.rep Q.rep P.rep_ne_zero Q.rep_ne_zero).mpr
      (Submodule.mem_span_singleton.mp hh)
    rw [Projectivization.mk_rep, Projectivization.mk_rep] at e
    exact h e
  obtain ⟨u, hu, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
  obtain ⟨L, hL, hf⟩ := linear_as_form u
  refine ⟨L, hL, by rwa [hf], ?_⟩
  rw [hf]
  have ht : u Q.rep ∈ (Submodule.span ℂ {Q.rep}).map u :=
    Submodule.mem_map_of_mem (Submodule.subset_span (by simp))
  rwa [he, Submodule.mem_bot] at ht

/-- Let the `p i` be singular points of `f`. If `L` vanishes at no singular point, the linear forms
modulo `cut p L` have no point in degree `d - 2`: it would be a singular point at which `L`
vanishes. -/
private lemma not_pointAt {d : ℕ} {f L : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hL : L.IsHomogeneous 1) (ha : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0)
    (p : ι → PP) (hs : ∀ i, p i ∈ singularLocus f) :
    ¬PointAt (piece (cutMap p L) 1) (d - 2) := by
  intro h
  obtain ⟨v, hv, he⟩ := point_eval _ h
  have hz := he 1 (by omega) L hL (cut_linear _ _)
  let P := Projectivization.mk ℂ v hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have e : P.rep = (c : ℂ) • v := hc.symm
  apply ha P
  · intro i
    have hi : (pderiv i f).IsHomogeneous (d - 1) := hf.pderiv
    have hz' : EV p (pderiv i f) = 0 := by
      ext j; rw [ev_apply]; exact hs j i
    rw [e, hi.eval_smul, he _ (by omega) _ hi (cut_zero hi hz'), mul_zero]
  · rw [e, hL.eval_smul, hz, mul_zero]

/-- Some form of degree `n` vanishes at all points of `T` and not at `P`. -/
private def Sep (P : PP) (T : Finset PP) (n : ℕ) :=
  ∃ g : Forms, g.IsHomogeneous n ∧ eval P.rep g ≠ 0 ∧ ∀ Q ∈ T, eval Q.rep g = 0

open scoped Classical in
/-- If no form of degree `n` separates `P` from `T`, some `U ⊆ T` is minimal with this property. -/
private lemma min_bad {P : PP} {T : Finset PP} {n : ℕ} (h : ¬Sep P T n) :
    ∃ U ⊆ T, ¬Sep P U n ∧ ∀ Q ∈ U, Sep P (U.erase Q) n := by
  classical
  let B := T.powerset.filter (fun U => ¬Sep P U n)
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image B Finset.card ⟨T, by simp [B, h]⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hU
  refine ⟨U, Finset.mem_powerset.mp h₁, h₂, ?_⟩
  intro Q hQ
  by_contra hn
  have he := (Finset.erase_subset Q U).trans (Finset.mem_powerset.mp h₁)
  exact (Finset.card_erase_lt_of_mem hQ).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr he, hn⟩))

open scoped Classical in
/-- If no form of degree `2 * d - 5` separates the singular point `P` from the set `T` of singular
points, but some form separates it from `T` without `Q` for each `Q ∈ T`, then `f` has at least
`(d - 1) ^ 2` singular points. -/
private lemma bad_size {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {P : PP} (hP : P ∈ singularLocus f)
    {T : Finset PP} (hs : ∀ Q ∈ T, Q ∈ singularLocus f) (hp : P ∉ T)
    (h : ¬Sep P T (2 * d - 5)) (hm : ∀ Q ∈ T, Sep P (T.erase Q) (2 * d - 5)) :
    (d - 1) ^ 2 ≤ (singularLocus f).ncard := by
  classical
  let S := insert P T
  let p : ↥S → PP := Subtype.val
  have hs' : ∀ i, p i ∈ singularLocus f := by
    rintro ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hj
    · exact hP
    · exact hs i hj
  obtain ⟨L, hL, ha⟩ := avoid hn.1
  have hnv (i : ↥S) : EV p L i ≠ 0 := by rw [ev_apply]; exact ha _ (hs' i)
  have ht : T.Nonempty := by
    by_contra! ht
    apply h
    refine ⟨L ^ (2 * d - 5), by simpa using hL.pow (2 * d - 5), ?_, by simp [ht]⟩
    rw [map_pow]; exact pow_ne_zero _ (ha _ hP)
  have hw : ∀ i, Pi.single i 1 ∉ piece (EV p) ((d - 2) + (d - 3)) := by
    intro i hi
    rw [show d - 2 + (d - 3) = 2 * d - 5 by omega] at hi
    obtain ⟨z, hz, he⟩ := piece_mem.mp hi
    have eq (j : ↥S) : eval (p j).rep z = if j = i then 1 else 0 := by
      rw [← ev_apply, he, Pi.single_apply]
    let a : ↥S := ⟨P, Finset.mem_insert_self _ _⟩
    let b (Q : PP) (hq : Q ∈ T) : ↥S := ⟨Q, Finset.mem_insert_of_mem hq⟩
    apply h
    by_cases hiP : a = i
    · refine ⟨z, hz, ?_, fun Q hq => ?_⟩
      · change eval (p a).rep z ≠ 0
        rw [eq, ite_eq_left hiP]; exact one_ne_zero
      · have hne : b Q hq ≠ i := fun e => hp ((show Q = P from congrArg p (e.trans hiP.symm)) ▸ hq)
        exact (eq (b Q hq)).trans (ite_eq_right hne)
    have hiT := (Finset.mem_insert.mp i.property).resolve_left
      (fun e => hiP (Subtype.ext e.symm))
    obtain ⟨g, hg, hne, he'⟩ := hm _ hiT
    refine ⟨g - C (eval (p i).rep g) * z, hg.sub (hz.C_mul _), ?_, fun Q hq => ?_⟩
    · have e : eval P.rep z = 0 := (eq a).trans (ite_eq_right hiP)
      simpa [e] using hne
    · rw [map_sub, map_mul, eval_C]
      have e : eval Q.rep z = _ := eq (b Q hq)
      rw [e]; split_ifs with heq
      · rw [mul_one, ← heq]; exact sub_self _
      · rw [he' Q (Finset.mem_erase.mpr ⟨fun e => heq (Subtype.ext e), hq⟩), mul_zero, sub_zero]
  have hD : piece (cutMap p L) 1 ^ (2 * (d - 2)) ≠ ⊥ := by
    obtain ⟨Q, hQ⟩ := ht
    obtain ⟨g, hg, hnz, hval⟩ := hm Q hQ
    obtain ⟨l, hl, hlp, hlq⟩ := separate_two (show P ≠ Q from fun e => hp (e.symm ▸ hQ))
    intro hbot
    rw [piece_pow, show 2 * (d - 2) = 2 * d - 5 + 1 by omega] at hbot
    have hz : cutMap p L (g * l) ∈ piece (cutMap p L) (2 * d - 5 + 1) :=
      piece_mem.mpr ⟨_, hg.mul hl, rfl⟩
    rw [hbot, Submodule.mem_bot] at hz
    obtain ⟨z, hz', he⟩ := cut_rel hL (hg.mul hl) hz
    have eq (j : ↥S) : eval (p j).rep g * eval (p j).rep l =
        eval (p j).rep L * eval (p j).rep z := by
      simpa using congrFun he j
    apply h
    refine ⟨z, hz', ?_, fun R hR => ?_⟩
    · intro e
      have hh := eq ⟨P, Finset.mem_insert_self _ _⟩
      exact mul_ne_zero hnz hlp (hh.trans (by
        change eval P.rep L * eval P.rep z = 0; rw [e, mul_zero]))
    · have e : eval R.rep g * eval R.rep l = 0 := by
        by_cases hr : R = Q
        · rw [hr, hlq, mul_zero]
        · rw [hval R (Finset.mem_erase.mpr ⟨hr, hR⟩), zero_mul]
      exact (mul_eq_zero.mp ((eq ⟨R, Finset.mem_insert_of_mem hR⟩).symm.trans e)).resolve_left
        (ha R (hs R hR))
  have hlow := lower_h hL hnv (not_pointAt hd hf hL ha p hs') hD
  have h₁ := hlow (d - 2) le_rfl
  have h₂ := hlow (d - 3) (by omega)
  have h₃ := upper_sum p _ _ hw
  have h₄ : Fintype.card ↥S ≤ (singularLocus f).ncard := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => hs' ⟨x, hx⟩) hn.1
  have e₁ : d - 2 + 1 = d - 1 := by omega
  have e₂ : d - 3 + 1 = d - 2 := by omega
  rw [e₁, show d - 2 + 2 = d by omega] at h₁
  rw [e₂, show d - 3 + 2 = d - 1 by omega] at h₂
  nlinarith [show d + (d - 2) = 2 * (d - 1) by omega]

/-- The singular points of `f` impose independent conditions on the forms of degree `n`: for each of
them some form vanishes at all the others and not at it. -/
private def IndependentConditions (f : Forms) (n : ℕ) : Prop :=
  ∀ P ∈ singularLocus f, ∃ g : Forms, g.IsHomogeneous n ∧ eval P.rep g ≠ 0 ∧
    ∀ Q ∈ singularLocus f, Q ≠ P → eval Q.rep g = 0

/-- Fewer than `(d - 1) ^ 2` nodes impose independent conditions on the forms of degree
`2 * d - 5`. -/
private theorem independent_conditions {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hb : (singularLocus f).ncard < (d - 1) ^ 2) :
    IndependentConditions f (2 * d - 5) := by
  classical
  intro P hP
  let T := hn.1.toFinset.erase P
  by_cases h : Sep P T (2 * d - 5)
  · obtain ⟨g, hg, hne, hv⟩ := h
    exact ⟨g, hg, hne, fun Q hQ hQP => hv Q (by simp [T, hQ, hQP])⟩
  obtain ⟨U, hu, hb', hm⟩ := min_bad h
  exact (hb.not_ge (bad_size hd hf hn hP (T := U)
    (fun Q hQ => hn.1.mem_toFinset.mp (Finset.mem_of_mem_erase (hu hQ)))
    (fun hP' => (Finset.notMem_erase P _) (hu hP')) hb' hm)).elim

end Interpolation

/-! ### Homogeneous primes of height two -/

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma form_ne_zero {f : Forms} (hn : HasOnlyFinitelyManyNodes f) : f ≠ 0 := by
  rintro rfl
  let P := Projectivization.mk ℂ (1 : Fin 5 → ℂ) one_ne_zero
  have hP : P ∈ singularLocus 0 := fun i => by simp
  have h0 : hessianAt 0 P.rep = 0 := by ext; simp [hessianAt]
  have h := hn.2 P hP
  simp [h0] at h

/-- A form whose class is irreducible lies in a homogeneous prime of height two that contains
`f`. -/
private lemma surface_component {d n : ℕ} {f g : Forms} (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (hg : g.IsHomogeneous n) [IsDomain (Cone f)]
    (hi : Irreducible (Ideal.Quotient.mk (Ideal.span {f}) g)) :
    ∃ J : Ideal Forms, J.IsPrime ∧ J.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) ∧
      J.height = 2 ∧ f ∈ J ∧ g ∈ J := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have notop : Ideal.span {f, g} ≠ ⊤ := by
    intro ht
    have e := congrArg (Ideal.map q) ht
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hqf, Ideal.span_insert,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq, Ideal.map_top] at e
    exact hi.not_isUnit (Ideal.span_singleton_eq_top.mp e)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ notop
  obtain ⟨J, hJ, _⟩ := Ideal.exists_minimalPrimes_le hle
  have hj := hJ.isPrime
  have fj : f ∈ J := hJ.le (Ideal.subset_span (by simp))
  have gj : g ∈ J := hJ.le (Ideal.subset_span (by simp))
  refine ⟨J, hj, ?_, ?_, fj, gj⟩
  · rw [Ideal.IsHomogeneous.iff_eq]
    have hcore := Ideal.toIdeal_homogeneousCore_le (homogeneousSubmodule (Fin 5) ℂ) J
    apply le_antisymm hcore
    apply hJ.2 ⟨hj.homogeneousCore, ?_⟩ hcore
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hf⟩ fj,
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, hg⟩ gj⟩
  · apply le_antisymm
    · let S : Finset Forms := {f, g}
      have he : (S : Set Forms) = {f, g} := by simp [S]
      have hc : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := S)
        (p := J) (by rwa [he])).trans (by exact_mod_cast hc)
    · have := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {f})).mp
        (inferInstance : IsDomain (Cone f))
      have l : (⊥ : Ideal Forms) < Ideal.span {f} := bot_lt_iff_ne_bot.mpr
        (fun h => hf0 (Ideal.span_singleton_eq_bot.mp h))
      have r : Ideal.span {f} < J := lt_of_le_not_ge (J.span_singleton_le_iff_mem.mpr fj)
        (fun h => hi.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (h gj)))
      have hl := Ideal.height_add_one_le_of_lt_of_isPrime l
      rw [Ideal.height_bot, zero_add] at hl
      exact (show (2 : ℕ∞) = 1 + 1 by norm_num).le.trans
        ((add_le_add_left hl 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime r))

/-- If a prime that contains `g` is generated by `f` and one more element, then the irreducible
class of `g` is prime. -/
private lemma prime_of_surface {f g : Forms}
    (hi : Irreducible (Ideal.Quotient.mk (Ideal.span {f}) g))
    (J : Ideal Forms) (hj : J.IsPrime) (hg : g ∈ J) {a : Forms} (he : J = Ideal.span {f, a}) :
    Prime (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hle : RingHom.ker q ≤ J := by
    intro x hx
    rw [he, Ideal.span_insert]
    exact (show Ideal.span {f} ≤ Ideal.span {f} ⊔ Ideal.span {a} from le_sup_left)
      (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))
  have hp := Ideal.map_isPrime_of_surjective (f := q) Ideal.Quotient.mk_surjective hle
  have e : Ideal.map q J = Ideal.span {q a} := by
    rw [he, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hqf, Ideal.span_insert,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
  have hm : q g ∈ Ideal.map q J := Ideal.mem_map_of_mem q hg
  rw [e] at hp hm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  have hu := (hi.isUnit_or_isUnit hc).resolve_left
    (fun h => hp.ne_top (Ideal.span_singleton_eq_top.mpr h))
  rw [← Ideal.span_singleton_prime hi.ne_zero]
  change (Ideal.span {q g}).IsPrime
  rwa [hc, Ideal.span_singleton_mul_right_unit hu]

/-! ### The Jacobian ideal -/

section Jacobian

/-- The points of `ℂ⁵`. -/
private abbrev Vec5 := Fin 5 → ℂ

/-- The ideal generated by the partial derivatives of `f`. -/
private def jac (f : Forms) : Ideal Forms := Ideal.span (Set.range (fun i => pderiv i f))

/-- The ideal generated by the forms that vanish at `v`, hence on the line through `v`. -/
private def lineIdeal (v : Vec5) : Ideal Forms :=
  Ideal.span {g | (∃ n, IsHomogeneous g n) ∧ eval v g = 0}

/-- The linear combination `∑ᵢ aᵢ wᵢ`. -/
private def diffLin (w : Fin 5 → Forms) (a : Vec5) := ∑ i, C (a i) * w i

/-- The gradient of `g` at `v`. -/
private def grad (v : Vec5) (g : Forms) := fun i => eval v (pderiv i g)

/-- The substitution `xᵢ ↦ vᵢ l`: the restriction to the line through `v`, on which `l` is the
coordinate with value one at `v`. -/
private def onLine (v : Vec5) (l : Forms) : Forms →+* Forms := eval₂Hom C (fun i => C (v i) * l)

private lemma onLine_eval {v : Vec5} {l : Forms} (hl : eval v l = 1) (g : Forms) :
    eval v (onLine v l g) = eval v g := by
  have e : (eval v).comp (onLine v l) = eval v := by ext; all_goals simp [onLine, hl]
  exact DFunLike.congr_fun e g

private lemma onLine_zero {v : Vec5} (l : Forms) {n : ℕ} {g : Forms} (hg : IsHomogeneous g n)
    (h : eval v g = 0) : onLine v l g = 0 := by
  have e : (Polynomial.eval₂RingHom C l).comp (scale (eval v)) = onLine v l := by
    ext <;> simp [scale, onLine]
  rw [← e, RingHom.comp_apply, scale_pure _ hg, h, map_zero, map_zero]

private lemma euler_vanish {v : Vec5} {n : ℕ} {g : Forms} (hg : IsHomogeneous g n)
    (h : eval v g = 0) : ∑ i, grad v g i * v i = 0 := by
  have := congrArg (eval v) hg.sum_X_mul_pderiv
  simpa [grad, h, mul_comm] using this

/-- Up to the product of the ideals of the point `v` and of the line through it, `g` is the sum of
its restriction to the line and of its gradient at `v` applied to the forms `xᵢ - vᵢ l`. -/
private lemma approx_line {v : Vec5} {l : Forms} (hl : eval v l = 1) (h1 : l.IsHomogeneous 1)
    (g : Forms) :
    g - onLine v l g - diffLin (fun i => X i - C (v i) * l) (grad v g) ∈
      RingHom.ker (eval v) * lineIdeal v := by
  let w : Fin 5 → Forms := fun i => X i - C (v i) * l
  have hw (i) : w i ∈ lineIdeal v := Ideal.subset_span
    ⟨⟨1, (isHomogeneous_X ℂ i).sub (h1.C_mul _)⟩, by simp [w, hl]⟩
  let m := RingHom.ker (eval v)
  let I := lineIdeal v
  change g - onLine v l g - diffLin w (grad v g) ∈ m * I
  induction g using MvPolynomial.induction_on with
  | C a => simp [grad, diffLin, onLine]
  | add a b ha hb =>
    have e : diffLin w (grad v (a + b)) = diffLin w (grad v a) + diffLin w (grad v b) := by
      simp [grad, diffLin, add_mul, Finset.sum_add_distrib]
    rw [map_add, e, add_sub_add_comm, add_sub_add_comm]
    exact (m * I).add_mem ha hb
  | mul_X a i ha =>
    have e : diffLin w (grad v (a * X i)) =
        diffLin w (grad v a) * C (v i) + C (eval v a) * w i := by
      trans ∑ j, (C (grad v a j) * w j * C (v i) + if j = i then C (eval v a) * w i else 0)
      · apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j; simp [grad, pderiv_X]; ring
        · simp [grad, pderiv_X, hj, Ne.symm hj]; ring
      · simp [Finset.sum_add_distrib, diffLin, Finset.sum_mul]
    have ha' : diffLin w (grad v a) ∈ I := I.sum_mem fun j _ => I.mul_mem_left _ (hw j)
    have e₁ : X i - C (v i) ∈ m := RingHom.mem_ker.mpr (by simp)
    have e₂ : onLine v l a - C (eval v a) ∈ m := RingHom.mem_ker.mpr (by simp [onLine_eval hl])
    have ee := (m * I).add_mem ((m * I).mul_mem_left (X i) ha)
      ((m * I).add_mem (Ideal.mul_mem_mul e₁ ha') (Ideal.mul_mem_mul e₂ (hw i)))
    rw [map_mul, e, show onLine v l (X i) = C (v i) * l by simp [onLine]]
    convert ee using 1
    dsimp [w]; ring

/-- A nonzero vector at which the gradient of `f` vanishes represents a singular point, and the
Hessian there has rank at least four. -/
private lemma node_rank {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {v : Vec5} (hv : v ≠ 0)
    (hz : ∀ i, eval v (pderiv i f) = 0) :
    let P := Projectivization.mk ℂ v hv
    P ∈ singularLocus f ∧ 4 ≤ (hessianAt f v).rank := by
  intro P
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have e : P.rep = (c : ℂ) • v := hc.symm
  have hP : P ∈ singularLocus f := by
    intro i; rw [e, hf.pderiv.eval_smul, hz i, mul_zero]
  refine ⟨hP, ?_⟩
  rw [← hn.2 P hP, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hr : (hessianAt f P.rep).row i =
      (c.val ^ (d - 1 - 1)) • (hessianAt f v).row i := by
    funext j
    change eval P.rep (pderiv j (pderiv i f)) = _ * eval v _
    rw [e, hf.pderiv.pderiv.eval_smul]
  rw [hr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- At a node, the gradient of a form that vanishes there is a combination of the rows of the
Hessian of `f`. -/
private lemma grad_span {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    {v : Vec5} (hv : v ≠ 0) (hz : ∀ i, eval v (pderiv i f) = 0)
    (hr : 4 ≤ (hessianAt f v).rank) {n : ℕ} {g : Forms} (hg : g.IsHomogeneous n)
    (h : eval v g = 0) : grad v g ∈ Submodule.span ℂ (Set.range (hessianAt f v).row) := by
  let t : Vec5 →ₗ[ℂ] ℂ := {
    toFun := fun u => ∑ i, u i * v i
    map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  have hle : Submodule.span ℂ (Set.range (hessianAt f v).row) ≤ t.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact euler_vanish hf.pderiv (hz i)
  have he : 0 < finrank ℂ t.range := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (t.range.ne_bot_iff.mpr ⟨t (Pi.single i 1), ⟨_, rfl⟩, ?_⟩))
    simpa [t, Pi.single_apply] using hi
  have ht := t.finrank_range_add_finrank_ker
  rw [show finrank ℂ Vec5 = 5 by simp [Vec5]] at ht
  rw [Matrix.rank_eq_finrank_span_row] at hr
  have hker : finrank ℂ t.ker ≤ 4 := by omega
  rw [Submodule.eq_of_le_of_finrank_le hle (hker.trans hr)]
  exact euler_vanish hg h

/-- At a node, the partial derivatives of `f` generate the ideal of the line up to its product with
the ideal of the point. -/
private lemma line_le {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    {v : Vec5} (hv : v ≠ 0) (hz : ∀ i, eval v (pderiv i f) = 0)
    (hr : 4 ≤ (hessianAt f v).rank) :
    lineIdeal v ≤ jac f ⊔ RingHom.ker (eval v) * lineIdeal v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let l : Forms := C (v i)⁻¹ * X i
  have h1 : l.IsHomogeneous 1 := (isHomogeneous_X ℂ i).C_mul _
  have hl : eval v l = 1 := by simp [l, hi]
  let w : Fin 5 → Forms := fun i => X i - C (v i) * l
  let J := jac f ⊔ RingHom.ker (eval v) * lineIdeal v
  have aux {g : Forms} {n : ℕ} (hg : IsHomogeneous g n) (h0 : eval v g = 0) :
      g - diffLin w (grad v g) ∈ J := by
    have h := approx_line hl h1 g
    rw [onLine_zero l hg h0, sub_zero] at h
    exact (show RingHom.ker (eval v) * lineIdeal v ≤ J from le_sup_right) h
  have hw (a : Vec5) (ha : a ∈ Submodule.span ℂ (Set.range (hessianAt f v).row)) :
      diffLin w a ∈ J := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      have hj : pderiv j f ∈ J := (show jac f ≤ J from le_sup_left) (Ideal.subset_span ⟨j, rfl⟩)
      have hh := J.sub_mem hj (aux hf.pderiv (hz j))
      rw [sub_sub_cancel] at hh
      exact hh
    | zero => simp [diffLin]
    | add a b _ _ ha hb => simpa [diffLin, add_mul, Finset.sum_add_distrib] using J.add_mem ha hb
    | smul c a _ ha => simpa [diffLin, mul_assoc, Finset.mul_sum] using J.mul_mem_left (C c) ha
  apply Ideal.span_le.mpr
  rintro g ⟨⟨n, hg⟩, hz'⟩
  have he := J.add_mem (aux hg hz') (hw _ (grad_span hf hv hz hr hg hz'))
  rwa [sub_add_cancel] at he

/-- If the form `g` vanishes at all nodes and `L` at the origin, some power of `L` multiplies `g`
into the Jacobian ideal. -/
private lemma jacobian_saturation {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {n : ℕ} {g : Forms} (hg : g.IsHomogeneous n)
    (hz : ∀ P ∈ singularLocus f, eval P.rep g = 0) (L : Forms) (hL : eval 0 L = 0) :
    ∃ k : ℕ, L ^ k * g ∈ jac f := by
  let B : Ideal Forms := (jac f).colon (Ideal.span {g} : Ideal Forms)
  have hle : jac f ≤ B := fun a ha =>
    Ideal.mem_colon_span_singleton.mpr ((jac f).mul_mem_right g ha)
  suffices h : L ∈ B.radical by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Ideal.mem_colon_span_singleton.mp hk⟩
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  apply mem_vanishingIdeal_iff.mpr
  intro v h
  rw [aeval_eq_eval]
  have he : ∀ z ∈ B, eval v z = 0 := by simpa only [mem_zeroLocus_iff, aeval_eq_eval] using h
  by_cases hv : v = 0
  · exact hv.symm ▸ hL
  have hsing (i) : eval v (pderiv i f) = 0 := he _ (hle (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨hP, hr⟩ := node_rank hf hn hv hsing
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have hv0 := hz _ hP
  rw [← hc, Units.smul_def, hg.eval_smul] at hv0
  have hg0 : eval v g = 0 := (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero _ c.ne_zero)
  have hmem : g ∈ lineIdeal v := Ideal.subset_span ⟨⟨n, hg⟩, hg0⟩
  have hs := line_le hf hv hsing hr
  rw [← Ideal.smul_eq_mul] at hs
  obtain ⟨u, hu, hu'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (isNoetherian_def.mp inferInstance (lineIdeal v)) le_rfl hs
  have hb : u ∈ B := Ideal.mem_colon_span_singleton.mpr
    (hu' (Submodule.smul_mem_pointwise_smul _ _ _ hmem))
  rw [RingHom.mem_ker, map_sub, he u hb, map_one] at hu
  simp at hu

/-- Let the nodes impose independent conditions on the forms of degree `2 * d - 5`, and let the
linear form `L` vanish at none of them. Then every form of larger degree is a multiple of `L`, up to
the Jacobian ideal and after multiplication by a power of `L`. -/
private lemma jacobian_reduction {d : ℕ} {f L : Forms} (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    (hL : L.IsHomogeneous 1) (ha : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0)
    {n : ℕ} (hdeg : 2 * d - 5 ≤ n) {g : Forms} (hg : g.IsHomogeneous (n + 1)) :
    ∃ h : Forms, h.IsHomogeneous n ∧ ∃ k : ℕ, L ^ k * (g - L * h) ∈ jac f := by
  classical
  let T := singularLocus f
  let : Fintype T := hn.1.fintype
  choose b hb hb' hb'' using fun i : T => hind i.val i.property
  let m := n - (2 * d - 5)
  let F (i : T) : Forms := b i * L ^ m
  have hF (i : T) : (F i).IsHomogeneous n := by
    have e : 2 * d - 5 + 1 * m = n := by dsimp [m]; omega
    simpa only [e] using (hb i).mul (hL.pow m)
  let a (i : T) : ℂ := eval i.val.rep g / (eval i.val.rep L * eval i.val.rep (F i))
  let h := ∑ i : T, C (a i) * F i
  have hh : h.IsHomogeneous n := IsHomogeneous.sum _ _ _ fun i _ => (hF i).C_mul _
  refine ⟨h, hh, jacobian_saturation hf hn (hg.sub ?_) ?_ L ?_⟩
  · simpa only [add_comm 1 n] using hL.mul hh
  · intro P hP
    let i : T := ⟨P, hP⟩
    have he : eval P.rep h = a i * eval P.rep (F i) := by
      unfold h
      rw [map_sum, Fintype.sum_eq_single i, map_mul, eval_C]
      intro j hj
      have e := hb'' j P hP (fun h => hj (Subtype.ext h.symm))
      simp [F, e]
    have hne : eval P.rep L * eval P.rep (F i) ≠ 0 :=
      mul_ne_zero (ha P hP) (by
        dsimp [F]; rw [map_mul, map_pow]
        exact mul_ne_zero (hb' i) (pow_ne_zero _ (ha P hP)))
    rw [map_sub, map_mul, he, mul_left_comm, sub_eq_zero]
    exact (div_mul_cancel₀ (eval P.rep g) hne).symm
  · simpa using hL.eval_smul 0 (0 : Vec5)

end Jacobian

/-! ### Relations with the Jacobian ideal modulo four forms -/

section Determinants

open RingTheory.Sequence

/-- Powers of the variables form a weakly regular sequence. -/
private lemma pow_regular (k : Fin 5 → ℕ) :
    IsWeaklyRegular Forms (List.ofFn fun i => (X i : Forms) ^ k i) := by
  rw [isWeaklyRegular_iff]
  intro i hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  let j : Fin 5 := ⟨i, by simpa using hi⟩
  let e (t : Fin 5) := Finsupp.single t (k t)
  let s := e '' {t : Fin 5 | t.val < i}
  let u := fun m : Fin 5 →₀ ℕ => (monomial m (1 : ℂ) : Forms)
  have he : Ideal.ofList ((List.ofFn fun t => (X t : Forms) ^ k t).take i) =
      Ideal.span (u '' s) := by
    apply congrArg Ideal.span
    rw [show s = _ from rfl, Set.image_image]
    ext g
    change g ∈ (List.ofFn fun t => (X t : Forms) ^ k t).take i ↔ _
    rw [List.mem_take_iff_getElem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [List.length_ofFn, lt_min_iff] at ha
      exact ⟨⟨a, ha.2⟩, ha.1, by rw [List.getElem_ofFn, X_pow_eq_monomial]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.val, by simpa using And.intro (show a.val < i from ha) a.isLt,
        by rw [List.getElem_ofFn, X_pow_eq_monomial]⟩
  rw [he, ← Ideal.one_eq_top, smul_eq_mul, mul_one, mem_ideal_span_monomial_image] at hp ⊢
  have e₁ : (List.ofFn fun t => (X t : Forms) ^ k t)[i] = u (e j) := by
    rw [List.getElem_ofFn, X_pow_eq_monomial]
  rw [e₁, smul_eq_mul] at hp
  intro m hm
  have hm' : e j + m ∈ (u (e j) * p).support := by
    dsimp [u]
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hm
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hp _ hm'
  have hne : a ≠ j := fun heq => by subst a; exact lt_irrefl i ha
  refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
  rw [Finsupp.single_le_iff]
  rw [Finsupp.single_le_iff] at h
  simpa [e, Finsupp.single_apply, hne, hne.symm] using h

/-- If the origin is the only common zero of five polynomials, their ideal contains a weakly regular
sequence of length five. -/
private lemma regular5 (F : Fin 5 → Forms)
    (hz : ∀ v : Vec5, (∀ i, eval v (F i) = 0) → v = 0) :
    ∃ y : Fin 5 → Forms, IsWeaklyRegular Forms (List.ofFn y) ∧
      ∀ i, y i ∈ Ideal.span (Set.range F) := by
  let I := Ideal.span (Set.range F)
  have hx (i : Fin 5) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    have he (j) : eval v (F j) = 0 := by
      rw [← aeval_eq_eval]; exact (mem_zeroLocus_iff.mp hv) _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [aeval_eq_eval, eval_X, hz v he]; rfl
  choose k hk using show ∀ i, ∃ n : ℕ, (X i : Forms) ^ n ∈ I from hx
  exact ⟨_, pow_regular k, hk⟩

/-- Five forms of degrees `w i + 1` are the products of the variables with a matrix whose
determinant is a form of degree `∑ i, w i`. -/
private lemma matrix_of_forms (F : Fin 5 → Forms) (w : Fin 5 → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (w i + 1)) :
    ∃ M : Matrix (Fin 5) (Fin 5) Forms, (∀ i, F i = ∑ j, M i j * X j) ∧
      M.det.IsHomogeneous (∑ i, w i) := by
  let M : Matrix (Fin 5) (Fin 5) Forms := fun i j =>
    C ((↑(w i + 1) : ℂ)⁻¹) * pderiv j (F i)
  refine ⟨M, ?_, Matrix.isHomogeneous_det_of_row M w ?_⟩
  · intro i
    have e := (hF i).sum_X_mul_pderiv
    have hn : ((w i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      F i = C ((↑(w i + 1) : ℂ)⁻¹) * ((w i + 1) • F i) := by
        rw [nsmul_eq_mul, ← map_natCast (C : ℂ →+* Forms), ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hn, map_one, one_mul]
      _ = _ := by rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp [M]; ring
  · intro i j
    have h : (pderiv j (F i)).IsHomogeneous (w i) := by simpa using (hF i).pderiv (i := j)
    exact h.C_mul _

/-- The component of degree `d` of a multiple of the form `a` of degree `m` is a multiple of `a` by
a form of degree `d - m`. -/
private lemma degree_piece {a : Forms} {m : ℕ} (ha : a.IsHomogeneous m) (p : Forms) (d : ℕ) :
    ∃ b : Forms, b.IsHomogeneous (d - m) ∧
      (scale (RingHom.id Forms) (p * a)).coeff d = b * a := by
  rw [map_mul, scale_pure _ ha, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, RingHom.id_apply]
  by_cases h : m ≤ d
  · obtain ⟨b, hb, he⟩ := scale_lift (RingHom.id Forms) p (d - m)
    exact ⟨b, hb, by simp only [h, ↓reduceIte, he, RingHom.id_apply]⟩
  · exact ⟨0, isHomogeneous_zero _ _ _, by simp [h]⟩

/-- If the form `a` lies in `I + (b)` for a homogeneous ideal `I` and a form `b` of larger degree,
it lies in `I`. -/
private lemma drop_high_term {I : Ideal Forms}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ))
    {a b : Forms} {n m : ℕ} (ha : a.IsHomogeneous n) (hb : b.IsHomogeneous m) (hlt : n < m)
    (h : a ∈ I ⊔ Ideal.span {b}) : a ∈ I := by
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp h
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have he : homogeneousComponent n (b * z) = 0 := by
    rw [← sum_homogeneousComponent z, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [homogeneousComponent_of_mem (hb.mul (homogeneousComponent_isHomogeneous i z)),
      ite_eq_right (by omega)]
  have ht := congrArg (homogeneousComponent n) e
  rw [map_add, he, add_zero, homogeneousComponent_eq_self ha] at ht
  exact ht ▸ homogeneousComponent_mem_of_mem hI hu n

/-- Let the origin be the only common zero of the five forms `F i` of degrees `w i + 1`. A form of
degree less than `∑ i, w i` lies in their ideal if its products with the variables do. -/
private lemma socle_lower (F : Fin 5 → Forms) (w : Fin 5 → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (w i + 1))
    (hz : ∀ v : Vec5, (∀ i, eval v (F i) = 0) → v = 0)
    {n : ℕ} {a : Forms} (ha : a.IsHomogeneous n) (hn : n < ∑ i, w i)
    (hx : ∀ i, a * X i ∈ Ideal.span (Set.range F)) : a ∈ Ideal.span (Set.range F) := by
  obtain ⟨M, he, hm⟩ := matrix_of_forms F w hF
  have eq := (Ideal.colon_span_eq_sup_span_det_of_isWeaklyRegular X F M he (regular5 F hz)).1
  have hi : (Ideal.span (Set.range F)).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hF i⟩
  apply drop_high_term hi ha hm hn
  rw [← eq, Ideal.colon_span, Submodule.mem_colon]
  rintro _ ⟨i, rfl⟩
  exact hx i

/-- Let the origin be the only common zero of the five forms `F i` of degrees `w i + 1`. A form of
degree at most `∑ i, w i - t` lies in their ideal if its products with the forms of degree `t`
do. -/
private lemma detect_ci (F : Fin 5 → Forms) (w : Fin 5 → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (w i + 1))
    (hz : ∀ v : Vec5, (∀ i, eval v (F i) = 0) → v = 0)
    {n t : ℕ} {a : Forms} (ha : a.IsHomogeneous n) (hn : n + t ≤ ∑ i, w i)
    (hx : ∀ z : Forms, z.IsHomogeneous t → a * z ∈ Ideal.span (Set.range F)) :
    a ∈ Ideal.span (Set.range F) := by
  induction t generalizing a n with
  | zero => simpa using hx 1 (isHomogeneous_one _ _)
  | succ t ih =>
    apply socle_lower F w hF hz ha (by omega)
    intro i
    apply ih (ha.mul (isHomogeneous_X ℂ i)) (by omega)
    intro z hz'
    rw [mul_assoc]
    exact hx _ (by rw [add_comm]; exact (isHomogeneous_X ℂ i).mul hz')

/-- The five forms `L ^ (r + 1), B 0, …, B 3`. -/
private abbrev thick (L : Forms) (B : Fin 4 → Forms) (r : ℕ) : Fin 5 → Forms :=
  Fin.cons (L ^ (r + 1)) B

private lemma thick_zero {L : Forms} {B : Fin 4 → Forms}
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (B i) = 0) → v = 0) (r : ℕ)
    (v : Vec5) (h : ∀ i, eval v (thick L B r i) = 0) : v = 0 := by
  apply hz
  · have hh : eval v (L ^ (r + 1)) = 0 := h 0
    rw [map_pow] at hh
    exact by_contra (fun he => pow_ne_zero _ he hh)
  · intro i; simpa [thick] using h i.succ

/-- If `L ^ k * b` lies in the ideal of the four forms `B i`, then `b` lies in the ideal of the five
forms `thick L B r`. -/
private lemma cancel_thick {L : Forms} {B : Fin 4 → Forms}
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (B i) = 0) → v = 0)
    (r k : ℕ) {b : Forms} (hb : L ^ k * b ∈ Ideal.span (Set.range B)) :
    b ∈ Ideal.span (Set.range (thick L B r)) := by
  let M : Matrix (Fin 5) (Fin 5) Forms := (1 : Matrix (Fin 5) (Fin 5) Forms).updateRow 0
    (L ^ k • (1 : Matrix (Fin 5) (Fin 5) Forms) 0)
  have he : ∀ i, thick L B (r + k) i = ∑ j, M i j * thick L B r j := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp [M, Matrix.one_apply, thick, show r + k + 1 = k + (r + 1) by omega,
        pow_add]
    | succ i => simp [M, Matrix.one_apply]
  have hc := (Ideal.colon_span_eq_sup_span_det_of_isWeaklyRegular _ _ M he
    (regular5 _ (thick_zero hz _))).2
  have hdet : M.det = L ^ k := by simp [M, Matrix.det_updateRow_smul]
  rw [← hc, Ideal.mem_colon_span_singleton, hdet, mul_comm, thick, Fin.range_cons,
    Ideal.span_insert]
  exact (show Ideal.span (Set.range B) ≤ _ ⊔ Ideal.span (Set.range B) from le_sup_right) hb

/-- Let the nodes impose independent conditions on the forms of degree `2 * d - 5`, let the linear
form `L` vanish at none of them, and let the origin be the only common zero of `L` and four forms
`B i` of degrees `w i + 1`. A form that multiplies the Jacobian ideal into the ideal of the `B i`
lies in this ideal, if its degree is at most `∑ i, w i - (2 * d - 4)`. -/
private theorem polar_test {d : ℕ} {f L : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    (hL : L.IsHomogeneous 1) (ha : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0)
    {B : Fin 4 → Forms} {w : Fin 4 → ℕ} (hB : ∀ i, (B i).IsHomogeneous (w i + 1))
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (B i) = 0) → v = 0)
    {n : ℕ} {a : Forms} (hdeg : a.IsHomogeneous n) (hw : n + (2 * d - 4) ≤ ∑ i, w i)
    (h : ∀ b ∈ jac f, a * b ∈ Ideal.span (Set.range B)) : a ∈ Ideal.span (Set.range B) := by
  let I := Ideal.span (Set.range B)
  have hi : I.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hB i⟩
  have hp : (L ^ (n + 1)).IsHomogeneous (n + 1) := by simpa using hL.pow (n + 1)
  apply drop_high_term hi hdeg hp (Nat.lt_succ_self _)
  rw [sup_comm, ← Ideal.span_insert, ← Fin.range_cons]
  let u : Fin 5 → ℕ := Fin.cons n w
  have ht : ∀ i, (thick L B n i).IsHomogeneous (u i + 1) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => simpa [thick, u] using hB i
  apply detect_ci _ u ht (thick_zero hz n) (t := 2 * d - 4 + n) hdeg
  · rw [Fin.sum_univ_succ]; simp [u]; omega
  suffices aux : ∀ r, ∀ z : Forms, z.IsHomogeneous (2 * d - 4 + r) →
      a * z ∈ Ideal.span (Set.range (thick L B r)) from aux n
  intro r
  induction r with
  | zero =>
    intro z hzo
    rw [show 2 * d - 4 + 0 = 2 * d - 5 + 1 by omega] at hzo
    obtain ⟨g, _, k, hk⟩ := jacobian_reduction hf hn hind hL ha le_rfl hzo
    have h₁ := h _ hk
    rw [mul_left_comm] at h₁
    have h₂ := cancel_thick hz 0 k h₁
    rw [mul_sub] at h₂
    rw [← sub_add_cancel (a * z) (a * (L * g))]
    refine Submodule.add_mem _ h₂ ?_
    rw [mul_left_comm, thick, Fin.range_cons, Ideal.span_insert, pow_one]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  | succ r ih =>
    intro z hzo
    rw [← Nat.add_assoc] at hzo
    obtain ⟨g, hg, k, hk⟩ := jacobian_reduction hf hn hind hL ha (by omega) hzo
    have h₁ := h _ hk
    rw [mul_left_comm] at h₁
    have h₂ := cancel_thick hz (r + 1) k h₁
    rw [mul_sub] at h₂
    rw [← sub_add_cancel (a * z) (a * (L * g))]
    refine Submodule.add_mem _ h₂ ?_
    have hg' := ih g hg
    rw [thick, Fin.range_cons, Ideal.span_insert] at hg' ⊢
    obtain ⟨p, hp', q, hq, e⟩ := Submodule.mem_sup.mp hg'
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hp'
    rw [mul_left_comm, ← e, mul_add]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr ⟨t, by ring⟩,
      _, I.mul_mem_left L hq, rfl⟩

end Determinants

/-! ### Lifting transition functions to all powers of `f` -/

section Descent

/-- The indices of four forms `s i`. The patch `i` is the set on which `s i` does not vanish. -/
private abbrev Patch := Fin 4

/-- Polynomials indexed by pairs of patches. -/
private abbrev PairData := Patch → Patch → Forms

/-- Polynomials indexed by triples of patches. -/
private abbrev TripleData := Patch → Patch → Patch → Forms

/-- The differential of the Koszul complex of `s`, from pairs to triples. -/
private def del2 (s : Patch → Forms) (W : PairData) (i j k : Patch) : Forms :=
  s i * W j k - s j * W i k + s k * W i j

/-- The differential of the Koszul complex of `s`, from triples to quadruples. -/
private def del3 (s : Patch → Forms) (Cq : TripleData) (i j k l : Patch) : Forms :=
  s i * Cq j k l - s j * Cq i k l + s k * Cq i j l - s l * Cq i j k

/-- The quotients `T i j / s j` are transition functions modulo `g`: the difference of
`T i j * T j k` and `s j * T i k` is `g * E i j k`. -/
private def CocycleMod (s : Patch → Forms) (T : PairData) (E : TripleData) (g : Forms) :=
  ∀ i j k, T i j * T j k - s j * T i k = g * E i j k

/-- The error `E` of the cocycle condition, multiplied by `T k i`. -/
private def defect (T : PairData) (E : TripleData) : TripleData := fun i j k => T k i * E i j k

/-- The obstruction to correcting transition functions modulo `f ^ (m + 1)` with error `E` to
transition functions modulo `f ^ (m + 2)`. -/
private def obstruction (E : TripleData) (f : Forms) (m : ℕ) : Forms :=
  f ^ m * (E 2 3 0 * E 0 1 2 - E 3 0 1 * E 1 2 3)

private lemma del_defect {s : Patch → Forms} {T : PairData} {E : TripleData} {g : Forms}
    (hg : g ≠ 0) (ht : CocycleMod s T E g) (i j k l : Patch) :
    del3 s (defect T E) i j k l = g * (E k l i * E i j k - E l i j * E j k l) := by
  have e : E i j k * T k l - T i j * E j k l + s j * E i k l - s k * E i j l = 0 := by
    apply mul_left_cancel₀ hg
    linear_combination -(T k l) * ht i j k + T i j * ht j k l - s j * ht i k l + s k * ht i j l
  unfold del3 defect
  linear_combination -(T l i) * e + E i j k * ht k l i - E j k l * ht l i j

/-- The derivative of the cocycle condition: a partial derivative of `g` times the defect is the sum
of a coboundary and of a multiple of `g`. -/
private lemma deriv_defect {s : Patch → Forms} {T : PairData} {E : TripleData} {g : Forms}
    (ht : CocycleMod s T E g) (hd : ∀ i, T i i = s i) (x : Fin 5) :
    ∃ (W : PairData) (U : TripleData), ∀ i j k,
      pderiv x g * defect T E i j k = del2 s W i j k + g * U i j k := by
  let D := pderiv x (σ := Fin 5) (R := ℂ)
  let W : PairData := fun i j => D (T i j) * T j i - D (s i) * s j
  let U : TripleData := fun i j k =>
    D (T i j) * E j k i + D (T j k) * E k i j - D (s j) * E i k i - D (E i j k) * T k i
  refine ⟨W, U, fun i j k => ?_⟩
  have hr := congrArg D (ht i j k)
  dsimp [D] at hr
  simp only [map_sub, pderiv_mul] at hr
  have hdiag := ht i k i
  rw [hd] at hdiag
  dsimp [D, defect, W, U, del2]
  linear_combination -T k i * hr + pderiv x (T i j) * ht j k i +
    pderiv x (T j k) * ht k i j - pderiv x (s j) * hdiag

/-- Modulo the forms `s i`, the partial derivatives of `f` annihilate the obstruction. -/
private lemma obstruction_gradient {s : Patch → Forms} {T : PairData} {E : TripleData}
    {f : Forms} {m : ℕ} (hf : f ≠ 0) (ht : CocycleMod s T E (f ^ (m + 1)))
    (hd : ∀ i, T i i = s i) (x : Fin 5) :
    obstruction E f m * pderiv x f ∈ Ideal.span (Set.range s) := by
  obtain ⟨W, U, hh⟩ := deriv_defect ht hd x
  let g := f ^ (m + 1)
  let I := Ideal.span (Set.range s)
  have e : pderiv x g * del3 s (defect T E) 0 1 2 3 = g * del3 s U 0 1 2 3 := by
    dsimp [g, del3]
    have h₁ := hh 1 2 3
    have h₂ := hh 0 2 3
    have h₃ := hh 0 1 3
    have h₄ := hh 0 1 2
    unfold del2 at h₁ h₂ h₃ h₄
    linear_combination s 0 * h₁ - s 1 * h₂ + s 2 * h₃ - s 3 * h₄
  have hm : del3 s U 0 1 2 3 ∈ I := by
    have hu (i j k l) : s i * U j k l ∈ I := I.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
    exact I.sub_mem (I.add_mem (I.sub_mem (hu 0 1 2 3) (hu 1 0 2 3)) (hu 2 0 1 3)) (hu 3 0 1 2)
  have hg : g ≠ 0 := pow_ne_zero _ hf
  have he : (↑(m + 1) : Forms) * (obstruction E f m * pderiv x f) = del3 s U 0 1 2 3 := by
    apply mul_left_cancel₀ hg
    rw [← e, del_defect hg ht]
    dsimp [g, obstruction]
    rw [pderiv_pow, Nat.add_sub_cancel]
    ring
  have hc : IsUnit (↑(m + 1) : Forms) := by
    rw [← map_natCast (C : ℂ →+* Forms)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have hdv : (↑(m + 1) : Forms) * (obstruction E f m * pderiv x f) ∣
      obstruction E f m * pderiv x f := by
    simpa only [one_mul] using mul_dvd_mul (show (↑(m + 1) : Forms) ∣ 1 from hc.dvd)
      (dvd_refl (obstruction E f m * pderiv x f))
  rw [he] at hdv
  exact I.mem_of_dvd hdv hm

/-- If the nodes impose independent conditions on the forms of degree `2 * d - 5`, the obstruction
vanishes modulo the forms `s i`. -/
private theorem obstruction_mem {d : ℕ} {f L : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    (hL : L.IsHomogeneous 1) (ha : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0)
    {s : Patch → Forms} {T : PairData} {E : TripleData} {q m : ℕ}
    (hs : ∀ i, (s i).IsHomogeneous (q + 1)) (hT : ∀ i j, (T i j).IsHomogeneous (q + 1))
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (ht : CocycleMod s T E (f ^ (m + 1))) (hdiag : ∀ i, T i i = s i) :
    obstruction E f m ∈ Ideal.span (Set.range s) := by
  have hf0 := form_ne_zero hn
  let r := obstruction E f m
  by_cases h0 : r = 0
  · rw [show obstruction E f m = 0 from h0]; exact Ideal.zero_mem _
  have hE (i j k) : (f ^ (m + 1) * E i j k).IsHomogeneous (q + 1 + (q + 1)) := by
    rw [← ht i j k]
    exact ((hT i j).mul (hT j k)).sub ((hs j).mul (hT i k))
  have hr : (r * f ^ (m + 2)).IsHomogeneous (4 * (q + 1)) := by
    have he : r * f ^ (m + 2) =
        f ^ (m + 1) * E 2 3 0 * (f ^ (m + 1) * E 0 1 2) -
        f ^ (m + 1) * E 3 0 1 * (f ^ (m + 1) * E 1 2 3) := by
      dsimp [r, obstruction]; ring
    rw [he, show 4 * (q + 1) = q + 1 + (q + 1) + (q + 1 + (q + 1)) by omega]
    exact ((hE ..).mul (hE ..)).sub ((hE ..).mul (hE ..))
  have hnz : r * f ^ (m + 2) ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ hf0)
  obtain ⟨n, hp⟩ := pure_factor hr hnz
  have eq := (hp.mul (hf.pow (m + 2))).inj_right hr hnz
  apply polar_test hd hf hn hind hL ha hs hz hp
  · simp
    rw [Nat.mul_add] at eq
    omega
  · intro b hb
    have he : jac f ≤ (Ideal.span (Set.range s)).colon (Ideal.span {r} : Ideal Forms) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Ideal.mem_colon_span_singleton.mpr
      rw [mul_comm]
      exact obstruction_gradient hf0 ht hdiag i
    rw [mul_comm]; exact Ideal.mem_colon_span_singleton.mp (he hb)

/-- If `a` lies in `I + (g)` for a homogeneous ideal `I` and a form `g` of degree larger than the
total degree of `a`, it lies in `I`. -/
private lemma remove_high {I : Ideal Forms} (hi : I.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ))
    {g : Forms} {n : ℕ} (hg : g.IsHomogeneous n) {a : Forms} (ha : a.totalDegree < n)
    (h : a ∈ I ⊔ Ideal.span {g}) : a ∈ I := by
  have hh : (I ⊔ Ideal.span {g}).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply hi.sup
    apply Ideal.homogeneous_span
    rintro y (rfl : y = g)
    exact ⟨n, hg⟩
  rw [← sum_homogeneousComponent a]
  apply I.sum_mem
  intro i hy
  exact drop_high_term hi (homogeneousComponent_isHomogeneous i a) hg
    (by rw [Finset.mem_range] at hy; omega) (homogeneousComponent_mem_of_mem hh h i)

/-- If the origin is the only common zero of the forms `x, b, c, e, t`, then `x` is a nonzerodivisor
modulo `b, c, e`. -/
private lemma remove_first {x b c e t : Forms} {n nb nc' ne : ℕ}
    (hb : b.IsHomogeneous nb) (hc : c.IsHomogeneous nc') (he : e.IsHomogeneous ne)
    (ht : t.IsHomogeneous 1) (hx : x.IsHomogeneous n) (hn : 0 < n)
    (hz : ∀ v : Vec5, eval v x = 0 → eval v b = 0 → eval v c = 0 → eval v e = 0 →
      eval v t = 0 → v = 0) {p : Forms} (hp : x * p ∈ Ideal.span {b, c, e}) :
    p ∈ Ideal.span {b, c, e} := by
  let N := p.totalDegree + 1
  let B : Fin 4 → Forms := ![t ^ N, b, c, e]
  have hB : Set.range B = insert (t ^ N) {b, c, e} := by
    ext z
    simp [B]; tauto
  have hz' (v : Vec5) (hv : eval v x = 0) (h : ∀ i, eval v (B i) = 0) : v = 0 := by
    apply hz v hv (h 1) (h 2) (h 3)
    have he' : eval v (t ^ N) = 0 := h 0
    rw [map_pow] at he'
    exact by_contra fun h0 => pow_ne_zero _ h0 he'
  have hbi : Ideal.span {b, c, e} ≤ Ideal.span (Set.range B) := by
    rw [hB, Ideal.span_insert (t ^ N)]; exact le_sup_right
  have hp' := cancel_thick hz' p.totalDegree 1 (b := p) (by rw [pow_one]; exact hbi hp)
  have hI : (Ideal.span {b, c, e}).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl|rfl|rfl) <;> first | exact ⟨_, hb⟩ | exact ⟨_, hc⟩ | exact ⟨_, he⟩
  have hJ : (Ideal.span (Set.range B)).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, ht.pow N⟩
    · exact ⟨_, hb⟩
    · exact ⟨_, hc⟩
    · exact ⟨_, he⟩
  rw [thick, Fin.range_cons, Ideal.span_insert, sup_comm] at hp'
  have hl : p.totalDegree < n * (p.totalDegree + 1) := by nlinarith
  have hmem := remove_high hJ (hx.pow _) hl hp'
  rw [hB, Ideal.span_insert, sup_comm] at hmem
  exact remove_high hI (ht.pow N) (by simp [N]) hmem

/-- If the origin is the only common zero of the forms `x, b, c, e, t`, then `x` is a nonzerodivisor
modulo `c, e`. -/
private lemma remove_second {x b c e t : Forms} {n nb mc ne : ℕ}
    (hb : b.IsHomogeneous nb) (hc : c.IsHomogeneous mc) (he : e.IsHomogeneous ne)
    (ht : t.IsHomogeneous 1) (hx : x.IsHomogeneous n) (hn : 0 < n) (hnb : 0 < nb)
    (hz : ∀ v : Vec5, eval v x = 0 → eval v b = 0 → eval v c = 0 → eval v e = 0 →
      eval v t = 0 → v = 0) {p : Forms} (hp : x * p ∈ Ideal.span {c, e}) :
    p ∈ Ideal.span {c, e} := by
  let N := p.totalDegree + 1
  have hh : p ∈ Ideal.span {b ^ N, c, e} := by
    apply remove_first (hb.pow N) hc he ht hx hn
    · intro v h₁ h₂
      rw [map_pow] at h₂
      exact hz v h₁ (by_contra fun h => pow_ne_zero _ h h₂)
    · rw [Ideal.span_insert]
      exact Submodule.mem_sup_right hp
  rw [Ideal.span_insert, sup_comm] at hh
  have hi : (Ideal.span {c, e}).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact ⟨_, hc⟩
    · exact ⟨_, he⟩
  exact remove_high hi (hb.pow N) (by dsimp [N]; nlinarith) hh

/-- If the origin is the only common zero of the forms `x, b, c, e, t`, then `x` is a nonzerodivisor
modulo `e`. -/
private lemma remove_third {x b c e t : Forms} {n : ℕ}
    (hb : b.IsHomogeneous n) (hc : c.IsHomogeneous n) (he : e.IsHomogeneous n)
    (ht : t.IsHomogeneous 1) (hx : x.IsHomogeneous n) (hn : 0 < n)
    (hz : ∀ v : Vec5, eval v x = 0 → eval v b = 0 → eval v c = 0 → eval v e = 0 →
      eval v t = 0 → v = 0) {p : Forms} (hp : x * p ∈ Ideal.span {e}) : e ∣ p := by
  let N := p.totalDegree + 1
  have hh : p ∈ Ideal.span {c ^ N, e} := by
    apply remove_second hb (hc.pow N) he ht hx hn hn
    · intro v h₁ h₂ h₃
      rw [map_pow] at h₃
      exact hz v h₁ h₂ (by_contra fun h => pow_ne_zero _ h h₃)
    · rw [Ideal.span_insert]; exact Submodule.mem_sup_right hp
  rw [Ideal.span_insert, sup_comm] at hh
  have hi : (Ideal.span {e}).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span; rintro _ (rfl : _ = e); exact ⟨_, he⟩
  exact Ideal.mem_span_singleton.mp (remove_high hi (hc.pow N) (by dsimp [N]; nlinarith) hh)

/-- If the origin is the only common zero of four forms `s i` and a linear form, the relations
between the `s i` are combinations of the Koszul relations. -/
private lemma koszul_four {s : Patch → Forms} {t : Forms} {n : ℕ}
    (hs : ∀ i, (s i).IsHomogeneous n) (ht : t.IsHomogeneous 1) (hn : 0 < n)
    (hz : ∀ v : Vec5, eval v t = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (h3 : s 3 ≠ 0) {a b c d : Forms} (h : s 0 * a - s 1 * b + s 2 * c - s 3 * d = 0) :
    ∃ u v w x y z : Forms,
      a = s 1 * z - s 2 * y + s 3 * x ∧ b = s 0 * z - s 2 * w + s 3 * v ∧
      c = s 0 * y - s 1 * w + s 3 * u ∧ d = s 0 * x - s 1 * v + s 2 * u := by
  have hz' (r : Vec5) (h0 : eval r (s 0) = 0) (h1 : eval r (s 1) = 0)
      (h2 : eval r (s 2) = 0) (h3 : eval r (s 3) = 0) (h4 : eval r t = 0) : r = 0 :=
    hz r h4 (by intro i; fin_cases i <;> assumption)
  have ha : a ∈ Ideal.span {s 1, s 2, s 3} := by
    apply remove_first (hs 1) (hs 2) (hs 3) ht (hs 0) hn hz'
    rw [Ideal.span_insert]
    exact Submodule.mem_sup.mpr ⟨s 1 * b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      (-c) * s 2 + d * s 3, Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩, by linear_combination -h⟩
  rw [Ideal.span_insert] at ha
  obtain ⟨u, hu, p, hp, he⟩ := Submodule.mem_sup.mp ha
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨y, x, rfl⟩ := Ideal.mem_span_pair.mp hp
  have hb : b - s 0 * z ∈ Ideal.span {s 2, s 3} := by
    apply remove_second (hs 0) (hs 2) (hs 3) ht (hs 1) hn hn (fun r h1 h0 => hz' r h0 h1)
    exact Ideal.mem_span_pair.mpr ⟨s 0 * y + c, s 0 * x - d, by linear_combination h + s 0 * he⟩
  obtain ⟨w, v, hv⟩ := Ideal.mem_span_pair.mp hb
  have ha' : a = s 1 * z - s 2 * (-y) + s 3 * x := by linear_combination -he
  have hb' : b = s 0 * z - s 2 * (-w) + s 3 * v := by linear_combination -hv
  have hcd : s 2 * (c - s 0 * (-y) + s 1 * (-w)) = s 3 * (d - s 0 * x + s 1 * v) := by
    linear_combination h - s 0 * ha' + s 1 * hb'
  obtain ⟨u, hu⟩ := remove_third (hs 0) (hs 1) (hs 3) ht (hs 2) hn
    (fun r h2 h0 h1 => hz' r h0 h1 h2) (p := c - s 0 * (-y) + s 1 * (-w))
    (by rw [hcd]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  refine ⟨u, v, -w, x, -y, z, ha', hb', ?_, ?_⟩
  · linear_combination hu
  · apply mul_left_cancel₀ h3
    linear_combination -hcd + s 2 * hu

/-- A symmetric relation holds for all triples if it holds for the sorted ones. -/
private lemma sorted_three (R : Patch → Patch → Patch → Prop)
    (hleft : ∀ i j k, R i j k → R j i k) (hright : ∀ i j k, R i j k → R i k j)
    (h : ∀ i j k, i ≤ j → j ≤ k → R i j k) (i j k : Patch) : R i j k := by
  rcases le_total i j with hij | hij
  · rcases le_total j k with hjk | hjk
    · exact h i j k hij hjk
    rcases le_total i k with hik | hik
    · exact hright _ _ _ (h i k j hik hjk)
    exact hright _ _ _ (hleft _ _ _ (h k i j hik hij))
  · apply hleft
    rcases le_total i k with hik | hik
    · exact h j i k hij hik
    rcases le_total j k with hjk | hjk
    · exact hright _ _ _ (h j k i hjk hik)
    exact hright _ _ _ (hleft _ _ _ (h k j i hjk hij))

/-- If the obstruction vanishes modulo the `s i`, the defect is a coboundary modulo `f`. -/
private lemma solve_defect {s : Patch → Forms} {T : PairData} {E : TripleData}
    {f L : Forms} {m n : ℕ} [IsDomain (Cone f)] (hf : f ≠ 0)
    (hs : ∀ i, (s i).IsHomogeneous n) (hn : 0 < n) (hL : L.IsHomogeneous 1)
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (hreg : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (s i) ≠ 0)
    (ht : CocycleMod s T E (f ^ (m + 1))) (hdiag : ∀ i, T i i = s i)
    (hobs : obstruction E f m ∈ Ideal.span (Set.range s)) :
    ∃ V : PairData, (∀ i, V i i = 0) ∧ ∀ i j k, f ∣ defect T E i j k - del2 s V i j k := by
  let Q := Ideal.Quotient.mk (Ideal.span {f})
  let Cq := defect T E
  let g := f ^ (m + 1)
  have hg : g ≠ 0 := pow_ne_zero _ hf
  have qg : Q g = 0 := by
    have he : Q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp [g, he]
  have h3 : s 3 ≠ 0 := fun he => hreg 3 (by rw [he, map_zero])
  obtain ⟨z, hz'⟩ := Ideal.mem_span_range_iff_exists_fun.mp hobs
  have hdel : del3 s Cq 0 1 2 3 = f * obstruction E f m := by
    rw [del_defect hg ht]
    dsimp [obstruction, g]; ring
  rw [← hz', Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hdel
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hdel
  change del3 s Cq 0 1 2 3 = f * (z 0 * s 0 + (z 1 * s 1 + (z 2 * s 2 + z 3 * s 3))) at hdel
  have closed : s 0 * (Cq 1 2 3 - f * z 0) - s 1 * (Cq 0 2 3 + f * z 1) +
      s 2 * (Cq 0 1 3 - f * z 2) - s 3 * (Cq 0 1 2 + f * z 3) = 0 := by
    unfold del3 at hdel
    linear_combination hdel
  obtain ⟨u, v, w, x, y, z', hu, hv, hw, hx⟩ := koszul_four hs hL hn hz h3 closed
  let W : PairData := ![![0, u, v, w], ![0, 0, x, y], ![0, 0, 0, z'], ![0, 0, 0, 0]]
  let V : PairData := fun i j => if i = j then 0 else if i < j then W i j else E i j i - W j i
  have hV (i) : V i i = 0 := by simp [V]
  have h₁ (i j) : E i i j = 0 := by
    apply mul_left_cancel₀ hg
    rw [mul_zero, ← ht i i j, hdiag, sub_self]
  have h₂ (i j) : E i j j = 0 := by
    apply mul_left_cancel₀ hg
    rw [mul_zero, ← ht i j j, hdiag, mul_comm, sub_self]
  have hsym (i j) : E i j i = E j i j := by
    apply mul_left_cancel₀ hg
    rw [← ht i j i, ← ht j i j, hdiag, hdiag]; ring
  have hsum (i j) : V i j + V j i = E i j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [V, h, h.ne, h.ne', not_lt.mpr h.le, ← hsym i j]
    · subst j; simp [hV, h₁]
    · simp [V, h, h.ne, h.ne', not_lt.mpr h.le]
  let R := fun i j k => Q (Cq i j k - del2 s V i j k)
  have hrepl (i j) : R i j i = 0 := by
    have e : Cq i j i - del2 s V i j i = 0 := by
      dsimp [Cq, defect, del2]
      rw [hdiag, hV, ← hsum i j]; ring
    exact (congrArg Q e).trans (map_zero Q)
  have hrep₁ (i j) : R i i j = 0 := by simp [R, Cq, defect, del2, h₁, hV]
  have hrep₂ (i j) : R i j j = 0 := by simp [R, Cq, defect, del2, h₂, hV]
  have hcy (i j k l) : Q (s i) * R j k l - Q (s j) * R i k l + Q (s k) * R i j l -
      Q (s l) * R i j k = 0 := by
    have h := congrArg Q (del_defect hg ht i j k l)
    rw [map_mul, qg, zero_mul] at h
    simp only [del3, map_mul, map_add, map_sub] at h
    simp only [R, Cq, del2, map_sub, map_mul, map_add]
    linear_combination h
  refine ⟨V, hV, fun i j k => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change R i j k = 0
  apply sorted_three (fun i j k => R i j k = 0) _ _ _ i j k
  · intro i j k he
    have hh := hcy i j i k
    rw [hrep₁, hrepl, he] at hh
    simpa [show Q (s i) ≠ 0 from hreg i] using hh
  · intro i j k he
    have hh := hcy i j k j
    rw [hrepl, hrep₂, he] at hh
    simpa [show Q (s j) ≠ 0 from hreg j] using hh
  · intro i j k hij hjk
    rcases hij.eq_or_lt with h | h
    · subst j; exact hrep₁ _ _
    rcases hjk.eq_or_lt with e | e
    · subst k; exact hrep₂ _ _
    have h1 := congrArg Q hu
    have h2 := congrArg Q hv
    have h3' := congrArg Q hw
    have h4 := congrArg Q hx
    have qf : Q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [map_sub, map_mul, map_add, qf, zero_mul, sub_zero, add_zero] at h1 h2 h3' h4
    have q : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
      exact (show ∀ i j k : Fin 4, i < j → j < k →
          (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
          (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) by decide) i j k h e
    rcases q with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num [R, del2, V, W, h1, h2, h3', h4]

/-- The component of `a` of degree `n`. -/
private def part (n : ℕ) (a : Forms) := (scale (RingHom.id Forms) a).coeff n

private lemma pure_part (n : ℕ) (a : Forms) : (part n a).IsHomogeneous n := by
  obtain ⟨b, hb, he⟩ := scale_lift (RingHom.id Forms) a n
  exact (show part n a = b from he).symm ▸ hb

private lemma part_self {n : ℕ} {a : Forms} (ha : a.IsHomogeneous n) : part n a = a := by
  rw [part, scale_pure _ ha, Polynomial.coeff_monomial, Finsupp.single_eq_same, RingHom.id_apply]

private lemma extract_coeff {a : Forms} {m : ℕ} (ha : a.IsHomogeneous m) (p : Forms) (n : ℕ) :
    (scale (RingHom.id Forms) (p * a)).coeff (n + m) =
      (scale (RingHom.id Forms) p).coeff n * a := by
  rw [map_mul, scale_pure _ ha, RingHom.id_apply, mul_comm, Polynomial.coeff_monomial_mul, mul_comm]

private lemma part_mul {n : ℕ} {a : Forms} (ha : a.IsHomogeneous n) (b : Forms) (m : ℕ) :
    part (n + m) (a * b) = a * part m b := by
  rw [mul_comm a, add_comm n, mul_comm a]
  exact extract_coeff ha b m

private lemma part_dvd {n : ℕ} {a b : Forms} (ha : a.IsHomogeneous n) (hab : a ∣ b) (m : ℕ) :
    a ∣ part m b := by
  obtain ⟨z, rfl⟩ := hab
  obtain ⟨u, _, he⟩ := degree_piece ha z m
  rw [mul_comm, part, he]; exact dvd_mul_left _ _

private lemma part_del (n : ℕ) {s : Patch → Forms} (hs : ∀ i, (s i).IsHomogeneous n) (U : PairData)
    (i j k : Patch) : part (n + (n + n)) (del2 s U i j k) =
      del2 s (fun i j => part (n + n) (U i j)) i j k := by
  have hadd (l : ℕ) (a b : Forms) : part l (a + b) = part l a + part l b := by
    simp [part]
  have hsub (l : ℕ) (a b : Forms) : part l (a - b) = part l a - part l b := by
    simp [part]
  rw [del2, hadd, hsub, part_mul (hs i), part_mul (hs j), part_mul (hs k)]; rfl

/-- If the defect is the coboundary of `V` modulo `f`, then the error of the cocycle condition times
`T k i` is the coboundary of the component of `f ^ (m + 1) * V` of the right degree, modulo
`f ^ (m + 2)`. -/
private lemma lift_congruence {s : Patch → Forms} {T : PairData} {E : TripleData}
    {f : Forms} {m n d : ℕ} (hf : f.IsHomogeneous d)
    (hs : ∀ i, (s i).IsHomogeneous n) (hT : ∀ i j, (T i j).IsHomogeneous n)
    (ht : CocycleMod s T E (f ^ (m + 1))) (V : PairData)
    (hV : ∀ i j k, f ∣ defect T E i j k - del2 s V i j k) (i j k : Patch) :
    f ^ (m + 2) ∣ T k i * (T i j * T j k - s j * T i k) -
      del2 s (fun i j => part (n + n) (f ^ (m + 1) * V i j)) i j k := by
  let U : PairData := fun i j => f ^ (m + 1) * V i j
  let D := T k i * (T i j * T j k - s j * T i k)
  have hD : D.IsHomogeneous (n + (n + n)) :=
    (hT k i).mul (((hT i j).mul (hT j k)).sub ((hs j).mul (hT i k)))
  have he : f ^ (m + 2) ∣ D - del2 s U i j k := by
    obtain ⟨z, hz⟩ := hV i j k
    refine ⟨z, ?_⟩
    dsimp [D, U, del2]
    dsimp [defect, del2] at hz
    rw [ht i j k, pow_succ f (m + 1)]
    linear_combination f ^ (m + 1) * hz
  have hh := part_dvd (hf.pow _) he (n + (n + n))
  have hsub (l : ℕ) (a b : Forms) : part l (a - b) = part l a - part l b := by simp [part]
  rw [hsub, part_self hD, part_del n hs] at hh
  exact hh

/-- The corrected functions `T i j * (s i * s j - U i j)` satisfy the cocycle condition modulo
`f ^ (m + 2)`, for the cubes of the `s i`. -/
private lemma correct_triple {s : Patch → Forms} {T : PairData} {E : TripleData} {f : Forms} {m : ℕ}
    (ht : CocycleMod s T E (f ^ (m + 1))) (hdiag : ∀ i, T i i = s i)
    {U : PairData} (hu : ∀ i j, f ^ (m + 1) ∣ U i j) (i j k : Patch)
    (hd : f ^ (m + 2) ∣ T k i * (T i j * T j k - s j * T i k) - del2 s U i j k) :
    f ^ (m + 2) ∣ (T i j * (s i * s j - U i j)) * (T j k * (s j * s k - U j k)) -
      s j ^ 3 * (T i k * (s i * s k - U i k)) := by
  let g := f ^ (m + 1)
  have hq : f ^ (m + 2) ∣ g ^ 2 := by
    dsimp [g]; rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
  have hr := ht i k i
  rw [hdiag] at hr
  obtain ⟨x, hx⟩ := hu i j
  obtain ⟨y, hy⟩ := hu j k
  have h₁ := dvd_mul_of_dvd_right hd (s j ^ 2 * T i k)
  have h₂ := dvd_mul_of_dvd_left hq
    (-s j ^ 2 * E i k i * E i j k - E i j k * (s i * s j * y + s j * s k * x) +
      T i j * T j k * x * y)
  refine (dvd_add h₁ h₂).trans (dvd_of_eq ?_)
  dsimp [g, del2]
  rw [hx, hy, ht i j k]
  linear_combination s j ^ 2 * f ^ (m + 1) * E i j k * hr -
    (s i * s j ^ 2 * s k - f ^ (m + 1) * (s i * s j * y + s j * s k * x)) * ht i j k

/-- Under the same condition, transition functions modulo `f ^ (m + 1)` lift to transition functions
modulo `f ^ (m + 2)`. Passing from the `s i` to their cubes clears the denominators of the
correction. -/
private theorem lift_step {d : ℕ} {f L : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    (hL : L.IsHomogeneous 1) (ha : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0)
    {s : Patch → Forms} {T : PairData} {E : TripleData} {q m : ℕ}
    (hs : ∀ i, (s i).IsHomogeneous (q + 1)) (hT : ∀ i j, (T i j).IsHomogeneous (q + 1))
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (hreg : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (s i) ≠ 0)
    (ht : CocycleMod s T E (f ^ (m + 1))) (hdiag : ∀ i, T i i = s i) :
    ∃ (T' : PairData) (E' : TripleData), (∀ i j, (T' i j).IsHomogeneous (3 * (q + 1))) ∧
      (∀ i, T' i i = s i ^ 3) ∧ (∀ i j, f ^ (m + 1) ∣ T' i j - T i j * (s i * s j)) ∧
      CocycleMod (fun i => s i ^ 3) T' E' (f ^ (m + 2)) := by
  have := isDomain_cone hd hf hn
  have hm := obstruction_mem hd hf hn hind hL ha hs hT hz ht hdiag
  obtain ⟨V, hv, hv'⟩ := solve_defect (form_ne_zero hn) hs (by omega) hL hz hreg ht hdiag hm
  let U : PairData := fun i j => part (q + 1 + (q + 1)) (f ^ (m + 1) * V i j)
  let T' : PairData := fun i j => T i j * (s i * s j - U i j)
  have hu (i j) : f ^ (m + 1) ∣ U i j := part_dvd (hf.pow _) (dvd_mul_right _ _) _
  choose E' he using fun i j k => correct_triple ht hdiag hu i j k
    (lift_congruence hf hs hT ht V hv' i j k)
  refine ⟨T', E', ?_, ?_, ?_, he⟩
  · intro i j
    rw [show 3 * (q + 1) = q + 1 + (q + 1 + (q + 1)) by omega]
    exact (hT i j).mul (((hs i).mul (hs j)).sub (pure_part _ _))
  · intro i; simp [T', hdiag, U, hv, part]; ring
  · intro i j
    dsimp [T']
    rw [mul_sub, sub_right_comm, sub_self, zero_sub, dvd_neg]
    exact dvd_mul_of_dvd_right (hu i j) _

end Descent

/-! ### Matrices that are products of a column and a row -/

section PolynomialPairing

/-- If the minors of a matrix of polynomials that contain a nonzero entry `M r c` vanish, the matrix
is the product of a column and a row. -/
private lemma split_matrix {α β : Type} [Finite α] (M : α → β → Forms) (r : α) (c : β)
    (h0 : M r c ≠ 0) (h : ∀ i j, M i j * M r c = M i c * M r j) :
    ∃ (u : α → Forms) (v : β → Forms), ∀ i j, M i j = u i * v j := by
  classical
  let := Fintype.ofFinite α
  let := Classical.choice (inferInstance : Nonempty (NormalizationMonoid Forms))
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid Forms
  let f := fun i => M i c
  let s : Finset α := Finset.univ
  obtain ⟨u, hu, hu1⟩ := Finset.extract_gcd f (show s.Nonempty from ⟨r, Finset.mem_univ _⟩)
  let g := s.gcd f
  have he (i : α) : M i c = g * u i := hu i (Finset.mem_univ _)
  rw [he] at h0
  obtain ⟨hg, hr⟩ := mul_ne_zero_iff.mp h0
  have hm (i : α) (j : β) : M i j * u r = M r j * u i := by
    apply mul_left_cancel₀ hg
    have e := h i j
    rw [he, he] at e
    linear_combination e
  have hd (j : β) : u r ∣ M r j := by
    have hl : u r ∣ s.gcd (fun i => M r j * u i) := by
      rw [Finset.dvd_gcd_iff]
      intro i _; rw [← hm]; exact dvd_mul_left _ _
    have := hl.trans (Finset.gcd_mul_left' s u (M r j)).dvd
    rwa [hu1, mul_one] at this
  choose v hv using hd
  refine ⟨u, v, fun i j => mul_right_cancel₀ hr ?_⟩
  rw [hm, hv]; ring

/-- The `s i` have no common denominator: `s r` is nonzero, and it divides every `a` for which it
divides all the products `s i * a`. -/
private def NoDenom {R α : Type} [CommRing R] (s : α → R) (r : α) :=
  s r ≠ 0 ∧ ∀ a, (∀ i, s r ∣ s i * a) → s r ∣ a

private lemma unscale {R α β : Type} [CommRing R] [IsDomain R]
    {s : α → R} {r : α} (hs : NoDenom s r) {b : R} (hb : b ≠ 0)
    (A : β → R) (u : α → β → R) (e : ∀ k i, u k i * b = s k * A i) :
    ∃ u' : β → R, ∀ i, u r i = s r * u' i := by
  suffices hd : ∀ i, s r ∣ u r i by
    choose u' hu' using hd
    exact ⟨u', hu'⟩
  intro i
  apply hs.2
  intro j
  refine ⟨u j i, mul_right_cancel₀ hb ?_⟩
  rw [mul_assoc, e, mul_assoc, e, mul_left_comm]

/-- Suppose the matrix with entries `s i * s j * A k l` lifts to a matrix of polynomials whose
minors with the entry at `((r, c), (r, c))` vanish. If the `s i` have no common denominator, `A` is
itself the product of a column and a row. -/
private lemma pairing_descends {R α β : Type} [CommRing R] [IsDomain R] [Finite α] [Finite β]
    (q : Forms →+* R) {s : α → R} {r : α} (hs : NoDenom s r)
    (A : β → β → R) (c : β) (hc : A c c ≠ 0)
    (M : (α × β) → (α × β) → Forms)
    (hl : ∀ i j k l, q (M (i, k) (j, l)) = s i * s j * A k l)
    (hm : ∀ i j, M i j * M (r, c) (r, c) = M i (r, c) * M (r, c) j) :
    ∃ u v : β → R, ∀ i j, A i j = u i * v j := by
  have hz : q (M (r, c) (r, c)) ≠ 0 := by rw [hl]; exact mul_ne_zero (mul_ne_zero hs.1 hs.1) hc
  obtain ⟨u, v, he⟩ := split_matrix M (r, c) (r, c) (fun h => hz (by rw [h, map_zero])) hm
  let U := fun k i => q (u (k, i))
  let V := fun k i => q (v (k, i))
  have h (k l i j) : U k i * V l j = s k * s l * A i j := by
    dsimp [U, V]; rw [← map_mul, ← he, hl]
  rw [he, map_mul] at hz
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨u', hu'⟩ := unscale hs hv (fun i => s r * A i c) U
    (fun k i => by rw [h, mul_assoc])
  obtain ⟨v', hv'⟩ := unscale hs hu (fun i => s r * A c i) V
    (fun k i => by rw [mul_comm, h, mul_comm (s r) (s k), mul_assoc])
  refine ⟨u', v', fun i j => mul_left_cancel₀ (mul_ne_zero hs.1 hs.1) ?_⟩
  rw [← h, hu', hv']; ring

/-- If a table with the irreducible entry `a` in its corner is the product of a column and a row,
then `a` divides one of the two entries next to it. -/
private lemma irreducible_pairing {R : Type} [CommRing R] {a b c e : R}
    (ha : Irreducible a) (h : ∃ u v : Fin 2 → R, ∀ i j,
      (![![a, b], ![c, e]] : Fin 2 → Fin 2 → R) i j = u i * v j) : a ∣ b ∨ a ∣ c := by
  obtain ⟨u, v, h⟩ := h
  have h0 : a = u 0 * v 0 := h 0 0
  rcases ha.isUnit_or_isUnit h0 with hu | hv
  · right
    change a ∣ (![![a, b], ![c, e]] : Fin 2 → Fin 2 → R) 1 0
    rw [h, h0]
    exact mul_dvd_mul hu.dvd dvd_rfl
  · left
    change a ∣ (![![a, b], ![c, e]] : Fin 2 → Fin 2 → R) 0 1
    rw [h, h0]
    exact mul_dvd_mul dvd_rfl hv.dvd

end PolynomialPairing

/-! ### Local rings of the coordinate ring -/

section SmallPrimes

/-- The ideals of the polynomial ring. -/
private abbrev Id5 := Ideal Forms

/-- The substitution `xᵢ ↦ (vᵢ / vᵣ) xᵣ` for the `i ∈ s`. -/
private def restrictVars (v : Vec5) (r : Fin 5) (s : Finset (Fin 5)) : Forms →+* Forms :=
  eval₂Hom C (fun i => if i ∈ s then C (v i / v r) * X r else X i)

private lemma restrict_height (v : Vec5) (r : Fin 5) (s : Finset (Fin 5)) (hr : r ∉ s) :
    (s.card : ℕ∞) ≤ (RingHom.ker (restrictVars v r s)).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
    have har : a ≠ r := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    let p := restrictVars v r s
    let q := restrictVars v r (insert a s)
    have hpq : q.comp p = q := by
      ext x
      · simp [p, q, restrictVars]
      · by_cases hx : x ∈ s <;> simp [p, q, restrictVars, hx, hr', har.symm]
    have lt : RingHom.ker p < RingHom.ker q := by
      apply lt_of_le_not_ge
      · intro x hx
        rw [RingHom.mem_ker] at hx ⊢
        exact (DFunLike.congr_fun hpq x).symm.trans (by simp [hx])
      intro h
      have hm : X a - C (v a / v r) * X r ∈ RingHom.ker q := by
        simp [q, restrictVars, hr', har.symm, RingHom.mem_ker]
      have hz := RingHom.mem_ker.mp (h hm)
      have ht := congrArg (eval (Pi.single a 1 : Vec5)) hz
      simp [p, restrictVars, ha, hr', har.symm] at ht
    have := RingHom.ker_isPrime p
    have := RingHom.ker_isPrime q
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (ih hr') 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)

/-- An ideal of height at most three does not contain all linear forms that vanish at `P`. -/
private lemma off_line {K : Id5} (hk : K.height ≤ 3) (P : PP) :
    ∃ a : Forms, a.IsHomogeneous 1 ∧ eval P.rep a = 0 ∧ a ∉ K := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp P.rep_ne_zero
  change P.rep r ≠ 0 at hr
  let s := Finset.univ.erase r
  let p := restrictVars P.rep r s
  let q := Ideal.Quotient.mk K
  by_contra! h
  have he : q.comp p = q := by
    ext i
    · simp [p, restrictVars]
    · by_cases hi : i ∈ s
      · have hm : X i - C (P.rep i / P.rep r) * X r ∈ K := by
          apply h _ ((isHomogeneous_X ℂ i).sub ((isHomogeneous_X ℂ r).C_mul _))
          simp [div_mul_cancel₀ _ hr]
        have hx : q (X i - C (P.rep i / P.rep r) * X r) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub, sub_eq_zero] at hx
        rw [RingHom.comp_apply]
        simpa only [p, restrictVars, eval₂Hom_X', hi, ↓reduceIte] using hx.symm
      · simp [p, restrictVars, hi]
  have le : RingHom.ker p ≤ K := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    exact (DFunLike.congr_fun he x).symm.trans (by simp [RingHom.mem_ker.mp hx])
  have h4 := (restrict_height P.rep r s (Finset.notMem_erase _ _)).trans
    ((Ideal.height_mono le).trans hk)
  norm_num [s] at h4

/-- A prime of height at most three does not contain all partial derivatives of `f`. -/
private lemma jac_away {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {K : Id5} (hk : K.height ≤ 3) (hK : K.IsPrime) :
    ∃ i, pderiv i f ∉ K := by
  classical
  by_contra! h
  have le : jac f ≤ K := by
    apply Ideal.span_le.mpr; rintro _ ⟨i, rfl⟩; exact h i
  choose a ha he hx using off_line hk
  let L := a (Projectivization.mk ℂ (1 : Vec5) one_ne_zero)
  have hl : eval 0 L = 0 := by simpa using (ha _).eval_smul 0 (0 : Vec5)
  let T := hn.1.toFinset
  have hprod := IsHomogeneous.prod T a (fun _ => 1) (fun P _ => ha P)
  obtain ⟨k, he⟩ := jacobian_saturation hf hn hprod (fun P hP => by
    rw [map_prod]; exact Finset.prod_eq_zero (hn.1.mem_toFinset.mpr hP) (he P)) L hl
  have hm : L ^ k * ∏ x ∈ T, a x ∈ K.primeCompl :=
    K.primeCompl.mul_mem (K.primeCompl.pow_mem (hx _) k)
      (K.primeCompl.prod_mem (fun i _ => hx i))
  exact hm (le he)

/-- The local ring of the polynomial ring at the prime `K`. -/
private abbrev Loc (K : Id5) [K.IsPrime] := Localization.AtPrime K

/-- The localization map at the prime `K`. -/
private abbrev toLoc (K : Id5) [K.IsPrime] := algebraMap Forms (Loc K)

private lemma clear_one {K I : Id5} [K.IsPrime] {x : Forms} (hx : toLoc K x ∈ I.map (toLoc K)) :
    ∃ s ∉ K, x * s ∈ I := by
  obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff K.primeCompl (Loc K)).mp hx
  have hinj : Function.Injective (toLoc K) :=
    IsLocalization.injective (Loc K) K.primeCompl_le_nonZeroDivisors
  have e : x * s = y := hinj (by rw [map_mul]; exact h)
  exact ⟨s, hs, by rwa [e]⟩

/-- At a prime of height at most three that contains it, `f` is not in the square of the maximal
ideal of the local ring. -/
private lemma local_smooth {d : ℕ} {f : Forms} (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {K : Id5} [hK : K.IsPrime] (hk : K.height ≤ 3)
    (hfK : f ∈ K) : toLoc K f ∉ IsLocalRing.maximalIdeal (Loc K) ^ 2 := by
  intro h
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h
  obtain ⟨s, hs, hm⟩ := clear_one h
  obtain ⟨i, hi⟩ := jac_away hf hn hk hK
  have hd : ∀ g ∈ K ^ 2, pderiv i g ∈ K := by
    intro g hg
    rw [sq] at hg
    induction hg using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [pderiv_mul]; exact K.add_mem (K.mul_mem_left _ hb) (K.mul_mem_right _ ha)
    | add a _ b _ ha hb => rw [map_add]; exact K.add_mem ha hb
  have hh := hd _ hm
  rw [pderiv_mul] at hh
  have he := K.sub_mem hh (K.mul_mem_right (pderiv i s) hfK)
  rw [add_sub_cancel_right] at he
  exact (hK.mem_or_mem he).elim hi hs

/-- Let `A` be a regular local ring of dimension at most three and let `x` be in its maximal ideal
but not in the square of it. If `A / (x)` is a domain, it is a unique factorization domain. -/
private lemma smooth_ufd {A : Type} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) (hx' : x ∉ IsLocalRing.maximalIdeal A ^ 2)
    (hk : ringKrullDim A ≤ 3) [IsDomain (A ⧸ Ideal.span {x})] :
    UniqueFactorizationMonoid (A ⧸ Ideal.span {x}) := by
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective
  have hmin : ∀ p ∈ minimalPrimes A, x ∉ p := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    rintro p (rfl : p = ⊥) h
    exact hx' (by rw [Ideal.mem_bot.mp h]; exact Ideal.zero_mem _)
  obtain ⟨hreg, eq⟩ :=
    IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
      A hx hx' hmin
  apply IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two
  have h₁ : (IsLocalRing.maximalIdeal A).spanFinrank ≤ 3 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hk
    exact_mod_cast hk
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact_mod_cast (show (IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank ≤ 2 by omega)

/-- The local rings of the coordinate ring at primes of height at most three in the polynomial ring
are unique factorization domains. -/
private theorem local_cone_ufd {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {K : Id5} [hK : K.IsPrime] (hk : K.height ≤ 3)
    (hfK : f ∈ K) : IsDomain (Loc K ⧸ Ideal.span {toLoc K f}) ∧
      UniqueFactorizationMonoid (Loc K ⧸ Ideal.span {toLoc K f}) := by
  have hpr := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {f})).mp (isDomain_cone hd hf hn)
  have hdj : Disjoint (K.primeCompl : Set Forms) ((Ideal.span {f}) : Set Forms) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (K.span_singleton_le_iff_mem.mpr hfK hy)
  have hloc := IsLocalization.isPrime_of_isPrime_disjoint K.primeCompl (Loc K) _ hpr hdj
  rw [Ideal.map_span, Set.image_singleton] at hloc
  have hi := (Ideal.Quotient.isDomain_iff_prime _).mpr hloc
  refine ⟨hi, smooth_ufd ?_ (local_smooth hf hn hk hfK) ?_⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hfK
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height K]
    exact (WithBot.coe_le_coe.mpr hk).trans (by norm_num)

/-- If `A / (x)` is a unique factorization domain, a prime of height two that contains `x` is
generated by `x` and one more element. -/
private lemma loc_principal {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {x : A} (hx : x ≠ 0) [IsDomain (A ⧸ Ideal.span {x})]
    [UniqueFactorizationMonoid (A ⧸ Ideal.span {x})]
    {P : Ideal A} (hp : P.IsPrime) (ht : P.height = 2) (hxP : x ∈ P) :
    ∃ a ∈ P, P = Ideal.span {x, a} := by
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ P := by
    rw [show q = _ from rfl, Ideal.mk_ker]; exact P.span_singleton_le_iff_mem.mpr hxP
  have hmp := Ideal.map_isPrime_of_surjective hq hk
  have hneq : P.map q ≠ ⊥ := by
    intro he
    have hle : P ≤ Ideal.span {x} := by
      intro y hy
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact Ideal.mem_bot.mp (he ▸ (Ideal.mem_map_of_mem q hy) : q y ∈ (⊥ : Ideal _))
    have h₁ := (Ideal.height_mono hle).trans
      (Ideal.height_span_singleton_le_one (fun h => hp.ne_top (P.eq_top_of_isUnit_mem hxP h)))
    rw [ht] at h₁; norm_num at h₁
  obtain ⟨p, hp', hprime⟩ := hmp.exists_mem_prime_of_ne_bot hneq
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hp'
  let I := (Ideal.span {q a}).comap q
  have e : I = Ideal.span {x, a} := by
    have e₀ := Ideal.comap_map_of_surjective' q hq (Ideal.span {a})
    rw [Ideal.map_span, Set.image_singleton, show RingHom.ker q = Ideal.span {x} from Ideal.mk_ker,
      sup_comm, ← Ideal.span_insert] at e₀
    exact e₀
  have hI : I.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime |>.comap q
  have hIle : I ≤ P := by
    rw [e, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hxP, ha⟩
  have hlt : RingHom.ker q < I := by
    refine lt_of_le_not_ge (Ideal.ker_le_comap _) ?_
    exact fun h => hprime.ne_zero (RingHom.mem_ker.mp (h (show a ∈ I from
      Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton _)))))
  have hl : (⊥ : Ideal A) < RingHom.ker q := by
    rw [show RingHom.ker q = Ideal.span {x} from Ideal.mk_ker]
    exact bot_lt_iff_ne_bot.mpr (fun he => hx (Ideal.span_singleton_eq_bot.mp he))
  have := RingHom.ker_isPrime q
  have hl₁ := Ideal.height_add_one_le_of_lt_of_isPrime hl
  have hl₂ := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [Ideal.height_bot, zero_add] at hl₁
  refine ⟨a, ha, Eq.trans ?_ e⟩
  by_contra hne
  have lt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hIle (Ne.symm hne))
  have bad := (add_le_add_left ((add_le_add_left hl₁ 1).trans hl₂) 1).trans lt
  rw [ht] at bad; norm_num at bad

private lemma clear_all {K I J : Id5} [K.IsPrime] (hle : J.map (toLoc K) ≤ I.map (toLoc K)) :
    ∃ s ∉ K, ∀ x ∈ J, s * x ∈ I := by
  classical
  obtain ⟨U, hu⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherianRing Forms) J)
  change Ideal.span (U : Set Forms) = J at hu
  have h (u : U) : ∃ s ∉ K, u.val * s ∈ I := clear_one (K := K) <|
    hle (Ideal.mem_map_of_mem _ (by rw [← hu]; exact Ideal.subset_span u.property))
  choose a ha hmem using h
  let s := ∏ u, a u
  have hs : s ∈ K.primeCompl := K.primeCompl.prod_mem (fun i _ => ha i)
  refine ⟨s, hs, ?_⟩
  have hl : J ≤ I.colon {s} := by
    rw [← hu, Ideal.span_le]
    intro u huv
    apply Submodule.mem_colon_singleton.mpr
    rw [smul_eq_mul]
    exact I.mem_of_dvd (mul_dvd_mul_left u (Finset.dvd_prod_of_mem a
      (Finset.mem_univ (⟨u, huv⟩ : U)))) (hmem ⟨u, huv⟩)
  intro x hx
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (hl hx)

/-- At a prime `K` of height at most three, a prime of height two that contains `f` is generated by
`f` and one more element. -/
private lemma local_cut {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {K J : Id5} (hK : K.IsPrime) (hk : K.height ≤ 3)
    (hfK : f ∈ K) (hj : J.IsPrime) (ht : J.height = 2) (hfj : f ∈ J) :
    ∃ a ∈ J, ∃ s ∉ K, ∀ x ∈ J, s * x ∈ Ideal.span {f, a} := by
  by_cases hle : J ≤ K
  case neg =>
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hle
    refine ⟨x, hx, x, hx', fun y _ => ?_⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  obtain ⟨hi, hu⟩ := local_cone_ufd hd hf hn hk hfK
  have hdj : Disjoint (K.primeCompl : Set Forms) (J : Set Forms) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (hle hy)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint K.primeCompl (Loc K) J hj hdj
  have hheight := (IsLocalization.height_map_of_disjoint (S := Loc K) K.primeCompl J hdj).trans ht
  have h0 := (map_ne_zero_iff (toLoc K) (IsLocalization.injective (Loc K)
    K.primeCompl_le_nonZeroDivisors)).mpr (form_ne_zero hn)
  obtain ⟨u, hum, he⟩ := loc_principal h0 hp hheight (Ideal.mem_map_of_mem _ hfj)
  obtain ⟨⟨⟨a, ha⟩, t⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff K.primeCompl (Loc K)).mp hum
  change u * toLoc K t.val = toLoc K a at e
  refine ⟨a, ha, clear_all ?_⟩
  rw [he, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, ← e,
    Ideal.span_insert, Ideal.span_insert (toLoc K f) {u * toLoc K t.val},
    Ideal.span_singleton_mul_right_unit (IsLocalization.map_units (Loc K) t)]

end SmallPrimes

/-! ### Four patches for a prime of height two -/

section TraceCharts

local notation "𝒢" => homogeneousSubmodule (Fin 5) ℂ

private lemma part_eq (p : Forms) (n : ℕ) : part n p = homogeneousComponent n p := by
  have hs := congrArg (scale (RingHom.id Forms)) (sum_homogeneousComponent p)
  rw [map_sum] at hs
  rw [part, ← hs, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [scale_pure _ (homogeneousComponent_isHomogeneous _ _), Polynomial.coeff_monomial,
      Finsupp.single_eq_same, RingHom.id_apply]
  · intro b _ hb
    rw [scale_pure _ (homogeneousComponent_isHomogeneous _ _), Polynomial.coeff_monomial,
      Finsupp.single_apply, ite_eq_right hb]
  · intro h
    rw [Finset.mem_range] at h
    rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero, Polynomial.coeff_zero]

private lemma homog_le {J I : Id5} (hj : J.IsHomogeneous 𝒢)
    (h : ∀ (n : ℕ) (a : Forms), a.IsHomogeneous n → a ∈ J → a ∈ I) : J ≤ I := by
  intro p hp
  rw [← sum_homogeneousComponent p]
  exact I.sum_mem fun n _ => h n _ (homogeneousComponent_isHomogeneous _ _)
    (homogeneousComponent_mem_of_mem hj hp n)

private lemma homog_colon {J I : Id5} (hj : J.IsHomogeneous 𝒢) (hi : I.IsHomogeneous 𝒢) :
    (I.colon J).IsHomogeneous 𝒢 := by
  intro n p hp
  rw [show (DirectSum.decompose 𝒢 p n : Forms) = homogeneousComponent n p from
    MvPolynomial.decomposition.decompose'_apply p n]
  rw [Submodule.mem_colon]
  intro a ha
  suffices h : J ≤ I.colon {homogeneousComponent n p} by
    rw [smul_eq_mul, mul_comm]; exact Submodule.mem_colon_singleton.mp (h ha)
  apply homog_le hj
  intro m b hb he
  apply Submodule.mem_colon_singleton.mpr
  have hprod : b * p ∈ I := by rw [mul_comm]; exact Submodule.mem_colon.mp hp b he
  have hh := homogeneousComponent_mem_of_mem hi hprod (m + n)
  rw [← part_eq, part_mul hb, part_eq] at hh
  exact hh

/-- A homogeneous ideal is generated by its forms of degree at most some `N`. -/
private lemma homog_gens {J : Id5} (hj : J.IsHomogeneous 𝒢) :
    ∃ N : ℕ, ∀ I : Id5, (∀ m ≤ N, ∀ x ∈ J, x.IsHomogeneous m → x ∈ I) → J ≤ I := by
  classical
  obtain ⟨U, hu⟩ := isNoetherian_def.mp (inferInstance : IsNoetherianRing Forms) J
  change Ideal.span (U : Set Forms) = J at hu
  refine ⟨U.sup totalDegree, fun I h => ?_⟩
  rw [← hu, Ideal.span_le]
  intro x hx
  have hmem : x ∈ J := by rw [← hu]; exact Ideal.subset_span hx
  rw [← sum_homogeneousComponent x]
  apply I.sum_mem
  intro i hi
  exact h i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (Finset.le_sup hx)) _
    (homogeneousComponent_mem_of_mem hj hmem i) (homogeneousComponent_isHomogeneous i x)

/-- An ideal of height at most four does not contain all linear forms. -/
private lemma proper_line {K : Id5} (hk : K.height ≤ 4) :
    ∃ l : Forms, l.IsHomogeneous 1 ∧ l ∉ K := by
  by_contra! h
  let q := Ideal.Quotient.mk K
  have he : q.comp (truncateVars 5) = q := by
    ext i
    · simp [truncateVars]
    · have e : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h _ (isHomogeneous_X ℂ i))
      simp [truncateVars, e]
  have le : RingHom.ker (truncateVars 5) ≤ K := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (DFunLike.congr_fun he x).symm.trans (by simp [RingHom.mem_ker.mp hx])
  have he' := (trunc_height 5 le_rfl).trans ((Ideal.height_mono le).trans hk)
  norm_num at he'

/-- The polynomials that multiply `J` into `(f, y)`. For `y ∈ J` that `f` does not divide, dividing
their classes by `y` gives the dual of the ideal `J` of the coordinate ring. -/
private def dualIdeal (f y : Forms) (J : Id5) : Id5 := (Ideal.span {f, y}).colon J

/-- The ideal `(f) + y K`. -/
private def badPair (f y : Forms) (K : Id5) : Id5 := Ideal.span {f} ⊔ Ideal.span {y} * K

/-- If `a * b` is `y * s` modulo `f`, then `a * b` lies in `(f) + y K` if and only if `s ∈ K`. -/
private lemma bad_iff {f y s a b : Forms} {K : Id5} (hfk : f ∈ K)
    (hy : ¬f ∣ y) [IsDomain (Cone f)] (he : f ∣ a * b - y * s) :
    a * b ∈ badPair f y K ↔ s ∈ K := by
  let q := Ideal.Quotient.mk (Ideal.span {f})
  have hq : q y ≠ 0 := fun h =>
    hy (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have eq : q (a * b) = q y * q s := by
    have h : q (a * b - y * s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr he)
    rwa [map_sub, map_mul q y, sub_eq_zero] at h
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
    have eq' : q t = q s := by
      apply mul_left_cancel₀ hq
      rw [← eq, ← h, map_add, map_mul, show q u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu,
        zero_add]
    have hle : Ideal.span {f} ≤ K := K.span_singleton_le_iff_mem.mpr hfk
    have hm := hle (Ideal.Quotient.eq_zero_iff_mem.mp
      (show q (t - s) = 0 by rw [map_sub, eq', sub_self]))
    simpa using K.sub_mem ht hm
  · intro hs
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr he, _,
      Ideal.mem_span_singleton_mul.mpr ⟨s, hs, rfl⟩, sub_add_cancel _ _⟩

/-- At a prime `K` of height at most three some `a ∈ J` and `b` in its dual have a product `y * s`
modulo `f` with `s ∉ K`. -/
private lemma trace_unit {d : ℕ} {f y : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) {K J : Id5} (hK : K.IsPrime) (hk : K.height ≤ 3)
    (hfK : f ∈ K) (hj : J.IsPrime) (ht : J.height = 2) (hfj : f ∈ J)
    (hy : ¬ f ∣ y) (hyj : y ∈ J) :
    ∃ a ∈ J, ∃ b ∈ dualIdeal f y J, a * b ∉ badPair f y K := by
  have := isDomain_cone hd hf hn
  obtain ⟨a, ha, s, hs, he⟩ := local_cut hd hf hn hK hk hfK hj ht hfj
  obtain ⟨p, b, hb⟩ := Ideal.mem_span_pair.mp (he y hyj)
  have hy' : f ∣ a * b - y * s := ⟨-p, by linear_combination hb⟩
  refine ⟨a, ha, b, ?_, mt (bad_iff hfK hy hy').mp hs⟩
  rw [dualIdeal, Submodule.mem_colon]
  intro x hx
  obtain ⟨r, t, hr⟩ := Ideal.mem_span_pair.mp (he x hx)
  have hfpr : Prime f := (Ideal.span_singleton_prime (form_ne_zero hn)).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_cone hd hf hn))
  have hns : ¬ f ∣ s := fun h => hs (K.mem_of_dvd h hfK)
  have hdiv : f ∣ b * x - t * y := by
    apply (hfpr.dvd_or_dvd (a := s) (b := b * x - t * y) ?_).resolve_left hns
    exact ⟨r * b - t * p, by linear_combination -b * hr + t * hb⟩
  obtain ⟨z, hz⟩ := hdiv
  exact Ideal.mem_span_pair.mpr ⟨z, t, by rw [smul_eq_mul]; linear_combination -hz⟩

/-- If for each of finitely many ideals `J` has a form of degree `n` outside it, then `J` has a form
of degree `n` outside all of them. -/
private lemma avoid_in_degree {ι : Type} [Finite ι] {J : Id5} {n : ℕ} (K : ι → Id5)
    (h : ∀ i, ∃ x ∈ J, x.IsHomogeneous n ∧ x ∉ K i) :
    ∃ x ∈ J, x.IsHomogeneous n ∧ ∀ i, x ∉ K i := by
  let V := J.restrictScalars ℂ ⊓ H n
  let P (i : ι) := ((K i).restrictScalars ℂ).comap V.subtype
  have hn (i) : P i ≠ ⊤ := by
    obtain ⟨x, hx, hh, hk⟩ := h i
    intro he
    exact hk (show (⟨x, hx, hh⟩ : V) ∈ P i from he.symm ▸ Submodule.mem_top)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hn
  exact ⟨x.val, x.property.1, x.property.2, hx⟩

private lemma pad_pair {a b f y : Forms} {K : Id5} (hK : K.IsPrime) (hfK : f ∈ K)
    (hy : ¬ f ∣ y) [IsDomain (Cone f)] (hb : a * b ∈ Ideal.span {f, y})
    (hn : a * b ∉ badPair f y K) {z : Forms} (hz : z ∉ K) : z * (a * b) ∉ badPair f y K := by
  obtain ⟨p, s, he⟩ := Ideal.mem_span_pair.mp hb
  have he' : f ∣ a * b - y * s := ⟨p, by linear_combination -he⟩
  have hs := mt (bad_iff hfK hy he').mpr hn
  rw [← mul_assoc]
  apply mt (bad_iff hfK hy (a := z * a) (b := b) (s := z * s) ?_).mp
  · exact fun hm => (hK.mem_or_mem hm).elim hz hs
  · exact ⟨z * p, by linear_combination -z * he⟩

private lemma homogeneous_member {I J : Id5} {n : ℕ}
    (hn : ∀ K : Id5, (∀ m ≤ n, ∀ x ∈ J, x.IsHomogeneous m → x ∈ K) → J ≤ K)
    (hne : ¬J ≤ I) : ∃ m ≤ n, ∃ x ∈ J, x.IsHomogeneous m ∧ x ∉ I := by
  by_contra! h
  exact hne (hn I h)

/-- The two elements of `trace_unit` can be chosen as forms of a given large degree `N`. -/
private lemma degree_pair {d N : ℕ} {f y : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hy : ¬ f ∣ y) {K J : Id5}
    (hK : K.IsPrime) (hk : K.height ≤ 3) (hfK : f ∈ K) (hj : J.IsPrime) (ht : J.height = 2)
    (hfj : f ∈ J) (hyj : y ∈ J)
    (hN : ∀ K : Id5, (∀ m ≤ N, ∀ x ∈ J, x.IsHomogeneous m → x ∈ K) → J ≤ K)
    (hM : ∀ K : Id5, (∀ m ≤ N, ∀ x ∈ dualIdeal f y J, x.IsHomogeneous m → x ∈ K) →
      dualIdeal f y J ≤ K) :
    ∃ a ∈ J, a.IsHomogeneous N ∧ ∃ b ∈ dualIdeal f y J, b.IsHomogeneous N ∧
      a * b ∉ badPair f y K := by
  have := isDomain_cone hd hf hn
  let B := dualIdeal f y J
  let D := badPair f y K
  obtain ⟨a, ha, b, hb, he⟩ := trace_unit hd hf hn hK hk hfK hj ht hfj hy hyj
  obtain ⟨m, hm, x, hx, hx', hx''⟩ := homogeneous_member (I := D.colon {b}) hN
    (fun h => he (Submodule.mem_colon_singleton.mp (h ha)))
  obtain ⟨n, hn', z, hz, hz', hz''⟩ := homogeneous_member (I := D.colon {x}) hM (by
    intro h
    apply hx''
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact Submodule.mem_colon_singleton.mp (h hb))
  obtain ⟨l, hl, hlk⟩ := proper_line (K := K) (hk.trans (by norm_num))
  have hP (r : ℕ) : l ^ r ∉ K := K.primeCompl.pow_mem hlk r
  refine ⟨l ^ (N - m) * x, J.mul_mem_left _ hx, ?_, l ^ (N - n) * z, B.mul_mem_left _ hz,
    ?_, ?_⟩
  · simpa [Nat.sub_add_cancel hm] using (hl.pow (N - m)).mul hx'
  · simpa [Nat.sub_add_cancel hn'] using (hl.pow (N - n)).mul hz'
  have hxz : x * z ∈ Ideal.span {f, y} := by
    rw [mul_comm]; exact Submodule.mem_colon.mp hz x hx
  have hne : x * z ∉ D := by
    rw [mul_comm]; exact fun h => hz'' (Submodule.mem_colon_singleton.mpr h)
  have hne' := pad_pair hK hfK hy hxz hne (hP (N - m + (N - n)))
  rw [pow_add] at hne'
  convert hne' using 2
  ring

private lemma shift_avoid {ι : Type} [Finite ι] (K : ι → Id5) (p q : Forms)
    (h : ∀ i, p ∉ K i ∨ q ∉ K i) : ∃ c : ℂ, ∀ i, p + C c * q ∉ K i := by
  classical
  let S (i : ι) := {c : ℂ | p + C c * q ∈ K i}
  have hs (i) : (S i).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have he := (K i).sub_mem hx hy
    change p + C x * q - (p + C y * q) ∈ K i at he
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at he
    have hu : IsUnit (C (x - y) : Forms) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy)).map _
    have hq : q ∈ K i := (Ideal.unit_mul_mem_iff_mem _ hu).mp he
    have hp : p ∈ K i := by simpa using (K i).sub_mem hx ((K i).mul_mem_left (C x) hq)
    exact (h i).elim (fun h => h hp) (fun h => h hq)
  obtain ⟨c, hc⟩ := (Set.finite_iUnion (fun i => (hs i).finite)).exists_notMem
  exact ⟨c, fun i he => hc (Set.mem_iUnion.mpr ⟨i, he⟩)⟩

/-- The same two forms work for finitely many primes `K i`. -/
private lemma many_pairs {ι : Type} [Finite ι] {f y : Forms} {N : ℕ} {J : Id5} (K : ι → Id5)
    (h : ∀ i, ∃ a ∈ J, a.IsHomogeneous N ∧ ∃ b ∈ dualIdeal f y J,
      b.IsHomogeneous N ∧ a * b ∉ badPair f y (K i)) :
    ∃ a ∈ J, a.IsHomogeneous N ∧ ∃ b ∈ dualIdeal f y J, b.IsHomogeneous N ∧
      ∀ i, a * b ∉ badPair f y (K i) := by
  let D := fun i => badPair f y (K i)
  choose x hx hxn hrest using h
  obtain ⟨b, hb, hbn, he⟩ := avoid_in_degree (J := dualIdeal f y J) (n := N)
    (fun i => (D i).colon {x i}) (by
      intro i
      obtain ⟨b, hb, hbn, hne⟩ := hrest i
      refine ⟨b, hb, hbn, fun hh => hne ?_⟩
      rw [mul_comm]; exact Submodule.mem_colon_singleton.mp hh)
  obtain ⟨a, ha, han, hne⟩ := avoid_in_degree (J := J) (n := N)
    (fun i => (D i).colon {b}) (by
      intro i
      refine ⟨x i, hx i, hxn i, fun h => he i ?_⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
      exact Submodule.mem_colon_singleton.mp h)
  exact ⟨a, ha, han, b, hb, hbn, fun i h => hne i (Submodule.mem_colon_singleton.mpr h)⟩

/-- If for any finite set of primes of height less than `n` some good polynomial lies in none of
them, then some `n` good polynomials generate an ideal of height at least `n`. -/
private lemma choose_cuts (Good : Forms → Prop) (n : ℕ)
    (h : ∀ U : Set Id5, U.Finite → (∀ K ∈ U, K.IsPrime ∧ K.height < n) →
      ∃ g, Good g ∧ ∀ K ∈ U, g ∉ K) :
    ∃ B : Fin n → Forms, (∀ i, Good (B i)) ∧ (n : ℕ∞) ≤ (Ideal.span (Set.range B)).height := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨B, hb, hh⟩ := ih (fun U hu hp => h U hu (fun P hP =>
      ⟨(hp P hP).1, (hp P hP).2.trans (by exact_mod_cast Nat.lt_succ_self n)⟩))
    let I := Ideal.span (Set.range B)
    let U := {K | K ∈ I.minimalPrimes ∧ K.height < ↑(n + 1 : ℕ)}
    have hu : U.Finite := (I.finite_minimalPrimes_of_isNoetherianRing Forms).subset fun _ h => h.1
    obtain ⟨g, hg, hne⟩ := h U hu (fun K hK => ⟨hK.1.isPrime, hK.2⟩)
    refine ⟨Fin.cons g B, ?_, ?_⟩
    · intro i; cases i using Fin.cases with
      | zero => exact hg
      | succ i => simpa using hb i
    rw [Fin.range_cons, Ideal.span_insert, Ideal.height_eq_inf_minimalPrimes]
    apply le_iInf₂
    intro P hp
    have := hp.isPrime
    have hle : I ≤ P := (sup_le_iff.mp hp.le).2
    have hgp := P.span_singleton_le_iff_mem.mp (sup_le_iff.mp hp.le).1
    obtain ⟨K, hk, hl⟩ := Ideal.exists_minimalPrimes_le hle
    have := hk.isPrime
    by_cases hkn : K.height < ↑(n + 1 : ℕ)
    · have hlt := lt_of_le_not_ge hl (fun he => hne K ⟨hk, hkn⟩ (he hgp))
      rw [Nat.cast_succ]
      exact (add_le_add_left (hh.trans (Ideal.height_mono hk.le)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    · exact (le_of_not_gt hkn).trans (Ideal.height_mono hl)

private lemma forms_dim : ringKrullDim Forms = 5 := by
  simp [Forms, Nat.card_eq_fintype_card]

/-- If all components of the elements of an ideal of height five vanish at `v`, then `v = 0`. -/
private lemma height_five {I : Id5} (h : 5 ≤ I.height) {v : Vec5}
    (he : I ≤ RingHom.ker (scale (eval v))) : v = 0 := by
  let K := RingHom.ker (scale (eval v))
  have hk : K.IsPrime := RingHom.ker_isPrime _
  have hle : K ≤ RingHom.ker (eval v) := by
    intro g hg; rw [RingHom.mem_ker]
    rw [← eval_scale, RingHom.mem_ker.mp hg, Polynomial.eval_zero]
  have := RingHom.ker_isPrime (eval v)
  have heq : K = RingHom.ker (eval v) := by
    by_contra hneq
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hneq)
    have ht := (add_le_add_left (h.trans (Ideal.height_mono he)) 1).trans hh
    have hu := Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_isPrime (eval v)).ne_top
    rw [forms_dim] at hu
    have hh' := (WithBot.coe_le_coe.mpr ht).trans hu
    norm_num at hh'
  ext i
  have hm : X i - C (v i) ∈ K := by rw [heq]; simp [RingHom.mem_ker]
  have he := congrArg (Polynomial.eval 0) (RingHom.mem_ker.mp hm)
  simpa [scale] using he

/-- Some linear form that vanishes at no point of the finite set `S` raises the height of `I` from
four to five. -/
private lemma final_linear {I : Id5} {S : Set PP} (hS : S.Finite) (hi : 4 ≤ I.height) :
    ∃ L : Forms, L.IsHomogeneous 1 ∧ (∀ P ∈ S, eval P.rep L ≠ 0) ∧
      5 ≤ (I ⊔ Ideal.span {L}).height := by
  classical
  let U := {K | K ∈ I.minimalPrimes ∧ K.height ≤ 4}
  have hu : U.Finite := (I.finite_minimalPrimes_of_isNoetherianRing Forms).subset fun _ h => h.1
  have := hu.to_subtype
  have := hS.to_subtype
  let B : (↥U ⊕ ↥S) → Id5 := Sum.elim Subtype.val (fun p => RingHom.ker (eval p.val.rep))
  obtain ⟨L, _, hl, he⟩ := avoid_in_degree (J := ⊤) (n := 1) B (by
    rintro (⟨K, hK⟩ | ⟨P, hP⟩)
    · obtain ⟨l, hl, he⟩ := proper_line hK.2
      exact ⟨l, Submodule.mem_top, hl, he⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp P.rep_ne_zero
      exact ⟨X i, Submodule.mem_top, isHomogeneous_X ℂ i, fun h => hi (by
        rw [← eval_X (f := P.rep)]; exact RingHom.mem_ker.mp h)⟩)
  refine ⟨L, hl, fun P hP h => he (.inr ⟨P, hP⟩) (RingHom.mem_ker.mpr h), ?_⟩
  rw [Ideal.height_eq_inf_minimalPrimes]
  apply le_iInf₂
  intro P hp
  have := hp.isPrime
  obtain ⟨K, hk, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ P from (sup_le_iff.mp hp.le).1)
  have := hk.isPrime
  have hLp := P.span_singleton_le_iff_mem.mp (sup_le_iff.mp hp.le).2
  by_cases hc : K.height ≤ 4
  · have hlt := lt_of_le_not_ge hle (fun h => he (.inl ⟨K, hk, hc⟩) (h hLp))
    exact (add_le_add_left (hi.trans (Ideal.height_mono hk.le)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  · exact (show (5 : ℕ∞) ≤ K.height from Order.add_one_le_of_lt (lt_of_not_ge hc)).trans
      (Ideal.height_mono hle)

/-- If the product of two forms `a` and `b` lies in `(f, y)`, it is a multiple of `y` by a form,
modulo `f`. -/
private lemma quotient_pair {d r N : ℕ} {f y a b : Forms} (hf : f.IsHomogeneous d)
    (hy : y.IsHomogeneous r) (ha : a.IsHomogeneous N) (hb : b.IsHomogeneous N)
    (hm : a * b ∈ Ideal.span {f, y}) :
    ∃ t : Forms, t.IsHomogeneous (N + N - r) ∧ f ∣ a * b - y * t := by
  obtain ⟨x, z, hz⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨u, _, hu⟩ := degree_piece hf x (N + N)
  obtain ⟨t, ht, he⟩ := degree_piece hy z (N + N)
  refine ⟨t, ht, u, ?_⟩
  have eq : u * f + t * y = a * b := by
    rw [← hu, ← he, ← Polynomial.coeff_add, ← map_add, hz]
    exact part_self (ha.mul hb)
  linear_combination -eq

/-- The form `s` of degree `2 * N - r` is not divisible by `f`, and `y * s` is modulo `f` the
product of a form in `J` and a form in its dual, both of degree `N`. -/
private def GoodPatch (f y : Forms) (J : Id5) (N r : ℕ) (s : Forms) : Prop :=
  s.IsHomogeneous (N + N - r) ∧ ¬f ∣ s ∧ ∃ a ∈ J, a.IsHomogeneous N ∧
    ∃ b ∈ dualIdeal f y J, b.IsHomogeneous N ∧ f ∣ a * b - y * s

/-- For finitely many primes of height at most three, some such form lies in none of them. -/
private lemma choose_patch {d r N : ℕ} {f y : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hy : ¬f ∣ y) (hyr : y.IsHomogeneous r)
    {J : Id5} (hj : J.IsPrime) (ht : J.height = 2) (hfj : f ∈ J) (hyj : y ∈ J)
    (hdeg : d + r ≤ N)
    (hN : ∀ K : Id5, (∀ m ≤ N, ∀ x ∈ J, x.IsHomogeneous m → x ∈ K) → J ≤ K)
    (hM : ∀ K : Id5, (∀ m ≤ N, ∀ x ∈ dualIdeal f y J, x.IsHomogeneous m → x ∈ K) →
      dualIdeal f y J ≤ K)
    (U : Set Id5) (hu : U.Finite) (hk : ∀ K ∈ U, K.IsPrime ∧ K.height < ↑(4 : ℕ)) :
    ∃ s, GoodPatch f y J N r s ∧ ∀ K ∈ U, s ∉ K := by
  classical
  have := isDomain_cone hd hf hn
  let P := Ideal.span {f}
  have hp : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_cone hd hf hn)
  let V := insert P U
  have := (hu.insert P).to_subtype
  have hh (K : V) : K.val.IsPrime ∧ K.val.height ≤ 3 := by
    rcases Set.mem_insert_iff.mp K.property with h | h
    · rw [h]
      exact ⟨hp, (Ideal.height_span_singleton_le_one
        (fun u => hp.ne_top (Ideal.span_singleton_eq_top.mpr u))).trans (by norm_num)⟩
    · exact ⟨(hk _ h).1, (ENat.lt_add_one_iff (m := K.val.height) (n := 3) (by simp)).mp (hk _ h).2⟩
  let I := {i : V // f ∈ i.val}
  obtain ⟨a, ha, han, b, hb, hbn, hgood⟩ := many_pairs (J := J) (N := N) (y := y)
    (f := f) (fun i : I => i.val.val) (fun i => degree_pair hd hf hn hy (hh i.val).1
      (hh i.val).2 i.property hj ht hfj hyj hN hM)
  have hm : a * b ∈ Ideal.span {f, y} := by rw [mul_comm]; exact Submodule.mem_colon.mp hb a ha
  obtain ⟨s, hs, he⟩ := quotient_pair hf hyr han hbn hm
  have hs' (i : V) (h : f ∈ i.val) : s ∉ i.val :=
    mt (bad_iff h hy he).mpr (hgood ⟨i, h⟩)
  obtain ⟨l, _, hl, havoid⟩ := avoid_in_degree (J := ⊤) (n := 1) (fun i : V => i.val) (fun i => by
    obtain ⟨l, h, hl⟩ := proper_line ((hh i).2.trans (by norm_num))
    exact ⟨l, Submodule.mem_top, h, hl⟩)
  let m := N + N - r - d
  let x := f * l ^ m
  have hx : x.IsHomogeneous (N + N - r) := by
    simpa only [show d + 1 * m = N + N - r by dsimp [m]; omega] using hf.mul (hl.pow m)
  obtain ⟨c, hc⟩ := shift_avoid (fun i : V => i.val) s x (fun i => by
    by_cases h : f ∈ i.val
    · exact Or.inl (hs' _ h)
    · have hprime := (hh i).1
      exact Or.inr (fun he => (hprime.mem_or_mem he).elim h
        (fun hh' =>
          (show l ^ m ∈ i.val.primeCompl from i.val.primeCompl.pow_mem (havoid i) m) hh')))
  refine ⟨s + C c * x, ⟨hs.add (hx.C_mul _), ?_, a, ha, han, b, hb, hbn, ?_⟩,
    fun K hK => hc ⟨K, Set.mem_insert_of_mem _ hK⟩⟩
  · exact fun h => hc ⟨P, Set.mem_insert _ _⟩ (Ideal.mem_span_singleton.mpr h)
  · obtain ⟨z, hz⟩ := he
    exact ⟨z - y * C c * l ^ m, by dsimp [x]; linear_combination hz⟩

/-- Four patches given by forms `s i` that generate an ideal of height four, forms `a i` in `J` and
`b i` in its dual, and transition functions `T i j` with `a i * b j = y * T i j` modulo `f`. The
linear form `L` vanishes at no singular point, and the origin is its only common zero with the
`s i`. -/
private structure Atlas (f y : Forms) (J : Id5) (N r : ℕ) where
  /-- A linear form that vanishes at no singular point of `f`. -/
  L : Forms
  /-- The forms that define the patches. -/
  s : Patch → Forms
  /-- The transition functions. -/
  T : PairData
  /-- The quotients by `f` in the cocycle condition. -/
  E : TripleData
  /-- The forms in `J`. -/
  a : Patch → Forms
  /-- The forms in the dual of `J`. -/
  b : Patch → Forms
  linear : L.IsHomogeneous 1
  avoids : ∀ P ∈ singularLocus f, eval P.rep L ≠ 0
  base : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0
  regular : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (s i) ≠ 0
  degree : 1 ≤ N + N - r
  height : 4 ≤ (Ideal.span (Set.range s)).height
  ha : ∀ i, a i ∈ J ∧ (a i).IsHomogeneous N
  hb : ∀ i, b i ∈ dualIdeal f y J ∧ (b i).IsHomogeneous N
  repr : ∀ i j, f ∣ a i * b j - y * T i j
  pure : ∀ i j, (T i j).IsHomogeneous (N + N - r)
  diag : ∀ i, T i i = s i
  eqn : CocycleMod s T E f

/-- Every homogeneous prime of height two that contains `f` has an atlas. -/
private lemma exists_atlas {d r : ℕ} {f y : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hy : ¬ f ∣ y) (hyr : y.IsHomogeneous r)
    {J : Id5} (hj : J.IsPrime) (ht : J.height = 2) (hfj : f ∈ J) (hyj : y ∈ J)
    (hhom : J.IsHomogeneous 𝒢) : ∃ N, d + r ≤ N ∧ Nonempty (Atlas f y J N r) := by
  classical
  have := isDomain_cone hd hf hn
  have hd' : (dualIdeal f y J).IsHomogeneous 𝒢 := by
    apply homog_colon hhom
    apply Ideal.homogeneous_span
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl)
    · exact ⟨_, hf⟩
    · exact ⟨_, hyr⟩
  obtain ⟨n₁, h₁⟩ := homog_gens hhom
  obtain ⟨n₂, h₂⟩ := homog_gens hd'
  let N := d + r + n₁ + n₂
  have hN : d + r ≤ N := by dsimp [N]; omega
  have hpos : 1 ≤ N + N - r := by omega
  obtain ⟨s, hs, hht⟩ := choose_cuts (GoodPatch f y J N r) 4
    (choose_patch hd hf hn hy hyr hj ht hfj hyj hN
      (fun K h => h₁ K fun m hm => h m (by dsimp [N]; omega))
      (fun K h => h₂ K fun m hm => h m (by dsimp [N]; omega)))
  obtain ⟨L, hL, ha, htop⟩ := final_linear hn.1 (by exact_mod_cast hht :
    4 ≤ (Ideal.span (Set.range s)).height)
  have hz (v : Vec5) (hl : eval v L = 0) (he : ∀ i, eval v (s i) = 0) : v = 0 := by
    apply height_five htop
    refine sup_le (Ideal.span_le.mpr ?_) ((RingHom.ker _).span_singleton_le_iff_mem.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, scale_pure _ (hs i).1, he i, map_zero]
    · rw [RingHom.mem_ker, scale_pure _ hL, hl, map_zero]
  choose a h₃ h₄ hrest using fun i => (hs i).2.2
  choose b h₅ h₆ hab using hrest
  have hmix (i j : Patch) : a i * b j ∈ Ideal.span {f, y} := by
    rw [mul_comm]; exact Submodule.mem_colon.mp (h₅ j) _ (h₃ i)
  choose U hU eU using fun i j => quotient_pair hf hyr (h₄ i) (h₆ j) (hmix i j)
  let T : PairData := fun i j => if i = j then s i else U i j
  have hdiag (i) : T i i = s i := by simp [T]
  have hdeg (i j) : (T i j).IsHomogeneous (N + N - r) := by
    dsimp [T]; split
    · exact (hs i).1
    · exact hU i j
  have repr (i j) : f ∣ a i * b j - y * T i j := by
    by_cases he : i = j
    · subst j; rw [hdiag]; exact hab i
    · simpa [T, he] using eU i j
  let Q := Ideal.Quotient.mk (Ideal.span {f})
  have hq : Q y ≠ 0 := fun h =>
    hy (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hmul (i j) : Q y * Q (T i j) = Q (a i) * Q (b j) := by
    have h : Q (a i * b j - y * T i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (repr i j))
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
    exact h.symm
  have hdiv (i j k) : f ∣ T i j * T j k - s j * T i k := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    apply mul_left_cancel₀ (mul_ne_zero hq hq)
    change Q y * Q y * Q (T i j * T j k) = Q y * Q y * Q (s j * T i k)
    rw [map_mul, map_mul, ← hdiag j, mul_mul_mul_comm (Q y) (Q y),
      mul_mul_mul_comm (Q y) (Q y), hmul, hmul, hmul, hmul]
    ring
  choose E hE using hdiv
  refine ⟨N, hN, ⟨⟨L, s, T, E, a, b, hL, ha, hz, ?_, hpos, by exact_mod_cast hht,
    fun i => ⟨h₃ i, h₄ i⟩, fun i => ⟨h₅ i, h₆ i⟩, repr, hdeg, hdiag, hE⟩⟩⟩
  exact fun i h => (hs i).2.1 (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))

end TraceCharts

/-! ### Lifting sections to all powers of `f` -/

section Algebraization

/-- The class modulo `f`. -/
private abbrev residual (f : Forms) := Ideal.Quotient.mk (Ideal.span {f})

/-- Transition functions modulo `f ^ (m + 1)`, for the powers `s i ^ 3 ^ m` of the forms `s i`. -/
private structure Level (f : Forms) (s : Patch → Forms) (n m : ℕ) where
  /-- The transition functions. -/
  T : PairData
  /-- The quotients by `f ^ (m + 1)` in the cocycle condition. -/
  E : TripleData
  pure : ∀ i j, (T i j).IsHomogeneous (n * 3 ^ m)
  diag : ∀ i, T i i = s i ^ (3 ^ m)
  eqn : CocycleMod (fun i => s i ^ (3 ^ m)) T E (f ^ (m + 1))

/-- Compatible transition functions modulo all powers of `f`. -/
private structure Tower (f : Forms) (s : Patch → Forms) (n : ℕ) where
  /-- The transition functions of level `m`. -/
  obj : ∀ m, Level f s n m
  prev : ∀ m i j, f ^ (m + 1) ∣ (obj (m + 1)).T i j -
    (obj m).T i j * (s i ^ (3 ^ m) * s j ^ (3 ^ m))

/-- If the nodes impose independent conditions on the forms of degree `2 * d - 5`, the transition
functions of an atlas lift to all powers of `f`. -/
private lemma atlas_tower {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    {y : Forms} {J : Id5} {N r : ℕ} (A : Atlas f y J N r) :
    ∃ F : Tower f A.s (N + N - r), (F.obj 0).T = A.T := by
  let n := N + N - r
  have := isDomain_cone hd hf hn
  have hstep (m : ℕ) (u : Level f A.s n m) : ∃ v : Level f A.s n (m + 1), ∀ i j,
      f ^ (m + 1) ∣ v.T i j - u.T i j * (A.s i ^ (3 ^ m) * A.s j ^ (3 ^ m)) := by
    let q := n * 3 ^ m - 1
    have hp : 0 < n := A.degree
    have he : n * 3 ^ m = q + 1 := (Nat.succ_pred_eq_of_pos (by positivity : 0 < n * 3 ^ m)).symm
    have hs (i) : (A.s i ^ (3 ^ m)).IsHomogeneous (q + 1) := by
      rw [← he, ← u.diag]; exact u.pure _ _
    have hu (i j) : (u.T i j).IsHomogeneous (q + 1) := by rw [← he]; exact u.pure _ _
    have hreg (i) : residual f (A.s i ^ (3 ^ m)) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ (A.regular i)
    have hz (x : Vec5) (hL : eval x A.L = 0) (h : ∀ i, eval x (A.s i ^ (3 ^ m)) = 0) : x = 0 := by
      apply A.base x hL
      intro i
      exact by_contra fun hi => pow_ne_zero _ hi ((map_pow (eval x) _ _).symm.trans (h i))
    obtain ⟨T, E, ht, hdiag, hprev, hE⟩ :=
      lift_step hd hf hn hind A.linear A.avoids hs hu hz hreg u.eqn u.diag
    refine ⟨⟨T, E, ?_, ?_, ?_⟩, hprev⟩
    · intro i j
      rw [pow_succ, ← mul_assoc, he, mul_comm]; exact ht i j
    · intro i; rw [hdiag, ← pow_mul, pow_succ]
    · simp only [pow_succ 3 m, pow_mul]; exact hE
  let start : Level f A.s n 0 := ⟨A.T, A.E, by simpa [n] using A.pure,
    by simpa using A.diag, by simpa using A.eqn⟩
  choose step h using hstep
  let levels : ∀ m, Level f A.s n m := fun m => Nat.rec start step m
  exact ⟨⟨levels, fun m => h m (levels m)⟩, rfl⟩

/-- The differential of the Koszul complex of `s`, from patches to pairs. -/
private def d1 (s a : Patch → Forms) (i j : Patch) := s i * a j - s j * a i

/-- The `s i` are nonzero forms of the same positive degree `n`, and the origin is their only common
zero with the linear form `L`. -/
private structure RegularPatches (s : Patch → Forms) (n : ℕ) (L : Forms) : Prop where
  pos : 0 < n
  homogeneous : ∀ i, (s i).IsHomogeneous n
  linear : L.IsHomogeneous 1
  zero : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0
  ne : ∀ i, s i ≠ 0

namespace RegularPatches

variable {s : Patch → Forms} {n : ℕ} {L : Forms}

private lemma power (h : RegularPatches s n L) {k : ℕ} (hk : 0 < k) :
    RegularPatches (fun i => s i ^ k) (n * k) L := by
  refine ⟨Nat.mul_pos h.pos hk, fun i => (h.homogeneous i).pow k, h.linear, ?_,
    fun i => pow_ne_zero k (h.ne i)⟩
  intro v hv he
  apply h.zero v hv
  intro i
  exact by_contra fun hi => pow_ne_zero k hi ((map_pow (eval v) _ _).symm.trans (he i))

private lemma raw (h : RegularPatches s n L) (v : Vec5) (h₀ : eval v (s 0) = 0)
    (h₁ : eval v (s 1) = 0) (h₂ : eval v (s 2) = 0) (h₃ : eval v (s 3) = 0)
    (hl : eval v L = 0) : v = 0 := h.zero v hl (by intro i; fin_cases i <;> assumption)

private lemma cancel (h : RegularPatches s n L) {x : Forms} (h₁ : s 0 ∣ s 1 * x) : s 0 ∣ x :=
  remove_third (h.homogeneous 2) (h.homogeneous 3) (h.homogeneous 0) h.linear
    (h.homogeneous 1) h.pos (fun v ha hb hc hd => h.raw v hd ha hb hc)
    (Ideal.mem_span_singleton.mpr h₁)

private lemma exact_one (h : RegularPatches s n L) (a : Patch → Forms)
    (he : ∀ i j, d1 s a i j = 0) : ∃ b : Forms, ∀ i, a i = s i * b := by
  have eq (i) : s 0 * a i = s i * a 0 := sub_eq_zero.mp (he 0 i)
  obtain ⟨b, hb⟩ := h.cancel (x := a 0) ⟨a 1, (eq 1).symm⟩
  refine ⟨b, fun i => mul_left_cancel₀ (h.ne 0) ?_⟩
  rw [eq, hb, mul_left_comm]

private lemma exact_two (h : RegularPatches s n L) (b : PairData)
    (he : ∀ i j k, del2 s b i j k = 0) : ∃ a : Patch → Forms, ∀ i j, b i j = d1 s a i j := by
  have he₀ := he 2 0 1
  unfold del2 at he₀
  have hb : b 0 1 ∈ Ideal.span {s 0, s 1} := by
    apply remove_second (h.homogeneous 3) (h.homogeneous 0) (h.homogeneous 1) h.linear
      (h.homogeneous 2) h.pos h.pos (fun v ha hb hc hd => h.raw v hc hd ha hb)
    exact Ideal.mem_span_pair.mpr ⟨b 2 1, -b 2 0, by linear_combination -he₀⟩
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hb
  have hd (i) : s 0 ∣ b 0 i - s i * y := by
    apply h.cancel
    have hm := he 0 1 i
    unfold del2 at hm
    exact ⟨b 1 i + s i * x, by linear_combination -hm - s i * hxy⟩
  choose a ha using hd
  have h₀ : a 0 = -y := by
    apply mul_left_cancel₀ (h.ne 0)
    have he' := he 0 0 0
    unfold del2 at he'
    have eq : b 0 0 = 0 := by
      apply mul_left_cancel₀ (h.ne 0); linear_combination he'
    rw [← ha, eq]; ring
  refine ⟨a, fun i j => mul_left_cancel₀ (h.ne 0) ?_⟩
  have eq := he 0 i j
  unfold del2 at eq
  unfold d1
  linear_combination eq + s i * ha j - s j * ha i

private lemma exact_mod_one (h : RegularPatches s n L) {g : Forms} (hg : g ≠ 0)
    (a : Patch → Forms) (he : ∀ i j, g ∣ d1 s a i j) :
    ∃ b : Forms, ∀ i, g ∣ a i - s i * b := by
  choose B hB using he
  have hcy (i j k) : del2 s B i j k = 0 := by
    apply mul_left_cancel₀ hg
    unfold del2
    have e₁ := hB j k
    have e₂ := hB i k
    have e₃ := hB i j
    unfold d1 at e₁ e₂ e₃
    linear_combination -s i * e₁ + s j * e₂ - s k * e₃
  obtain ⟨u, hu⟩ := h.exact_two B hcy
  have hc (i j) : d1 s (fun i => a i - g * u i) i j = 0 := by
    have ht := hB i j
    rw [hu] at ht
    unfold d1 at ht ⊢
    linear_combination ht
  obtain ⟨b, hb⟩ := h.exact_one _ hc
  exact ⟨b, fun i => ⟨u i, by linear_combination hb i⟩⟩

private lemma exact_mod_two (h : RegularPatches s n L) {g : Forms} (hg : g ≠ 0)
    (b : PairData) (he : ∀ i j k, g ∣ del2 s b i j k) :
    ∃ a : Patch → Forms, ∀ i j, g ∣ b i j - d1 s a i j := by
  choose B hB using he
  have hz : del3 s B 0 1 2 3 = 0 := by
    apply mul_left_cancel₀ hg
    have h₀ := hB 1 2 3
    have h₁ := hB 0 2 3
    have h₂ := hB 0 1 3
    have h₃ := hB 0 1 2
    unfold del2 at h₀ h₁ h₂ h₃
    unfold del3
    linear_combination -s 0 * h₀ + s 1 * h₁ - s 2 * h₂ + s 3 * h₃
  obtain ⟨u, v, w, x, y, z, hu, hv, hw, hx⟩ := koszul_four h.homogeneous h.linear h.pos h.zero
    (h.ne 3) (a := B 1 2 3) (b := B 0 2 3) (c := B 0 1 3) (d := B 0 1 2) hz
  let V : PairData := ![![0, u, v, w], ![0, 0, x, y], ![0, 0, 0, z], ![0, 0, 0, 0]]
  let r := fun i j => b i j - g * V i j
  let t := fun i j => if i < j then r i j else if j < i then -r j i else 0
  have skew (i j) : t i j = -t j i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [t, hij, not_lt.mpr hij.le]
    · simp [t, hij]
    · simp [t, hij, not_lt.mpr hij.le]
  have hcy (i j k) : del2 s t i j k = 0 := by
    apply sorted_three (fun i j k => del2 s t i j k = 0) _ _ _ i j k
    · intro i j k e
      dsimp [del2] at e ⊢
      rw [skew j i]; linear_combination -e
    · intro i j k e
      dsimp [del2] at e ⊢
      rw [skew k j]; linear_combination -e
    · intro i j k hij hjk
      rcases hij.eq_or_lt with heq | h₁
      · subst j; simp [del2, t]
      rcases hjk.eq_or_lt with heq | h₂
      · subst k; simp [del2, t]
      have hb := hB i j k
      have e : B i j k = del2 s V i j k := by
        have q : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
            (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) :=
          (show ∀ i j k : Fin 4, i < j → j < k →
          (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
          (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) by decide) i j k h₁ h₂
        rcases q with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hx
        · exact hw
        · exact hv
        · exact hu
      rw [e] at hb
      simp only [del2, t, h₁, h₂, h₁.trans h₂, ↓reduceIte, r] at hb ⊢
      linear_combination hb
  obtain ⟨a, ha⟩ := h.exact_two t hcy
  refine ⟨a, fun i j => ?_⟩
  rw [← ha]
  have sat (p : Forms) (hp : ∀ i, g ∣ s i * p) : g ∣ p := by
    choose c hc using hp
    have he (i j) : d1 s c i j = 0 := by
      apply mul_left_cancel₀ hg
      unfold d1
      linear_combination -s i * hc j + s j * hc i
    obtain ⟨z, hz⟩ := h.exact_one c he
    refine ⟨z, mul_left_cancel₀ (h.ne 0) ?_⟩
    rw [hc, hz]; ring
  rcases lt_trichotomy i j with hlt|hij|hlt
  · simp [t, r, hlt]
  · subst j
    simp only [t, lt_self_iff_false, ↓reduceIte, sub_zero]
    apply sat
    intro k
    refine ⟨B k i i, ?_⟩
    simpa [del2] using hB k i i
  · have hsum : g ∣ b i j + b j i := by
      apply sat; intro k
      have hx := hB k i j
      have hy := hB k j i
      unfold del2 at hx hy
      exact ⟨B k i j + B k j i, by linear_combination hx + hy⟩
    simp only [t, r, hlt, not_lt.mpr hlt.le, ↓reduceIte, sub_neg_eq_add, ← add_sub_assoc]
    exact dvd_sub hsum (dvd_mul_right _ _)

end RegularPatches

/-- The indices of a pair of sections. -/
private abbrev Two := Fin 2

/-- Tables of two rows and two columns. -/
private abbrev Table (R : Type) := Two → Two → R

/-- For some `s 0, s 1` without a common denominator, the matrix with entries `s i * s j * A k l`
lifts to a matrix of polynomials whose minors with the entry at `((0, 0), (0, 0))` vanish. -/
private def Paired (f : Forms) (A : Table (Cone f)) : Prop :=
  ∃ (s : Two → Cone f) (M : (Two × Two) → (Two × Two) → Forms),
    NoDenom s 0 ∧ (∀ i j k l, residual f (M (i, k) (j, l)) = s i * s j * A k l) ∧
    ∀ i j, M i j * M (0, 0) (0, 0) = M i (0, 0) * M (0, 0) j

/-- The exponent `1 + 3 + ⋯ + 3 ^ (m - 1)`. -/
private def half (m : ℕ) := (3 ^ m - 1) / 2

private lemma half_succ (m : ℕ) : half (m + 1) = half m + 3 ^ m := by
  unfold half
  rw [pow_succ]
  have : 0 < 3 ^ m := by positivity
  omega

private lemma twice_half (m : ℕ) : 3 ^ m = half m + half m + 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [half_succ, pow_succ]; omega

private lemma Tower.reg {f L : Forms} {n : ℕ} {s : Patch → Forms} (F : Tower f s n)
    (hn : 0 < n) (hL : L.IsHomogeneous 1) (hreg : ∀ i, residual f (s i) ≠ 0)
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0) :
    RegularPatches s n L := by
  refine ⟨hn, fun i => ?_, hL, hz, fun i he => hreg i (by rw [he, map_zero])⟩
  have h := (F.obj 0).pure i i
  simpa [(F.obj 0).diag] using h

/-- The section with components `Z i` of degree `p` lifts to level `m` after multiplication by `u`,
the class of a form of degree `k`: some forms `Y i` with class `s i ^ half m * u * Z i` satisfy
`s i ^ 3 ^ m * Y j = T i j * Y i` modulo `f ^ (m + 1)`. -/
private def Supports (f : Forms) (s : Patch → Forms) (n m : ℕ) (T : PairData) (p k : ℕ)
    (Z : Patch → Forms) (u : Cone f) :=
  ∃ Y : Patch → Forms, (∀ i, (Y i).IsHomogeneous (n * half m + (p + k))) ∧
    (∀ i, residual f (Y i) = residual f (s i) ^ half m * (u * residual f (Z i))) ∧
    ∀ i j, f ^ (m + 1) ∣ s i ^ (3 ^ m) * Y j - T i j * Y i

/-- Exactness of the Koszul complex at the patches, for forms and modulo `g`. -/
private lemma divide_patch {n m : ℕ} {g L : Forms} (hg : g ≠ 0) {r : ℕ} (hg' : g.IsHomogeneous r)
    {s : Patch → Forms} (h : RegularPatches s n L) {a : Patch → Forms}
    (ha : ∀ i, (a i).IsHomogeneous (n + m)) (he : ∀ i j, g ∣ d1 s a i j) :
    ∃ b : Forms, b.IsHomogeneous m ∧ ∀ i, g ∣ a i - s i * b := by
  obtain ⟨b, hb⟩ := h.exact_mod_one hg a he
  refine ⟨part m b, pure_part .., fun i => ?_⟩
  have hp := part_dvd hg' (hb i) (n + m)
  have hsub (x y : Forms) : part (n + m) (x - y) = part (n + m) x - part (n + m) y := by simp [part]
  rwa [hsub, part_self (ha i), part_mul (h.homogeneous i)] at hp

/-- The product of a lifted section and of a lifted section of the dual system is a form `P` modulo
`f ^ (m + 1)`. -/
private lemma make_product {n m p q k : ℕ} {f L : Forms} [IsDomain (Cone f)]
    {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) {s : Patch → Forms}
    (h : RegularPatches s n L) (hreg : ∀ i, residual f (s i) ≠ 0) (hk : n ≤ k)
    {Z W Y B : Patch → Forms} {M u v : Cone f} {T : PairData}
    (hy : ∀ i, (Y i).IsHomogeneous (n * half m + (p + k)))
    (hb : ∀ i, (B i).IsHomogeneous (n * half m + (q + k)))
    (ey : ∀ i, residual f (Y i) = residual f (s i) ^ half m * (u * residual f (Z i)))
    (eb : ∀ i, residual f (B i) = residual f (s i) ^ half m * (v * residual f (W i)))
    (hY : ∀ i j, f ^ (m + 1) ∣ s i ^ (3 ^ m) * Y j - T i j * Y i)
    (hB : ∀ i j, f ^ (m + 1) ∣ s i ^ (3 ^ m) * B j - T j i * B i)
    (he : ∀ i, residual f (Z i * W i) = residual f (s i) * M) :
    ∃ P : Forms, P.IsHomogeneous (p + q + 2 * k - n) ∧ residual f P = u * v * M ∧
      ∀ i, f ^ (m + 1) ∣ Y i * B i - s i ^ (3 ^ m) * P := by
  have hh := h.power (show 0 < 3 ^ m by positivity)
  let a := fun i => Y i * B i
  have ha (i) : (a i).IsHomogeneous (n * 3 ^ m + (p + q + 2 * k - n)) := by
    have eq : n * 3 ^ m + (p + q + 2 * k - n) = n * half m + (p + k) + (n * half m + (q + k)) := by
      rw [twice_half, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [eq]; exact (hy i).mul (hb i)
  have hc (i j) : f ^ (m + 1) ∣ d1 (fun i => s i ^ (3 ^ m)) a i j := by
    obtain ⟨x, hx⟩ := hY i j
    obtain ⟨z, hz⟩ := hB j i
    refine ⟨x * B j - z * Y i, ?_⟩
    dsimp [a, d1]; linear_combination B j * hx - Y i * hz
  obtain ⟨P, hP, hp⟩ := divide_patch (pow_ne_zero _ hf0) (hf.pow (m + 1)) hh ha hc
  refine ⟨P, hP, ?_, hp⟩
  let Q := residual f
  have heq : Q (a 0 - s 0 ^ (3 ^ m) * P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ((dvd_pow_self f (Nat.succ_ne_zero m)).trans (hp 0)))
  dsimp [a, Q] at heq
  rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow, ey, eb] at heq
  apply mul_left_cancel₀ (pow_ne_zero (3 ^ m) (hreg 0))
  rw [← heq, twice_half, pow_succ, pow_add]
  have hz := he 0
  rw [map_mul] at hz
  linear_combination (residual f (s 0) ^ half m) ^ 2 * u * v * hz

/-- A form of degree less than `d * m` that `f ^ m` divides is zero. -/
private lemma small_minor {f : Forms} {d n m : ℕ} (hf : f.IsHomogeneous d) {x : Forms}
    (hx : x.IsHomogeneous n) (hlt : n < d * m) (hm : f ^ m ∣ x) : x = 0 := by
  by_contra h
  obtain ⟨y, he⟩ := hm
  rw [he] at hx h
  obtain ⟨j, hj⟩ := pure_factor (g := y) (h := f ^ m) (d := n)
    (by rwa [mul_comm]) (by rwa [mul_comm])
  have eq := ((hf.pow m).mul hj).inj_right hx h
  omega

/-- If `t * A i j` is `u i * v j` modulo `f ^ m`, for a prime `f` that does not divide `t`, then
`f ^ m` divides the minors of `A`. -/
private lemma minors_zero {α : Type} {A : α → α → Forms} {u v : α → Forms} {t f : Forms} {m : ℕ}
    (hf : Prime f) (ht : ¬f ∣ t) (h : ∀ i j, f ^ m ∣ u i * v j - t * A i j)
    (i j c : α) : f ^ m ∣ A i j * A c c - A i c * A c j := by
  let Q := Ideal.Quotient.mk (Ideal.span {f ^ m})
  have he (a b) : Q t * Q (A a b) = Q (u a) * Q (v b) := by
    have eq : Q (u a * v b - t * A a b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (h a b))
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at eq
    exact eq.symm
  have hd : f ^ m ∣ t ^ 2 * (A i j * A c c - A i c * A c j) := by
    rw [← Ideal.mem_span_singleton]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q _ = 0
    rw [mul_sub, map_sub, sub_eq_zero, map_mul, map_mul, map_mul, map_mul, map_pow, sq,
      mul_mul_mul_comm (Q t) (Q t), mul_mul_mul_comm (Q t) (Q t), he, he, he, he]
    ring
  exact hf.pow_dvd_of_dvd_mul_left m (fun h => ht (hf.dvd_of_dvd_pow h)) hd

/-- The table of the products of two sections `Z k` and two sections `W l` of the dual system is
paired, if after multiplication by `t 0` and `t 1` they all lift to a level `m` that is large
compared with the degrees. -/
private lemma paired_of_supports {d n : ℕ} {f L : Forms} (hf : f.IsHomogeneous d)
    [IsDomain (Cone f)] (hf0 : f ≠ 0) (hL : L.IsHomogeneous 1) (hn : 0 < n)
    {s : Patch → Forms} (hreg : ∀ i, residual f (s i) ≠ 0)
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (F : Tower f s n) (Z W : Two → Patch → Forms) (p q : Two → ℕ)
    (M : Table (Cone f)) (hm : ∀ i k l, residual f (Z k i * W l i) = residual f (s i) * M k l)
    (b m : ℕ) (hb : n ≤ b) (hbound : ∀ k l, p k + q l + p 0 + q 0 + 4 * b < d * (m + 1))
    (t : Two → Cone f) (ht : NoDenom t 0)
    (hu : ∀ i k, Supports f s n m (F.obj m).T (p k) b (Z k) (t i))
    (hv : ∀ i k, Supports f s n m (fun i j => (F.obj m).T j i) (q k) b (W k) (t i)) :
    Paired f M := by
  let I := Two × Two
  choose U hU eu hu' using hu
  choose V hV ev hv' using hv
  let e (i j : I) := p i.2 + q j.2 + 2 * b - n
  have H (i j : I) : ∃ a : Forms, a.IsHomogeneous (e i j) ∧
      residual f a = t i.1 * t j.1 * M i.2 j.2 ∧
      f ^ (m + 1) ∣ U i.1 i.2 0 * V j.1 j.2 0 - s 0 ^ (3 ^ m) * a := by
    obtain ⟨a, ha, he, hh⟩ := make_product hf hf0 (F.reg hn hL hreg hz) hreg hb
      (hU i.1 i.2) (hV j.1 j.2) (eu i.1 i.2) (ev j.1 j.2) (hu' i.1 i.2) (hv' j.1 j.2)
      (fun l => hm l i.2 j.2)
    exact ⟨a, ha, he, hh 0⟩
  choose A hA hM hdiv using H
  refine ⟨t, A, ht, fun i j k l => hM (i, k) (j, l), fun i j => ?_⟩
  let c : I := (0, 0)
  have hprime := (Ideal.span_singleton_prime hf0).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (inferInstance : IsDomain (Cone f)))
  have hns : ¬f ∣ s 0 ^ (3 ^ m) := fun h => hreg 0 (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (hprime.dvd_of_dvd_pow h)))
  have hmin := minors_zero (A := A) (u := fun i => U i.1 i.2 0) (v := fun j => V j.1 j.2 0)
    hprime hns hdiv i j c
  have hm₁ := (hA i j).mul (hA c c)
  have hm₂ := (hA i c).mul (hA c j)
  have heq : e i c + e c j = e i j + e c c := by dsimp [e, c]; omega
  rw [heq] at hm₂
  apply sub_eq_zero.mp
  apply small_minor hf (hm₁.sub hm₂) _ hmin
  have := hbound i.2 j.2
  dsimp [e, c]; omega

section Multipliers

/-- The polynomials in three variables. -/
private abbrev Ternary := MvPolynomial (Fin 3) ℂ

/-- The ternary forms of degree `k`. -/
private abbrev H3 (k : ℕ) := homogeneousSubmodule (Fin 3) ℂ k

/-- Some linear form raises the height of an ideal of height `n ≤ 4`. -/
private lemma linear_step {I : Id5} {n : ℕ} (hn : n ≤ 4) (hi : (n : ℕ∞) ≤ I.height) :
    ∃ L : Forms, L.IsHomogeneous 1 ∧ (↑(n + 1 : ℕ) : ℕ∞) ≤ (I ⊔ Ideal.span {L}).height := by
  classical
  let U := {K | K ∈ I.minimalPrimes ∧ K.height ≤ n}
  have hu : U.Finite := (I.finite_minimalPrimes_of_isNoetherianRing Forms).subset fun _ h => h.1
  have := hu.to_subtype
  obtain ⟨L, _, hl, he⟩ := avoid_in_degree (J := ⊤) (n := 1) (fun i : U => i.val) (fun i => by
    obtain ⟨l, h, hl⟩ := proper_line (i.property.2.trans (by exact_mod_cast hn))
    exact ⟨l, Submodule.mem_top, h, hl⟩)
  refine ⟨L, hl, ?_⟩
  rw [Ideal.height_eq_inf_minimalPrimes, Nat.cast_succ]
  apply le_iInf₂
  intro P hp
  have := hp.isPrime
  obtain ⟨K, hk, hle⟩ := Ideal.exists_minimalPrimes_le (show I ≤ P from (sup_le_iff.mp hp.le).1)
  have := hk.isPrime
  have hLp := P.span_singleton_le_iff_mem.mp (sup_le_iff.mp hp.le).2
  by_cases hc : K.height ≤ n
  · have hlt := lt_of_le_not_ge hle (fun h => he ⟨K, hk, hc⟩ (h hLp))
    exact (add_le_add_left (hi.trans (Ideal.height_mono hk.le)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  · exact (Order.add_one_le_of_lt (lt_of_not_ge hc)).trans (Ideal.height_mono hle)

/-- If the prime form `f` does not divide the form `s`, the origin is the only common zero of `f`,
`s` and some three linear forms. -/
private lemma supplementary {d n : ℕ} {f s : Forms} (hf : f.IsHomogeneous d)
    (hs : s.IsHomogeneous n) (hp : Prime f) (h : ¬ f ∣ s) :
    ∃ B : Fin 3 → Forms, (∀ i, (B i).IsHomogeneous 1) ∧
      ∀ v : Vec5, eval v f = 0 → eval v s = 0 → (∀ i, eval v (B i) = 0) → v = 0 := by
  have hi : (2 : ℕ∞) ≤ (Ideal.span {f, s}).height := by
    have := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have h₁ : (⊥ : Id5) < Ideal.span {f} := bot_lt_iff_ne_bot.mpr
      (fun he => hp.ne_zero (Ideal.span_singleton_eq_bot.mp he))
    have hl := Ideal.height_add_one_le_of_lt_of_isPrime h₁
    rw [Ideal.height_bot, zero_add] at hl
    rw [Ideal.height_eq_inf_minimalPrimes]
    apply le_iInf₂
    intro K hK
    have := hK.isPrime
    have lt : Ideal.span {f} < K := lt_of_le_not_ge
      (K.span_singleton_le_iff_mem.mpr (hK.le (Ideal.subset_span (by simp))))
      (fun he => h (Ideal.mem_span_singleton.mp (he (hK.le (Ideal.subset_span (by simp))))))
    exact (add_le_add_left hl 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  obtain ⟨x, hx, h1⟩ := linear_step (n := 2) (by decide) (I := Ideal.span {f, s})
    (by exact_mod_cast hi)
  obtain ⟨y, hy, h2⟩ := linear_step (by decide) h1
  obtain ⟨z, hz, h3⟩ := linear_step (by decide) h2
  refine ⟨![x, y, z], fun i => ?_, fun v hv hv' he => ?_⟩
  · fin_cases i <;> first | exact hx | exact hy | exact hz
  have hmem {p : Forms} {k : ℕ} (hp : p.IsHomogeneous k) (e : eval v p = 0) :
      p ∈ RingHom.ker (scale (eval v)) := by
    rw [RingHom.mem_ker, scale_pure _ hp, e, map_zero]
  apply height_five (show 5 ≤ _ from h3)
  rw [Ideal.span_insert]
  simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem]
  exact ⟨⟨⟨⟨hmem hf hv, hmem hs hv'⟩, hmem hx (he 0)⟩, hmem hy (he 1)⟩, hmem hz (he 2)⟩

private lemma eval_subst {σ τ : Type} (G : σ → MvPolynomial τ ℂ) (v : τ → ℂ)
    (p : MvPolynomial σ ℂ) :
    eval v (aeval G p) = eval (fun i => eval v (G i)) p := by
  have h : (eval v).comp (aeval G : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ).toRingHom =
      eval (fun i => eval v (G i)) := by ext <;> simp
  exact DFunLike.congr_fun h p

/-- A nonzero form of positive degree in these three linear forms is a nonzerodivisor modulo `f` and
`s`. -/
private lemma ternary_regular {d n k : ℕ} {f s : Forms} (hf : f.IsHomogeneous d)
    (hs : s.IsHomogeneous n) {B : Fin 3 → Forms} (hb : ∀ i, (B i).IsHomogeneous 1)
    (hz : ∀ v : Vec5, eval v f = 0 → eval v s = 0 → (∀ i, eval v (B i) = 0) → v = 0)
    {p : Ternary} (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (hk : 0 < k) {a : Forms}
    (ha : aeval B p * a ∈ Ideal.span {f, s}) : a ∈ Ideal.span {f, s} := by
  obtain ⟨x, hx⟩ : ∃ x, eval x p ≠ 0 := by
    by_contra! h
    exact hp0 (hp.eq_zero_of_forall_eval_eq_zero h)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simpa [zero_pow hk.ne'] using hp.eval_smul 0 (0 : Fin 3 → ℂ))
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx0
  change x r ≠ 0 at hr
  let v := fun i : Fin 2 => B (r.succAbove i) - C (x (r.succAbove i) / x r) * B r
  have hv (i) : (v i).IsHomogeneous 1 := (hb _).sub ((hb _).C_mul _)
  apply remove_second (hv 0) hf hs (hv 1) (by simpa using hp.aeval B hb) hk (by decide) _ ha
  intro y hy h₀ h₁ h₂ h₃
  have hh (i) : eval y (v i) = 0 := by fin_cases i <;> assumption
  let c := eval y (B r) / x r
  have he : (fun i => eval y (B i)) = c • x := by
    funext i
    by_cases hi : i = r
    · subst i; exact (div_mul_cancel₀ _ hr).symm
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have e := hh j
    dsimp [v] at e
    rw [map_sub, map_mul, eval_C, sub_eq_zero] at e
    rw [Pi.smul_apply, smul_eq_mul, e]
    dsimp [c]; ring
  rw [eval_subst, he, hp.eval_smul] at hy
  have hc : c = 0 := by_contra fun h => mul_ne_zero (pow_ne_zero _ h) hx hy
  rw [hc, zero_smul] at he
  exact hz y h₁ h₂ (fun i => congrFun he i)

/-- The ternary forms of degree `2 * k` form a space of dimension at least `(k + 1) ^ 2`. -/
private lemma ternary_size (k : ℕ) : (k + 1) ^ 2 ≤ finrank ℂ (H3 (2 * k)) := by
  classical
  let S : Set (Fin 3 →₀ ℕ) := {x | x.degree = 2 * k}
  have hs : S.Finite := (Finsupp.finite_of_degree_le (σ := Fin 3) (2 * k)).subset
    fun x h => le_of_eq h
  have := hs.to_subtype
  let A := Fin (k + 1) × Fin (k + 1)
  let j (a : A) : Fin 3 →₀ ℕ := Finsupp.single 0 a.1.val + Finsupp.single 1 a.2.val +
    Finsupp.single 2 (2 * k - a.1.val - a.2.val)
  have hj (a) : j a ∈ S := by
    change (j a).degree = 2 * k
    simp only [j, map_add, Finsupp.degree_single]; omega
  have hfi : Function.Injective (fun a : A => (⟨j a, hj a⟩ : S)) := by
    intro a b h
    have he : j a = j b := congrArg Subtype.val h
    have h₀ := DFunLike.congr_fun he 0
    have h₁ := DFunLike.congr_fun he 1
    exact Prod.ext (Fin.ext (by simpa [j, Finsupp.single_apply] using h₀))
      (Fin.ext (by simpa [j, Finsupp.single_apply] using h₁))
  rw [H3, homogeneousSubmodule_eq_finsupp_supported]
  change (k + 1) ^ 2 ≤ finrank ℂ (restrictSupport ℂ S)
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ S)]
  simpa [A, sq, Nat.card_prod] using Nat.card_le_card_of_injective _ hfi

/-- A space of forms of degree `2 * k` of codimension less than `(k + 1) ^ 2` contains a
nonzerodivisor modulo `f` and `s` that `f` does not divide. -/
private lemma find_mult {d n k : ℕ} {f s : Forms} (hf : f.IsHomogeneous d) (hs : s.IsHomogeneous n)
    (hp : Prime f) (h : ¬f ∣ s) (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (V : Submodule ℂ (H (2 * k))) (hV : finrank ℂ (↥(H (2 * k)) ⧸ V) < (k + 1) ^ 2) :
    ∃ t : H (2 * k), t ∈ V ∧ (¬f ∣ t.val) ∧
      ∀ z, t.val * z ∈ Ideal.span {f, s} → z ∈ Ideal.span {f, s} := by
  obtain ⟨B, hB, hz⟩ := supplementary hf hs hp h
  have := finiteDimensional_H (2 * k)
  let A : H3 (2 * k) →ₗ[ℂ] H (2 * k) :=
    ((aeval B : Ternary →ₐ[ℂ] Forms).toLinearMap.domRestrict (H3 (2 * k))).codRestrict _
      (fun z => show (aeval B z.val).IsHomogeneous _ from by
        simpa using (show z.val.IsHomogeneous (2 * k) from z.property).aeval B hB)
  have hne : (V.mkQ.comp A).ker ≠ ⊥ := by
    intro he
    exact not_lt.mpr ((ternary_size k).trans
      (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he))) hV
  obtain ⟨z, hz', hz0⟩ := (V.mkQ.comp A).ker.ne_bot_iff.mp hne
  have hz'' : z.val ≠ 0 := fun h => hz0 (Subtype.ext h)
  have ht : ∀ x : Forms, (A z).val * x ∈ Ideal.span {f, s} → x ∈ Ideal.span {f, s} :=
    fun x => ternary_regular hf hs hB hz (show z.val.IsHomogeneous (2 * k) from z.property)
      hz'' (by omega)
  refine ⟨A z, (Submodule.Quotient.mk_eq_zero V).mp hz', ?_, ht⟩
  intro hdiv
  have one := ht 1 (by
    rw [mul_one, Ideal.span_insert]
    exact Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr hdiv))
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp one
  have h1 : eval 0 f = 0 := by simpa [zero_pow hd.ne'] using hf.eval_smul 0 (0 : Vec5)
  have h2 : eval 0 s = 0 := by simpa [zero_pow hn.ne'] using hs.eval_smul 0 (0 : Vec5)
  have e' := congrArg (eval (0 : Vec5)) e
  rw [map_add, map_mul, map_mul, h1, h2, mul_zero, mul_zero, add_zero, map_one] at e'
  exact zero_ne_one e'

/-- A space of forms of degree `2 * k` of codimension less than `(k + 1) ^ 2` contains two forms
whose classes modulo `f` have no common denominator. -/
private lemma two_mult {d k : ℕ} {f : Forms} (hf : f.IsHomogeneous d) (hp : Prime f)
    (hd : 3 ≤ d) (hk : 0 < k) (V : Submodule ℂ (H (2 * k)))
    (hV : finrank ℂ (↥(H (2 * k)) ⧸ V) < (k + 1) ^ 2) :
    ∃ t : Two → H (2 * k), (∀ i, t i ∈ V) ∧ NoDenom (fun i => residual f (t i).val) 0 := by
  have hx : ¬ f ∣ X (0 : Fin 5) := by
    intro hx
    exact X_ne_zero _ (small_minor hf (isHomogeneous_X ℂ 0) (m := 1) (by omega)
      (by rwa [pow_one]))
  obtain ⟨s, hs, hfs, _⟩ := find_mult hf (isHomogeneous_X ℂ 0) hp hx (by omega) (by decide) hk V hV
  obtain ⟨t, ht, _, hreg⟩ := find_mult hf (show s.val.IsHomogeneous (2 * k) from s.property)
    hp hfs (by omega) (by omega) hk V hV
  let Q := residual f
  have eq : Ideal.comap Q (Ideal.span {Q s.val}) = Ideal.span {f, s.val} := by
    have he := Ideal.comap_map_of_surjective' Q Ideal.Quotient.mk_surjective (Ideal.span {s.val})
    rw [Ideal.map_span, Set.image_singleton, show RingHom.ker Q = Ideal.span {f} from Ideal.mk_ker,
      sup_comm, ← Ideal.span_insert] at he
    exact he
  refine ⟨![s, t], fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> assumption
  · exact fun he => hfs (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he))
  · intro a h
    obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective a : ∃ b, Q b = a)
    change Q s.val ∣ Q b
    have h₁ : Q s.val ∣ Q t.val * Q b := h 1
    rw [← map_mul, ← Ideal.mem_span_singleton, ← Ideal.mem_comap, eq] at h₁
    rw [← Ideal.mem_span_singleton, ← Ideal.mem_comap, eq]
    exact hreg b h₁

end Multipliers

/-- The dual system, with the transition functions `T j i`. -/
private def Tower.dual {f : Forms} {s : Patch → Forms} {n : ℕ} (F : Tower f s n) : Tower f s n where
  obj := fun m => {
    T := fun i j => (F.obj m).T j i
    E := fun i j k => (F.obj m).E k j i
    pure := fun i j => (F.obj m).pure j i
    diag := (F.obj m).diag
    eqn := fun i j k => by rw [mul_comm ((F.obj m).T j i)]; exact (F.obj m).eqn k j i }
  prev m i j := by
    rw [mul_comm (s i ^ (3 ^ m)) (s j ^ (3 ^ m))]
    exact F.prev m j i

section GradedProjection

variable {d : ℕ} {f : Forms}

/-- The component of degree `j` of an element of the coordinate ring; it is zero for negative
`j`. -/
private def pr (f : Forms) (j : ℤ) (x : Cone f) : Cone f :=
  if 0 ≤ j then residual f (part j.toNat (Classical.choose
    (show ∃ p, residual f p = x from Ideal.Quotient.mk_surjective x))) else 0

private lemma pr_mk (hf : f.IsHomogeneous d) (j : ℤ) (p : Forms) :
    pr f j (residual f p) = if 0 ≤ j then residual f (part j.toNat p) else 0 := by
  unfold pr
  split_ifs with hj
  · have h := (show ∃ u, residual f u = residual f p from Ideal.Quotient.mk_surjective _)
    have he : f ∣ h.choose - p := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show residual f _ = 0 by rw [map_sub, h.choose_spec, sub_self]))
    have h0 : residual f (part j.toNat (h.choose - p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (part_dvd hf he _))
    change residual f (part _ h.choose) = _
    simpa [part, sub_eq_zero] using h0
  · rfl

private lemma pr_pure (hf : f.IsHomogeneous d) {i : ℕ} {p : Forms} (hp : p.IsHomogeneous i) :
    pr f (i : ℤ) (residual f p) = residual f p := by simp [pr_mk hf, part_self hp]

private lemma pr_add (hf : f.IsHomogeneous d) (j : ℤ) (x y : Cone f) :
    pr f j (x + y) = pr f j x + pr f j y := by
  obtain ⟨u, rfl⟩ := (Ideal.Quotient.mk_surjective x : ∃ p, residual f p = x)
  obtain ⟨v, rfl⟩ := (Ideal.Quotient.mk_surjective y : ∃ p, residual f p = y)
  rw [← map_add, pr_mk hf, pr_mk hf, pr_mk hf]
  split <;> simp [part]

private lemma pr_zero (hf : f.IsHomogeneous d) (j : ℤ) : pr f j 0 = 0 := by
  simpa using (pr_add hf j 0 0).symm

private lemma pr_sub (hf : f.IsHomogeneous d) (j : ℤ) (x y : Cone f) :
    pr f j (x - y) = pr f j x - pr f j y := by
  rw [eq_sub_iff_add_eq, ← pr_add hf, sub_add_cancel]

private lemma pr_mul (hf : f.IsHomogeneous d) (j : ℤ) {i : ℕ} {p : Forms} (hp : p.IsHomogeneous i)
    (x : Cone f) : pr f j (residual f p * x) = residual f p * pr f (j - i) x := by
  obtain ⟨u, rfl⟩ := (Ideal.Quotient.mk_surjective x : ∃ p, residual f p = x)
  rw [← map_mul, pr_mk hf, pr_mk hf]
  split_ifs with h₁ h₂ h₃
  · rw [show j.toNat = i + (j - i).toNat by omega, part_mul hp, map_mul]
  · have e : part j.toNat (p * u) = 0 := by
      rw [part, map_mul, scale_pure _ hp, ← Polynomial.C_mul_X_pow_eq_monomial,
        mul_comm, ← mul_assoc, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
    rw [e, map_zero, mul_zero]
  · omega
  · rw [mul_zero]

private lemma pr_finite (hf : f.IsHomogeneous d) (x : Cone f) :
    ∃ n : ℕ, ∀ j : ℤ, n < j → pr f j x = 0 := by
  obtain ⟨u, rfl⟩ := (Ideal.Quotient.mk_surjective x : ∃ p, residual f p = x)
  refine ⟨u.totalDegree, fun j hj => ?_⟩
  rw [pr_mk hf, ite_eq_left (by omega), part_eq, homogeneousComponent_eq_zero _ _ (by omega),
    map_zero]

private lemma pr_rescale (hf : f.IsHomogeneous d) (j : ℤ) (c : ℂ) (x : Cone f) :
    pr f j (c • x) = c • pr f j x := by
  have e (a : Cone f) : c • a = residual f (C c) * a := by
    obtain ⟨u, rfl⟩ := (Ideal.Quotient.mk_surjective a : ∃ p, residual f p = a)
    rw [← map_mul, ← smul_eq_C_mul]
    exact (map_smul (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) c u).symm
  rw [e, e, pr_mul hf j (isHomogeneous_C _ _), Nat.cast_zero, sub_zero]

end GradedProjection

section FiniteDefect

/-- The ideal generated by the `s i` and `L` contains all forms of large degree. -/
private lemma RegularPatches.large {s : Patch → Forms} {n : ℕ} {L : Forms}
    (h : RegularPatches s n L) : ∃ N : ℕ, ∀ k ≥ N, ∀ g : Forms, g.IsHomogeneous k →
      g ∈ Ideal.span (Set.range s) ⊔ Ideal.span {L} := by
  classical
  let B : Fin 5 → Forms := Fin.cons L s
  have hb : ∀ v : Vec5, (∀ i, eval v (B i) = 0) → v = 0 := by
    intro v hv
    exact h.zero v (hv 0) (fun i => hv i.succ)
  let I := Ideal.span (Set.range B)
  have he (i : Fin 5) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro v hv
    have hz (j) : eval v (B j) = 0 := by
      rw [← aeval_eq_eval]; exact (mem_zeroLocus_iff.mp hv) _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [aeval_eq_eval, eval_X, hb v hz]; rfl
  choose r hr using show ∀ i, ∃ a : ℕ, (X i : Forms) ^ a ∈ I from he
  refine ⟨(∑ i, r i) + 1, fun k hk g hg => ?_⟩
  rw [sup_comm, ← Ideal.span_insert, ← Fin.range_cons]
  change g ∈ I
  let u := fun i => Finsupp.single i (r i)
  have hl : Ideal.span ((fun t => monomial t (1 : ℂ)) '' Set.range u) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change monomial (Finsupp.single i (r i)) 1 ∈ I
    rw [← X_pow_eq_monomial]; exact hr i
  apply hl
  rw [mem_ideal_span_monomial_image]
  intro t ht
  have hd := hg.degree_eq_sum_deg_support ht
  by_contra! he
  have hm (i : Fin 5) : t i ≤ r i := le_of_not_ge (fun h =>
    he _ ⟨i, rfl⟩ (Finsupp.single_le_iff.mpr h))
  have hu := (Finset.sum_le_sum (s := t.support) (fun i _ => hm i)).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  omega

/-- Modulo the `s i`, the products of the powers of `L` with finitely many polynomials span the
polynomial ring. -/
private lemma RegularPatches.low_span {s : Patch → Forms} {n : ℕ} {L : Forms}
    (h : RegularPatches s n L) : ∃ A : Finset Forms, ∀ p : Forms,
      p ∈ (Ideal.span (Set.range s)).restrictScalars ℂ ⊔
        Submodule.span ℂ (Set.range (fun z : ℕ × ↥A => L ^ z.1 * z.2.val)) := by
  classical
  obtain ⟨N, hN⟩ := h.large
  have hg (k : ℕ) := homogeneousSubmodule_fg (Fin 5) ℂ k
  choose G hG using show ∀ k : ℕ, ∃ S : Finset Forms, Submodule.span ℂ (S : Set Forms) = H k from hg
  let A := (Finset.range (N + 1)).biUnion G
  let I := Ideal.span (Set.range s)
  have hi : I.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    apply Ideal.homogeneous_span; rintro _ ⟨i, rfl⟩; exact ⟨_, h.homogeneous i⟩
  let U := Submodule.span ℂ (Set.range (fun z : ℕ × ↥A => L ^ z.1 * z.2.val))
  let W := I.restrictScalars ℂ ⊔ U
  have hle : I.restrictScalars ℂ ≤ W := le_sup_left
  have hle' : U ≤ W := le_sup_right
  have hmul {p : Forms} (hp : p ∈ W) : L * p ∈ W := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
    rw [mul_add]
    refine W.add_mem (hle (I.mul_mem_left _ hx)) (hle' ?_)
    clear hp
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨k, u⟩, rfl⟩ := hy
      exact Submodule.subset_span ⟨(k + 1, u), by simp [pow_succ', mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact U.smul_mem c hx
  have hall (k : ℕ) (p : Forms) (hp : p.IsHomogeneous k) : p ∈ W := by
    induction k using Nat.strong_induction_on generalizing p with
    | ind k ih =>
      by_cases hk : k ≤ N
      · have he : H k ≤ U := by
          rw [← hG k]; apply Submodule.span_le.mpr
          intro x hx
          have hx' : x ∈ A := Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hx⟩
          exact Submodule.subset_span ⟨(0, ⟨x, hx'⟩), by simp⟩
        exact hle' (he hp)
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp (hN k (by omega) p hp)
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have he' := congrArg (part k) he
      have hadd : part k (a + L * y) = part k a + part k (L * y) := by simp [part]
      have hl : part k (L * y) = L * part (k - 1) y := by
        convert part_mul h.linear y (k - 1) using 2; omega
      rw [hadd, hl, part_self hp] at he'
      rw [← he']
      exact W.add_mem (hle (by rw [part_eq]; exact homogeneousComponent_mem_of_mem hi ha k))
        (hmul (ih (k - 1) (by omega) _ (pure_part ..)))
  refine ⟨A, fun p => ?_⟩
  rw [← sum_homogeneousComponent p]
  exact W.sum_mem fun i _ => hall i _ (homogeneousComponent_isHomogeneous i p)

/-- Elements of the coordinate ring indexed by pairs of patches. -/
private abbrev Err (f : Forms) := Patch × Patch → Cone f

/-- Elements of the coordinate ring indexed by patches. -/
private abbrev Col (f : Forms) := Patch → Cone f

/-- The coboundary `s i * x j - T i j * x i` of the family `x`. -/
private def delta (f : Forms) (s : Patch → Forms) (T : PairData) : Col f →ₗ[Cone f] Err f where
  toFun x := fun i => residual f (s i.1) * x i.2 - residual f (T i.1 i.2) * x i.1
  map_add' x y := by ext i; simp [mul_add]; ring
  map_smul' c x := by ext i; simp; ring

/-- The components of degree `j` of the entries. -/
private def projE {f : Forms} (j : ℤ) (x : Err f) : Err f := fun i => pr f j (x i)

/-- The saturation of `D`: the elements that some power of each `s i` multiplies into `D`. -/
private def sat {f : Forms} (s : Patch → Forms) (D : Submodule (Cone f) (Err f)) :
    Submodule (Cone f) (Err f) where
  carrier := {x | ∃ k : ℕ, ∀ i, residual f (s i) ^ k • x ∈ D}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun i => ?_⟩
    rw [smul_add, pow_add]
    apply D.add_mem
    · rw [mul_comm, mul_smul]; exact D.smul_mem _ (hk i)
    · rw [mul_smul]; exact D.smul_mem _ (hl i)
  smul_mem' := by
    rintro c x ⟨k, hk⟩
    refine ⟨k, fun i => ?_⟩
    rw [smul_comm]; exact D.smul_mem _ (hk i)

/-- The saturation of `D` is spanned modulo `D` by the products of the powers of `L` with finitely
many elements. -/
private lemma sat_finite {n : ℕ} {s : Patch → Forms} {L f : Forms} (h : RegularPatches s n L)
    (D : Submodule (Cone f) (Err f)) : ∃ A : Finset (Err f), (sat s D).restrictScalars ℂ ≤
      D.restrictScalars ℂ ⊔ Submodule.span ℂ
        (Set.range fun p : ℕ × ↥A => residual f L ^ p.1 • p.2.val) := by
  classical
  obtain ⟨U, hU⟩ := isNoetherian_def.mp (inferInstance : IsNoetherian (Cone f) (Err f)) (sat s D)
  have hu (v : U) : ∃ k : ℕ, ∀ i, residual f (s i) ^ k • v.val ∈ D := by
    have hm : v.val ∈ sat s D := hU ▸ (Submodule.subset_span v.property :
      v.val ∈ Submodule.span (Cone f) (U : Set (Err f)))
    exact hm
  choose k hk using hu
  let N := U.attach.sup k + 1
  have hn : 0 < N := Nat.succ_pos _
  obtain ⟨B, hB⟩ := (h.power hn).low_span
  let A := (U ×ˢ B).image (fun p => residual f p.2 • p.1)
  let W := D.restrictScalars ℂ ⊔ Submodule.span ℂ
    (Set.range fun p : ℕ × ↥A => residual f L ^ p.1 • p.2.val)
  have gen (v : U) (c : Cone f) : c • v.val ∈ W := by
    obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective c : ∃ p, residual f p = c)
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hB p)
    rw [map_add, add_smul]
    apply W.add_mem
    · apply Submodule.mem_sup_left
      change residual f x • v.val ∈ D
      change x ∈ Ideal.span (Set.range (fun i => s i ^ N)) at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        have he : k v ≤ N := (Finset.le_sup (s := U.attach) (f := k) (Finset.mem_attach U v)).trans
          (Nat.le_succ _)
        rw [map_pow]
        obtain ⟨b, hb⟩ := pow_dvd_pow (residual f (s i)) he
        rw [hb, mul_comm, mul_smul]; exact D.smul_mem _ (hk v i)
      | zero =>
        have hv0 : residual f 0 • v.val = 0 := by ext i; simp [Pi.smul_apply, smul_eq_mul]
        rw [hv0]; exact Submodule.zero_mem _
      | add x y _ _ h1 h2 => rw [map_add, add_smul]; exact D.add_mem h1 h2
      | smul a x _ h1 => rw [smul_eq_mul, map_mul, mul_smul]; exact D.smul_mem _ h1
    · apply Submodule.mem_sup_right
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨l, b⟩, rfl⟩ := hx
        have hb : residual f b.val • v.val ∈ A := Finset.mem_image.mpr
          ⟨(v.val, b.val), Finset.mem_product.mpr ⟨v.property, b.property⟩, rfl⟩
        rw [map_mul, map_pow, mul_smul]
        exact Submodule.subset_span ⟨(l, ⟨_, hb⟩), rfl⟩
      | zero =>
        have hv0 : residual f 0 • v.val = 0 := by ext i; simp [Pi.smul_apply, smul_eq_mul]
        rw [hv0]; exact Submodule.zero_mem _
      | add x y _ _ h1 h2 => rw [map_add, add_smul]; exact Submodule.add_mem _ h1 h2
      | smul a x _ h1 =>
        change (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) (a • x) • v.val ∈ _
        rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ _ h1
  refine ⟨A, ?_⟩
  intro x hx
  change x ∈ sat s D at hx
  rw [← hU] at hx
  suffices hh : ∀ c : Cone f, c • x ∈ W by simpa using hh 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact gen ⟨x, hx⟩
  | zero => simp
  | add x y _ _ h1 h2 => intro c; rw [smul_add]; exact W.add_mem (h1 _) (h2 _)
  | smul a x _ h1 => intro c; rw [← mul_smul]; exact h1 _

/-- The components of a fixed degree of the saturation of the coboundaries form, modulo the
coboundaries, a space whose dimension is bounded independently of the degree. -/
private lemma projected_span {d n : ℕ} {f L : Forms} {s : Patch → Forms} (hf : f.IsHomogeneous d)
    (h : RegularPatches s n L) {T : PairData} (ht : ∀ i j, (T i j).IsHomogeneous n) :
    ∃ B : ℕ, ∀ j : ℤ, ∃ U : Submodule ℂ (Err f), FiniteDimensional ℂ U ∧ finrank ℂ U ≤ B ∧
      ∀ x ∈ sat s (LinearMap.range (delta f s T)), projE j x ∈
        (LinearMap.range (delta f s T)).restrictScalars ℂ ⊔ U := by
  classical
  let D := LinearMap.range (delta f s T)
  obtain ⟨A, hA⟩ := sat_finite h D
  choose k hk using fun (a : A) (i : Patch × Patch) => pr_finite hf (a.val i)
  let m := Finset.univ.sup (fun a => Finset.univ.sup (k a))
  let J := ↥A × Fin (m + 1)
  refine ⟨Fintype.card J, fun j => ?_⟩
  let F (y : J) := residual f L ^ (j - y.2.val).toNat • projE (y.2.val : ℤ) y.1.val
  let U := Submodule.span ℂ (Set.range F)
  have hfd : FiniteDimensional ℂ U := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range F))
  refine ⟨U, hfd, finrank_range_le_card F, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hA hx)
  have hproj : projE j (a + b) = projE j a + projE j b := by ext; exact pr_add hf ..
  rw [hproj]
  apply Submodule.add_mem_sup
  · obtain ⟨u, rfl⟩ := (show a ∈ D from ha)
    exact ⟨fun i => pr f (j - n) (u i), by
      funext i
      dsimp [projE, delta]
      rw [pr_sub hf, pr_mul hf _ (h.homogeneous _), pr_mul hf _ (ht ..)]⟩
  · clear hx hproj
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨l, w⟩, rfl⟩ := hy
      have hpr : projE j (residual f L ^ l • w.val) =
          residual f L ^ l • projE (j - (l : ℤ)) w.val := by
        have hp : (L ^ l).IsHomogeneous l := by simpa using h.linear.pow l
        funext i
        simp only [projE, Pi.smul_apply, smul_eq_mul, ← map_pow, pr_mul hf j hp]
      dsimp only
      rw [hpr]
      by_cases h₁ : j < (l : ℤ)
      · have he : projE (j - (l : ℤ)) w.val = 0 := by
          funext i
          change pr f (j - (l : ℤ)) _ = 0
          exact ite_eq_right (show ¬0 ≤ j - (l : ℤ) by omega)
        rw [he, smul_zero]; exact U.zero_mem
      by_cases h₂ : (m : ℤ) < j - (l : ℤ)
      · have he : projE (j - (l : ℤ)) w.val = 0 := by
          funext i
          have le : k w i ≤ m := (Finset.le_sup (f := k w) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun a => Finset.univ.sup (k a)) (Finset.mem_univ w))
          exact hk w i _ (by omega)
        rw [he, smul_zero]; exact U.zero_mem
      refine Submodule.subset_span ⟨(w, ⟨(j - (l : ℤ)).toNat, by omega⟩), ?_⟩
      dsimp [F]
      rw [Int.toNat_of_nonneg (show 0 ≤ j - (l : ℤ) by omega),
        show (j - (j - (l : ℤ))).toNat = l by omega]
    | zero =>
      have hz : projE j (0 : Err f) = 0 := by funext i; exact pr_zero hf j
      rw [hz]; exact U.zero_mem
    | add x y _ _ hx hy =>
      rw [show projE j (x + y) = projE j x + projE j y by funext i; exact pr_add hf ..]
      exact U.add_mem hx hy
    | smul c x _ hx =>
      rw [show projE j (c • x) = c • projE j x by funext i; exact pr_rescale hf ..]
      exact U.smul_mem c hx

end FiniteDefect

section Obstructions

variable {s : Patch → Forms} {n d : ℕ} {L f : Forms}

/-- Exactness of the Koszul complex at the patches, modulo `f`. -/
private lemma patch_const (h : RegularPatches s n L) (hf : f ≠ 0)
    (x : Col f) (hc : ∀ i j, residual f (s i) * x j = residual f (s j) * x i) :
    ∃ b : Cone f, ∀ i, x i = residual f (s i) * b := by
  choose a ha using fun i => (Ideal.Quotient.mk_surjective (x i) : ∃ p, residual f p = x i)
  obtain ⟨y, hy⟩ := h.exact_mod_one hf a (fun i j => by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, d1, map_sub, map_mul, map_mul, ha, ha, hc, sub_self])
  exact ⟨residual f y, fun i => by
    simpa only [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_mul, ha, sub_eq_zero] using hy i⟩

/-- Exactness of the Koszul complex at the pairs, modulo `f`. -/
private lemma patch_differences (h : RegularPatches s n L) (hf : f ≠ 0)
    (b : Patch → Patch → Cone f) (hc : ∀ i j k, residual f (s i) * b j k -
      residual f (s j) * b i k + residual f (s k) * b i j = 0) :
    ∃ a : Col f, ∀ i j, b i j = residual f (s i) * a j - residual f (s j) * a i := by
  choose r hr using fun i j => (Ideal.Quotient.mk_surjective (b i j) : ∃ p, residual f p = b i j)
  obtain ⟨a, ha⟩ := h.exact_mod_two hf r (fun i j k => by
    simp only [← Ideal.Quotient.eq_zero_iff_dvd, del2, map_add, map_sub, map_mul, hr, hc])
  refine ⟨fun i => residual f (a i), fun i j => ?_⟩
  simpa only [← Ideal.Quotient.eq_zero_iff_dvd, d1, map_sub, map_mul, hr, sub_eq_zero] using ha i j

private lemma patch_cancel [IsDomain (Cone f)] (h : RegularPatches s n L) (hf : f ≠ 0)
    (hreg : ∀ i, residual f (s i) ≠ 0) {a b : Cone f} (ha : a ≠ 0)
    (hb : ∀ i, a ∣ residual f (s i) * b) : a ∣ b := by
  choose x hx using hb
  obtain ⟨c, hc⟩ := patch_const h hf x (by
    intro i j
    apply mul_left_cancel₀ ha
    rw [mul_left_comm a, ← hx, mul_left_comm a, ← hx, mul_left_comm])
  refine ⟨c, mul_left_cancel₀ (hreg 0) ?_⟩
  rw [hx, hc, mul_left_comm]

/-- The transition functions of level `m` in terms of those of level zero, modulo `f`. -/
private lemma tower_base (F : Tower f s n) (m : ℕ) (i j : Patch) :
    residual f ((F.obj m).T i j) = residual f (s i) ^ half m * residual f (s j) ^ half m *
      residual f ((F.obj 0).T i j) := by
  induction m with
  | zero => simp [half]
  | succ m ih =>
    have h := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self f (Nat.succ_ne_zero m)).trans (F.prev m i j))
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow, map_pow, ih] at h
    rw [h, half_succ, pow_add, pow_add]; ring

private lemma tower_mult (F : Tower f s n) (i j k : Patch) :
    residual f ((F.obj 0).T i j) * residual f ((F.obj 0).T j k) =
      residual f (s j) * residual f ((F.obj 0).T i k) := by
  have hh := congrArg (residual f) ((F.obj 0).eqn i j k)
  have hz : residual f f = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  simpa [hz, sub_eq_zero] using hh

/-- The classes of the powers `s i ^ 3 ^ m`. -/
private abbrev resS (f : Forms) (s : Patch → Forms) (m : ℕ) := fun i => residual f (s i) ^ (3 ^ m)

/-- The families `w i` relate `a`, a cocycle for the transition functions of level `m`, to `b`
modulo the coboundaries for those of level zero. -/
private def Related (F : Tower f s n) (m : ℕ) (a b : Err f) : Prop :=
  ∃ w : Patch → Col f,
    (∀ i j l, resS f s m i * w j l - resS f s m j * w i l =
      residual f (s j) ^ half m * residual f ((F.obj 0).T j l) * a (i, j)) ∧
    ∀ i, delta f s (F.obj 0).T (w i) = resS f s m i • b

private lemma delta_eq (T : PairData) (x : Col f) (i j : Patch) :
    delta f s T x (i, j) = residual f (s i) * x j - residual f (T i j) * x i := rfl

/-- Every cocycle of level `m` is related to an element of the saturation of the coboundaries of
level zero. -/
private lemma relate_cocycle (h : RegularPatches s n L) (hf : f ≠ 0) (F : Tower f s n)
    (m : ℕ) (a : Err f) (hc : ∀ i j k, resS f s m i * a (j, k) - resS f s m j * a (i, k) +
      residual f ((F.obj m).T j k) * a (i, j) = 0) :
    ∃ b ∈ sat s (delta f s (F.obj 0).T).range, Related F m a b := by
  let T := fun i j => residual f ((F.obj 0).T i j)
  let S := fun i => residual f (s i)
  let D := resS f s m
  let B := fun l i j => S j ^ half m * T j l * a (i, j)
  have hh := h.power (show 0 < 3 ^ m by positivity)
  have hpow (i) : residual f (s i ^ (3 ^ m)) = D i := map_pow _ _ _
  have hm (i j k) : T i j * T j k = S j * T i k := tower_mult F i j k
  have hclosed (l i j k) : residual f (s i ^ (3 ^ m)) * B l j k -
      residual f (s j ^ (3 ^ m)) * B l i k + residual f (s k ^ (3 ^ m)) * B l i j = 0 := by
    rw [hpow, hpow, hpow]
    have ht : residual f ((F.obj m).T j k) = S j ^ half m * S k ^ half m * T j k :=
      tower_base F m j k
    have e : D i * a (j, k) - D j * a (i, k) + _ = 0 := hc i j k
    rw [ht] at e
    have hdk : D k = S k ^ half m * S k ^ half m * S k := by
      change S k ^ (3 ^ m) = _
      rw [twice_half m, pow_succ, pow_add]
    dsimp only [B]
    rw [hdk]
    linear_combination S k ^ half m * T k l * e -
      S j ^ half m * (S k ^ half m) ^ 2 * a (i, j) * hm j k l
  choose W hW using fun l => patch_differences hh hf (B l) (hclosed l)
  let w : Patch → Col f := fun i l => W l i
  have ew (i j l) : D i * w j l - D j * w i l = B l i j := by
    simpa only [hpow] using (hW l i j).symm
  let Y := fun i => delta f s (F.obj 0).T (w i)
  have ey (k l i j) : residual f (s i ^ (3 ^ m)) * Y j (k, l) =
      residual f (s j ^ (3 ^ m)) * Y i (k, l) := by
    rw [hpow, hpow]
    change D i * (S k * w j l - T k l * w j k) = D j * (S k * w i l - T k l * w i k)
    have e₁ := ew i j l
    have e₂ := ew i j k
    dsimp [B] at e₁ e₂
    linear_combination S k * e₁ - T k l * e₂ - S j ^ half m * a (i, j) * hm j k l
  choose z hz using fun k l => patch_const hh hf (fun i => Y i (k, l)) (ey k l)
  let b : Err f := fun p => z p.1 p.2
  have hb (i) : Y i = D i • b := by
    funext p
    exact (hz p.1 p.2 i).trans (by rw [hpow]; rfl)
  exact ⟨b, ⟨3 ^ m, fun i => ⟨w i, hb i⟩⟩, w, ew, hb⟩

/-- If `a` is related to a coboundary, it is a coboundary. -/
private lemma Related.resolve [IsDomain (Cone f)] (hf : f ≠ 0) (h : RegularPatches s n L)
    (hreg : ∀ i, residual f (s i) ≠ 0) {F : Tower f s n} {m : ℕ} {a b : Err f}
    (hr : Related F m a b) (hb : b ∈ (delta f s (F.obj 0).T).range) :
    a ∈ (delta f (fun i => s i ^ (3 ^ m)) (F.obj m).T).range := by
  let Q := residual f
  let T := fun i j => Q ((F.obj 0).T i j)
  let S := fun i => Q (s i)
  let D := resS f s m
  let r := fun i => S i ^ half m
  obtain ⟨w, hw, he⟩ := hr
  obtain ⟨x, hx⟩ := hb
  let y := fun i => w i - D i • x
  have hy (i) : delta f s (F.obj 0).T (y i) = 0 := by
    dsimp only [y, D]; rw [map_sub, map_smul, he, hx, sub_self]
  have ey (i j l) : D i * y j l - D j * y i l = r j * T j l * a (i, j) := by
    dsimp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have he' : D i * w j l - D j * w i l = r j * T j l * a (i, j) := hw i j l
    linear_combination he'
  have hh := h.power (show 0 < 3 ^ m by positivity)
  have eq (i) : Q (s i ^ (3 ^ m)) = D i := map_pow _ _ _
  have hd (i) : D i = r i * (r i * S i) := by
    change S i ^ (3 ^ m) = S i ^ _ * (S i ^ _ * S i)
    rw [twice_half m, pow_succ, pow_add, mul_assoc]
  have dv (j) : r j * S j ∣ y j j := by
    refine patch_cancel hh hf (fun i => ?_) (mul_ne_zero (pow_ne_zero _ (hreg j)) (hreg j)) ?_
    · rw [map_pow]; exact pow_ne_zero _ (hreg i)
    intro i
    have hj : T j j = S j := by simp [T, S, (F.obj 0).diag]
    have e := ey i j j
    rw [hj, hd j] at e
    refine ⟨a (i, j) + r j * y i j, ?_⟩
    rw [show residual f (s i ^ (3 ^ m)) = D i from eq i]
    linear_combination e
  choose z hz using dv
  have ez (i l) : y i l = r i * T i l * z i := by
    have hm : S i * y i l - T i l * y i i = 0 := congrFun (hy i) (i, l)
    rw [hz] at hm
    apply mul_left_cancel₀ (show S i ≠ 0 from hreg i)
    linear_combination hm
  refine ⟨z, ?_⟩
  funext p
  obtain ⟨i, j⟩ := p
  rw [delta_eq, tower_base]
  change Q (s i ^ (3 ^ m)) * z j - r i * r j * T i j * z i = a (i, j)
  rw [eq]
  have e := ey i j j
  rw [hz, ez i j, hd j, show T j j = S j by simp [T, S, (F.obj 0).diag]] at e
  apply mul_left_cancel₀ (show r j * S j ≠ 0 from mul_ne_zero (pow_ne_zero _ (hreg j)) (hreg j))
  linear_combination e

/-- Components of related elements are related. -/
private lemma Related.project (hf : f.IsHomogeneous d) (h : RegularPatches s n L)
    {F : Tower f s n} {m : ℕ} {a b : Err f} (hr : Related F m a b) (j : ℤ) :
    Related F m (projE (j + (n : ℤ) * (3 * half m)) a) (projE j b) := by
  obtain ⟨w, h₁, h₂⟩ := hr
  let t : ℤ := j + n * ((↑(3 ^ m : ℕ) : ℤ) - 1)
  have hp (i) : (s i ^ (3 ^ m)).IsHomogeneous (n * 3 ^ m) := (h.homogeneous i).pow _
  have ht (i l) : ((F.obj 0).T i l).IsHomogeneous n := by simpa using (F.obj 0).pure i l
  refine ⟨fun i l => pr f t (w i l), ?_, ?_⟩
  · intro i k l
    let u := t + (↑(n * 3 ^ m : ℕ) : ℤ)
    have hh := congrArg (pr f u) (h₁ i k l)
    have hm := ((h.homogeneous k).pow (half m)).mul (ht k l)
    have ee : u - (↑(n * half m + n : ℕ) : ℤ) = j + n * (3 * (half m : ℤ)) := by
      have e₀ : (3 : ℤ) ^ m = (half m : ℤ) + half m + 1 := by exact_mod_cast twice_half m
      dsimp [u, t]
      rw [e₀]; ring
    simp only [resS, ← map_pow, ← map_mul (residual f) (s k ^ half m), pr_sub hf,
      pr_mul hf _ (hp _), pr_mul hf _ hm,
      show u - ↑(n * 3 ^ m : ℕ) = t from add_sub_cancel_right .., ee] at hh
    simpa only [resS, projE, map_mul, map_pow] using hh
  · intro i
    funext p
    obtain ⟨k, l⟩ := p
    have hh := congrArg (pr f (t + n)) (congrFun (h₂ i) (k, l))
    have eq : t + (n : ℤ) - ↑(n * 3 ^ m : ℕ) = j := by dsimp [t]; ring
    simp only [delta_eq, pr_sub hf, pr_mul hf _ (h.homogeneous _), pr_mul hf _ (ht _ _),
      Pi.smul_apply, smul_eq_mul, resS, ← map_pow, pr_mul hf _ (hp i), eq,
      add_sub_cancel_right] at hh
    simpa only [delta_eq, Pi.smul_apply, smul_eq_mul, projE, resS, map_pow] using hh

private lemma Related.reduce {F : Tower f s n} {m : ℕ} {a b : Err f}
    (hr : Related F m a b) {u : Err f} (hu : u ∈ (delta f s (F.obj 0).T).range) :
    Related F m a (b - u) := by
  obtain ⟨w, hw, he⟩ := hr
  obtain ⟨x, rfl⟩ := hu
  refine ⟨fun i => w i - resS f s m i • x, fun i j l => ?_, fun i => ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hw i j l
  · rw [map_sub, map_smul, he, smul_sub]

private lemma Related.add {F : Tower f s n} {m : ℕ} {a b a' b' : Err f}
    (hr : Related F m a b) (hr' : Related F m a' b') : Related F m (a + a') (b + b') := by
  obtain ⟨w, hw, he⟩ := hr
  obtain ⟨z, hz, hh⟩ := hr'
  refine ⟨fun i => w i + z i, fun i j l => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply]
    linear_combination hw i j l + hz i j l
  · rw [map_add, he, hh, smul_add]

private lemma Related.smul {F : Tower f s n} {m : ℕ} {a b : Err f}
    (hr : Related F m a b) (c : ℂ) : Related F m (c • a) (c • b) := by
  obtain ⟨w, hw, he⟩ := hr
  refine ⟨fun i => c • w i, fun i j l => ?_, fun i => ?_⟩
  · simp only [Pi.smul_apply, mul_smul_comm, ← smul_sub, hw]
  · have h : delta f s (F.obj 0).T (c • w i) = c • delta f s (F.obj 0).T (w i) :=
      map_smul ((delta f s (F.obj 0).T).restrictScalars ℂ) c (w i)
    dsimp only
    rw [h, he, smul_comm]

private lemma res_smul (c : ℂ) (x : Forms) : residual f (c • x) = c • residual f x :=
  map_smul (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) c x

/-- The section with components `Z i` lifts modulo `f ^ (m + 1)` after multiplication by `u`, to
forms `Y i` for the transition functions of level `m + 1`, and `b` is related to the obstruction to
a lift modulo `f ^ (m + 2)`. -/
private def Tagged (F : Tower f s n) (Z : Patch → Forms) (p k m : ℕ) (u : H k) (b : Err f) : Prop :=
  ∃ (Y : Patch → Forms) (e : PairData),
    (∀ i, (Y i).IsHomogeneous (n * half (m + 1) + (p + k))) ∧
    (∀ i, residual f (Y i) = residual f (s i) ^ half (m + 1) *
      (residual f u.val * residual f (Z i))) ∧
    (∀ i j, s i ^ (3 ^ (m + 1)) * Y j - (F.obj (m + 1)).T i j * Y i = f ^ (m + 1) * e i j) ∧
    Related F (m + 1) (fun i => residual f (e i.1 i.2)) b

private lemma Tagged.add {F : Tower f s n} {Z : Patch → Forms} {p k m : ℕ}
    {u v : H k} {a b : Err f} (hu : Tagged F Z p k m u a) (hv : Tagged F Z p k m v b) :
    Tagged F Z p k m (u + v) (a + b) := by
  obtain ⟨Y, e, hy, he, ht, hr⟩ := hu
  obtain ⟨W, g, hw, hg, hs, hq⟩ := hv
  refine ⟨fun i => Y i + W i, fun i j => e i j + g i j,
    fun i => (hy i).add (hw i), fun i => ?_, fun i j => ?_, ?_⟩
  · simp only [Submodule.coe_add, map_add, he, hg, add_mul, mul_add]
  · linear_combination ht i j + hs i j
  · simpa only [Pi.add_def, map_add] using hr.add hq

private lemma Tagged.smul {F : Tower f s n} {Z : Patch → Forms} {p k m : ℕ}
    {u : H k} {a : Err f} (hu : Tagged F Z p k m u a) (c : ℂ) :
    Tagged F Z p k m (c • u) (c • a) := by
  obtain ⟨Y, e, hy, he, ht, hr⟩ := hu
  refine ⟨fun i => c • Y i, fun i j => c • e i j, fun i => ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · dsimp only; rw [smul_eq_C_mul]; exact (hy i).C_mul _
  · simp only [Submodule.coe_smul_of_tower, res_smul, he, smul_mul_assoc, mul_smul_comm]
  · simp only [mul_smul_comm, ← smul_sub, ht]
  · simpa only [Pi.smul_def, res_smul] using hr.smul c

/-- If this obstruction is zero, the section lifts to level `m + 1`. -/
private lemma tagged_zero {F : Tower f s n} {Z : Patch → Forms} {p k m : ℕ}
    [IsDomain (Cone f)] (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (h : RegularPatches s n L)
    (hreg : ∀ i, residual f (s i) ≠ 0) {u : H k} (hu : Tagged F Z p k m u 0) :
    Supports f s n (m + 1) (F.obj (m + 1)).T p k Z (residual f u.val) := by
  obtain ⟨Y, e, hy, he, ht, hr⟩ := hu
  obtain ⟨w, hw⟩ := hr.resolve hf0 h hreg (Submodule.zero_mem _)
  choose x hx using fun i => (Ideal.Quotient.mk_surjective (w i) : ∃ z, residual f z = w i)
  let S := fun i => s i ^ (3 ^ (m + 1))
  let T := (F.obj (m + 1)).T
  let W := fun i => Y i - f ^ (m + 1) * x i
  have hq (i j) : f ^ (m + 1 + 1) ∣ S i * W j - T i j * W i := by
    have hh : f ∣ e i j - (S i * x j - T i j * x i) := by
      rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, map_sub, map_mul, map_mul, hx, hx,
        sub_eq_zero]
      exact (congrFun hw (i, j)).symm
    obtain ⟨a, ha⟩ := hh
    refine ⟨a, ?_⟩
    change S i * (Y j - f ^ (m + 1) * x j) - T i j * (Y i - f ^ (m + 1) * x i) = _
    rw [pow_succ f (m + 1)]
    have ht' : S i * Y j - T i j * Y i = f ^ (m + 1) * e i j := ht i j
    linear_combination ht' + f ^ (m + 1) * ha
  let r := n * half (m + 1) + (p + k)
  have hs (i) : (S i).IsHomogeneous (n * 3 ^ (m + 1)) := (h.homogeneous i).pow _
  refine ⟨fun i => part r (W i), fun i => pure_part .., fun i => ?_, fun i j => ?_⟩
  · have hd : f ∣ W i - Y i := by
      refine ⟨-(f ^ m * x i), ?_⟩
      dsimp [W]; ring
    have hp' := part_dvd hf hd r
    have hsub (p q : Forms) : part r (p - q) = part r p - part r q := by simp [part]
    rw [← Ideal.Quotient.eq_zero_iff_dvd, hsub,
      part_self (show (Y i).IsHomogeneous r from hy i), map_sub, sub_eq_zero, he] at hp'
    exact hp'
  · let t := n * 3 ^ (m + 1) + r
    have hp' := part_dvd (hf.pow _) (hq i j) t
    have hsub (p q : Forms) : part t (p - q) = part t p - part t q := by simp [part]
    rw [hsub] at hp'
    dsimp only [t, T] at hp'
    rw [part_mul (hs i), part_mul ((F.obj (m + 1)).pure i j)] at hp'
    exact hp'

private lemma tag_cocycle (F : Tower f s n) (m : ℕ) (hf0 : f ≠ 0) (Y : Patch → Forms) (e : PairData)
    (he : ∀ i j, s i ^ (3 ^ (m + 1)) * Y j - (F.obj (m + 1)).T i j * Y i = f ^ (m + 1) * e i j)
    (i j k : Patch) : resS f s (m + 1) i * residual f (e j k) -
      resS f s (m + 1) j * residual f (e i k) + residual f ((F.obj (m + 1)).T j k) *
      residual f (e i j) = 0 := by
  let S := fun i => s i ^ (3 ^ (m + 1))
  let T := (F.obj (m + 1)).T
  have hh : f ∣ S i * e j k - S j * e i k + T j k * e i j := by
    refine ⟨-((F.obj (m + 1)).E i j k * Y i), mul_left_cancel₀ (pow_ne_zero (m + 1) hf0) ?_⟩
    have ht := (F.obj (m + 1)).eqn i j k
    dsimp only [S, T]
    rw [pow_succ f (m + 1)] at ht
    linear_combination -s i ^ (3 ^ (m + 1)) * he j k + s j ^ (3 ^ (m + 1)) * he i k -
      (F.obj (m + 1)).T j k * he i j - Y i * ht
  simpa only [S, T, resS, map_add, map_sub, map_mul, map_pow] using
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hh

/-- If the section lifts to level `m`, some `b` in the space `U` is related to the obstruction to
the next lift. Here `U` spans the possible obstructions modulo the coboundaries. -/
private lemma tagged_exists (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (h : RegularPatches s n L)
    {F : Tower f s n} {Z : Patch → Forms} {p k m : ℕ} {u : H k}
    (hu : Supports f s n m (F.obj m).T p k Z (residual f u.val))
    (U : Submodule ℂ (Err f))
    (hU : ∀ x ∈ sat s (delta f s (F.obj 0).T).range,
      projE (↑(p + k + n : ℕ) - ↑(d * (m + 1) : ℕ)) x ∈
        (delta f s (F.obj 0).T).range.restrictScalars ℂ ⊔ U) :
    ∃ b ∈ U, Tagged F Z p k m u b := by
  obtain ⟨X, hX, ex, hx⟩ := hu
  let S := fun i => s i ^ (3 ^ m)
  let Y := fun i => S i * X i
  have hy (i) : (Y i).IsHomogeneous (n * half (m + 1) + (p + k)) := by
    rw [half_succ, mul_add, add_comm (n * half m), add_assoc]
    exact ((h.homogeneous i).pow _).mul (hX i)
  have ey (i) : residual f (Y i) = residual f (s i) ^ half (m + 1) *
      (residual f u.val * residual f (Z i)) := by
    dsimp [Y, S]
    rw [map_mul, ex, map_pow, half_succ, pow_add, mul_assoc, mul_left_comm]
  have hv (i j) : f ^ (m + 1) ∣ s i ^ (3 ^ (m + 1)) * Y j - (F.obj (m + 1)).T i j * Y i := by
    obtain ⟨a, ha⟩ := hx i j
    obtain ⟨b, hb⟩ := F.prev m i j
    refine ⟨S i ^ 2 * S j * a - b * S i * X i, ?_⟩
    dsimp [Y, S]
    rw [pow_succ 3 m, pow_mul]
    linear_combination (s i ^ (3 ^ m)) ^ 2 * s j ^ (3 ^ m) * ha - s i ^ (3 ^ m) * X i * hb
  choose e he using hv
  let a : Err f := fun i => residual f (e i.1 i.2)
  obtain ⟨b, hb, hr⟩ := relate_cocycle h hf0 F (m + 1) a (tag_cocycle F m hf0 Y e he)
  let t : ℤ := ↑(p + k + n : ℕ) - ↑(d * (m + 1) : ℕ)
  have hp : projE (t + (n : ℤ) * (3 * half (m + 1))) a = a := by
    funext i
    obtain ⟨i, j⟩ := i
    change pr f _ (residual f (e i j)) = _
    by_cases h0 : e i j = 0
    · change pr f _ (residual f (e i j)) = residual f (e i j)
      rw [h0, map_zero, pr_zero hf]
    have hmul := (((h.homogeneous i).pow (3 ^ (m + 1))).mul (hy j)).sub
      (((F.obj (m + 1)).pure i j).mul (hy i))
    rw [he i j, mul_comm] at hmul
    have hne := mul_ne_zero h0 (pow_ne_zero (m + 1) hf0)
    obtain ⟨l, hl⟩ := pure_factor hmul hne
    have hdeg := (hl.mul (hf.pow (m + 1))).inj_right hmul hne
    have hEq : t + (n : ℤ) * (3 * half (m + 1)) = (l : ℤ) := by
      rw [twice_half (m + 1), Nat.mul_add n, Nat.mul_add n, Nat.mul_one] at hdeg
      have hcast := congrArg (fun i : ℕ => (i : ℤ)) hdeg
      dsimp only [t]
      push_cast at hcast ⊢
      linear_combination -hcast
    rw [hEq, pr_pure hf hl]
  have hrel := hr.project hf h t
  rw [hp] at hrel
  obtain ⟨z, hz, w, hw, eq⟩ := Submodule.mem_sup.mp (hU b hb)
  have hh := hrel.reduce (u := z) hz
  rw [show projE t b - z = w by rw [← show z + w = projE t b from eq]; abel] at hh
  exact ⟨w, hw, Y, e, hy, ey, he, hh⟩

end Obstructions

/-- A total relation between vector spaces that is compatible with sums and multiples contains the
graph of a linear map. -/
private lemma choose_graph {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] (P : A → B → Prop)
    (ex : ∀ x, ∃ y, P x y) (hadd : ∀ {x y a b}, P x a → P y b → P (x + y) (a + b))
    (hsmul : ∀ {x y}, P x y → ∀ c : ℂ, P (c • x) (c • y)) :
    ∃ l : A →ₗ[ℂ] B, ∀ x, P x (l x) := by
  classical
  let b := Module.finBasis ℂ A
  choose y hy using fun i => ex (b i)
  let g := b.constr ℂ y
  refine ⟨g, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℂ (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa [g] using hy i
  | zero =>
    obtain ⟨y, hy⟩ := ex 0
    simpa using hsmul hy 0
  | add x y _ _ hx hy => rw [map_add]; exact hadd hx hy
  | smul c x _ hx => rw [map_smul]; exact hsmul hx c

/-- The kernel of a linear map from a subspace `V` to `B` has codimension at most the sum of the
codimension of `V` and the dimension of `B`. -/
private lemma small_codim {E B : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (V : Submodule ℂ E) (t : V →ₗ[ℂ] B) :
    ∃ W : Submodule ℂ E, finrank ℂ (E ⧸ W) ≤ finrank ℂ (E ⧸ V) + finrank ℂ B ∧
      ∀ w ∈ W, ∃ v : V, v.val = w ∧ t v = 0 := by
  let z := V.subtype.domRestrict t.ker
  have hinj : Function.Injective z := fun a b he => Subtype.ext (Subtype.ext he)
  refine ⟨z.range, ?_, ?_⟩
  · have eq := t.finrank_range_add_finrank_ker
    have le := t.range.finrank_le
    have hv₀ := V.finrank_quotient_add_finrank
    have he := z.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hinj] at he
    omega
  · rintro _ ⟨a, rfl⟩
    exact ⟨a.val, rfl, a.property⟩

/-- The forms `u` of degree `k` after multiplication by which the section lifts to level `m` contain
a space of codimension at most `C * m`, where `C` depends neither on `k` nor on `m`. -/
private theorem support_bound {d n : ℕ} {f L : Forms} (hf : f.IsHomogeneous d)
    [IsDomain (Cone f)] (hf0 : f ≠ 0) (hL : L.IsHomogeneous 1) (hn : 0 < n)
    {s : Patch → Forms} (hreg : ∀ i, residual f (s i) ≠ 0)
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (F : Tower f s n) (Z : Patch → Forms) (p : ℕ)
    (hZ : ∀ i, (Z i).IsHomogeneous p)
    (ez : ∀ i j, residual f ((F.obj 0).T i j * Z i) = residual f (s i * Z j)) :
    ∃ C : ℕ, ∀ k m : ℕ, ∃ V : Submodule ℂ (H k), finrank ℂ (↥(H k) ⧸ V) ≤ C * m ∧
      ∀ u ∈ V, Supports f s n m (F.obj m).T p k Z (residual f u.val) := by
  have h := F.reg hn hL hreg hz
  have ht (i j) : ((F.obj 0).T i j).IsHomogeneous n := by simpa using (F.obj 0).pure i j
  obtain ⟨B, hB⟩ := projected_span hf h ht
  refine ⟨B, fun k m => ?_⟩
  have := finiteDimensional_H k
  induction m with
  | zero =>
    refine ⟨⊤, ?_, fun u _ => ?_⟩
    · have hq := (⊤ : Submodule ℂ (H k)).finrank_quotient_add_finrank
      rw [finrank_top] at hq
      omega
    refine ⟨fun i => Z i * u.val, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · simpa [half] using (hZ i).mul (show u.val.IsHomogeneous k from u.property)
    · simp [half, mul_comm]
    · have he := ez i j
      rw [map_mul, map_mul] at he
      rw [pow_one f, ← Ideal.Quotient.eq_zero_iff_dvd]
      simp only [pow_zero, pow_one, map_sub, map_mul, sub_eq_zero]
      linear_combination -residual f u.val * he
  | succ m ih =>
    obtain ⟨V, hv, hsup⟩ := ih
    obtain ⟨U, hfd, hb, hu⟩ := hB (↑(p + k + n : ℕ) - ↑(d * (m + 1) : ℕ))
    have ex (x : V) : ∃ b : U, Tagged F Z p k m x.val b.val := by
      obtain ⟨b, hb, he⟩ := tagged_exists hf hf0 h (hsup _ x.property) U hu
      exact ⟨⟨b, hb⟩, he⟩
    have hVfd : FiniteDimensional ℂ V := inferInstance
    obtain ⟨t, ht⟩ := choose_graph (fun (x : V) (y : U) => Tagged F Z p k m x.val y.val) ex
      (fun ha hb => by rw [Submodule.coe_add, Submodule.coe_add]; exact ha.add hb)
      (fun ha c => by rw [Submodule.coe_smul, Submodule.coe_smul]; exact ha.smul c)
    obtain ⟨W, hw, hmem⟩ := small_codim (E := ↥(H k)) (B := ↥U) V t
    refine ⟨W, ?_, ?_⟩
    · rw [Nat.mul_succ]; exact hw.trans (Nat.add_le_add hv hb)
    · intro x hx
      obtain ⟨v, rfl, heq⟩ := hmem x hx
      have hh := ht v
      rw [heq] at hh
      exact tagged_zero hf hf0 h hreg hh

private lemma codim_inf {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (U V : Submodule ℂ M) :
    finrank ℂ (M ⧸ (U ⊓ V : Submodule ℂ M)) ≤ finrank ℂ (M ⧸ U) + finrank ℂ (M ⧸ V) := by
  have := Submodule.finrank_quotient_add_finrank U
  have := Submodule.finrank_quotient_add_finrank V
  have := Submodule.finrank_quotient_add_finrank (U ⊓ V)
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  have := Submodule.finrank_le (U ⊔ V)
  omega

/-- The table of the products of two sections of a tower and two sections of its dual is paired. -/
private theorem formal_pairing {d n : ℕ} {f L : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    [IsDomain (Cone f)] (hf0 : f ≠ 0) (hL : L.IsHomogeneous 1) (hn : 0 < n)
    {s : Patch → Forms} (hreg : ∀ i, residual f (s i) ≠ 0)
    (hz : ∀ v : Vec5, eval v L = 0 → (∀ i, eval v (s i) = 0) → v = 0)
    (F : Tower f s n) (Z W : Two → Patch → Forms) (p q : Two → ℕ)
    (hZ : ∀ k i, (Z k i).IsHomogeneous (p k)) (hW : ∀ k i, (W k i).IsHomogeneous (q k))
    (ez : ∀ k i j, residual f ((F.obj 0).T i j * Z k i) = residual f (s i * Z k j))
    (ew : ∀ k i j, residual f ((F.obj 0).T j i * W k i) = residual f (s i * W k j))
    (M : Table (Cone f)) (hm : ∀ i k l, residual f (Z k i * W l i) = residual f (s i) * M k l) :
    Paired f M := by
  choose C₁ h₁ using fun i => support_bound hf hf0 hL hn hreg hz F (Z i) (p i) (hZ i) (ez i)
  choose C₂ h₂ using fun i => support_bound hf hf0 hL hn hreg hz F.dual (W i) (q i) (hW i) (ew i)
  let c := C₁ 0 + C₁ 1 + C₂ 0 + C₂ 1
  let k := 12 * c + n + 2 * (p 0 + p 1 + q 0 + q 1) + 1
  let m := 12 * k
  have hp : Prime f := (Ideal.span_singleton_prime hf0).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (inferInstance : IsDomain (Cone f)))
  have hkp : 0 < k := by dsimp [k]; omega
  have hnk : n ≤ 2 * k := by dsimp [k]; omega
  have hbound : ∀ i j, p i + q j + p 0 + q 0 + 4 * (2 * k) < d * (m + 1) := by
    have hl : m + 1 ≤ d * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
    intro i j
    dsimp [m, k] at hl ⊢
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;> omega
  choose U hu hu' using fun i => h₁ i (2 * k) m
  choose V hv hv' using fun i => h₂ i (2 * k) m
  let E := U 0 ⊓ U 1 ⊓ V 0 ⊓ V 1
  have := finiteDimensional_H (2 * k)
  have he : finrank ℂ (↥(H (2 * k)) ⧸ E) < (k + 1) ^ 2 := by
    have h₁ := codim_inf (U 0) (U 1)
    have h₂ := codim_inf (U 0 ⊓ U 1) (V 0)
    have h₃ := codim_inf (U 0 ⊓ U 1 ⊓ V 0) (V 1)
    have hu₀ := hu 0
    have hu₁ := hu 1
    have hv₀ := hv 0
    have hv₁ := hv 1
    apply lt_of_le_of_lt (b := c * m)
    · dsimp [E, c]; simp only [add_mul]; omega
    · have hkc : 12 * c ≤ k := by dsimp [k]; omega
      dsimp [m]; nlinarith [Nat.mul_le_mul_right k hkc]
  obtain ⟨t, ht, hden⟩ := two_mult hf hp hd hkp E he
  apply paired_of_supports hf hf0 hL hn hreg hz F Z W p q M hm (2 * k) m hnk hbound _ hden
  · intro i j
    apply hu' j
    fin_cases j
    · exact (ht i).1.1.1
    · exact (ht i).1.1.2
  · intro i j
    apply hv' j
    fin_cases j
    · exact (ht i).1.2
    · exact (ht i).2

/-- If the product of two forms `a` and `b` lies in `(f, y)`, its class is a multiple of the class
of `y` by the class of a form. -/
private lemma component_quotient {d r l m : ℕ} {f y a b : Forms} (hf : f.IsHomogeneous d)
    (hy : y.IsHomogeneous r) (ha : a.IsHomogeneous l) (hb : b.IsHomogeneous m)
    (hm : a * b ∈ Ideal.span {f, y}) :
    ∃ t : Forms, t.IsHomogeneous (l + m - r) ∧
      residual f y * residual f t = residual f a * residual f b := by
  obtain ⟨x, z, hz⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨u, _, hu⟩ := degree_piece hf x (l + m)
  obtain ⟨t, ht, he⟩ := degree_piece hy z (l + m)
  have eq : u * f + t * y = a * b := by
    rw [← hu, ← he, ← Polynomial.coeff_add, ← map_add, hz]
    exact part_self (ha.mul hb)
  have hz' : residual f f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h := congrArg (residual f) eq
  rw [map_add, map_mul, hz', mul_zero, zero_add, mul_comm t, map_mul, map_mul] at h
  exact ⟨t, ht, h⟩

/-- If the transition functions of the atlas lift to all powers of `f`, then for each form `z ∈ J`
the table with first row `y, b j`, first column `y, z` and some fourth entry is paired. -/
private lemma tower_pairing {d r N : ℕ} {f y : Forms} {J : Id5} (hd : 3 ≤ d)
    (hf : f.IsHomogeneous d)
    [IsDomain (Cone f)] (hf0 : f ≠ 0) (hy : y.IsHomogeneous r) (hy0 : residual f y ≠ 0)
    (A : Atlas f y J N r) (F : Tower f A.s (N + N - r)) (hF : (F.obj 0).T = A.T)
    (z : Forms) (hz : z ∈ J) (m : ℕ) (hm : z.IsHomogeneous m) (j : Patch) :
    ∃ e : Cone f, Paired f (![![residual f y, residual f (A.b j)], ![residual f z, e]]) := by
  let Q := residual f
  have hmul (i j) : Q y * Q (A.T i j) = Q (A.a i) * Q (A.b j) := by
    have h : Q (A.a i * A.b j - y * A.T i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (A.repr i j))
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
    exact h.symm
  have hs (i) : Q y * Q (A.s i) = Q (A.a i) * Q (A.b i) := by rw [← A.diag i, hmul]
  have hmem (i) : z * A.b i ∈ Ideal.span {f, y} := by
    rw [mul_comm]; exact Submodule.mem_colon.mp (A.hb i).1 _ hz
  choose c hc hc' using fun i => component_quotient hf hy hm (A.hb i).2 (hmem i)
  let Z : Two → Patch → Forms := ![A.b, c]
  let W : Two → Patch → Forms := ![A.a, fun i => A.T i j]
  let p : Two → ℕ := ![N, m + N - r]
  let q : Two → ℕ := ![N, N + N - r]
  let U : Two → Forms := ![y, z]
  let V : Two → Forms := ![y, A.b j]
  let M : Table (Cone f) := ![![Q y, Q (A.b j)], ![Q z, Q (c j)]]
  have eZ (k i) : Q y * Q (Z k i) = Q (U k) * Q (A.b i) := by
    fin_cases k
    · rfl
    · exact hc' i
  have eW (k i) : Q y * Q (W k i) = Q (A.a i) * Q (V k) := by
    fin_cases k
    · exact mul_comm _ _
    · exact hmul i j
  have em (k l) : Q y * M k l = Q (U k) * Q (V l) := by
    fin_cases k <;> fin_cases l
    · rfl
    · rfl
    · exact mul_comm _ _
    · exact hc' j
  refine ⟨Q (c j), formal_pairing hd hf hf0 A.linear A.degree A.regular A.base F Z W p q
    ?_ ?_ ?_ ?_ M ?_⟩
  · intro k i; fin_cases k
    · exact (A.hb i).2
    · exact hc i
  · intro k i; fin_cases k
    · exact (A.ha i).2
    · exact A.pure i j
  · intro k i l
    rw [hF, map_mul, map_mul]
    apply mul_left_cancel₀ (mul_ne_zero hy0 hy0)
    change Q y * Q y * (Q (A.T i l) * Q (Z k i)) = Q y * Q y * (Q (A.s i) * Q (Z k l))
    rw [mul_mul_mul_comm (Q y) (Q y), mul_mul_mul_comm (Q y) (Q y), hmul, eZ, hs, eZ]
    ring
  · intro k i l
    rw [hF, map_mul, map_mul]
    apply mul_left_cancel₀ (mul_ne_zero hy0 hy0)
    change Q y * Q y * (Q (A.T l i) * Q (W k i)) = Q y * Q y * (Q (A.s i) * Q (W k l))
    rw [mul_mul_mul_comm (Q y) (Q y), mul_mul_mul_comm (Q y) (Q y), hmul, eW, hs, eW]
    ring
  · intro i k l
    rw [map_mul]
    apply mul_left_cancel₀ (mul_ne_zero hy0 hy0)
    change Q y * Q y * (Q (Z k i) * Q (W l i)) = Q y * Q y * (Q (A.s i) * M k l)
    rw [mul_mul_mul_comm (Q y) (Q y), mul_mul_mul_comm (Q y) (Q y), eZ, eW, hs, em]
    ring

/-- If the transition functions of an atlas of `J` lift to all powers of `f`, then `J` is generated
by `f` and `y`. -/
private lemma tower_cut {d r N : ℕ} {f y : Forms} {J : Id5} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    [IsDomain (Cone f)] (hf0 : f ≠ 0) (hy : y.IsHomogeneous r) (hi : Irreducible (residual f y))
    (hht : J.height = 2) (hfj : f ∈ J) (hyj : y ∈ J)
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ))
    (A : Atlas f y J N r) (F : Tower f A.s (N + N - r)) (hF : (F.obj 0).T = A.T) :
    J = Ideal.span {f, y} := by
  let Q := residual f
  have hex : ∃ j, A.s j ∉ J := by
    by_contra! h
    have le : Ideal.span (Set.range A.s) ≤ J := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    have he := A.height.trans (Ideal.height_mono le)
    rw [hht] at he; norm_num at he
  obtain ⟨j, hj'⟩ := hex
  have hnot : ¬ Q y ∣ Q (A.b j) := by
    rintro ⟨b, hb⟩
    have h : Q (A.a j * A.b j - y * A.T j j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (A.repr j j))
    rw [A.diag, map_sub, map_mul, map_mul, hb, mul_left_comm, sub_eq_zero] at h
    have he := mul_left_cancel₀ hi.ne_zero h
    obtain ⟨u, rfl⟩ := (Ideal.Quotient.mk_surjective b : ∃ u, Q u = b)
    have hm : A.a j * u - A.s j ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp
      (show Q _ = 0 by rw [map_sub, map_mul, he, sub_self])
    have hmem := J.span_singleton_le_iff_mem.mpr hfj hm
    exact hj' (by simpa using J.sub_mem (J.mul_mem_right u (A.ha j).1) hmem)
  refine le_antisymm (homog_le hhom ?_) ?_
  · intro m z hz hmem
    obtain ⟨e, s, B, hs, hb, he⟩ := tower_pairing hd hf hf0 hy hi.ne_zero A F hF z hmem m hz j
    let M : Table (Cone f) := ![![Q y, Q (A.b j)], ![Q z, e]]
    have hh := pairing_descends Q hs M 0 hi.ne_zero B hb he
    obtain ⟨u, hu⟩ := (irreducible_pairing (a := Q y) (b := Q (A.b j)) (c := Q z)
      (e := e) hi hh).resolve_left hnot
    obtain ⟨v, rfl⟩ := (Ideal.Quotient.mk_surjective u : ∃ v, Q v = u)
    have ht : z - y * v ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp
      (show Q _ = 0 by rw [map_sub, map_mul, hu, sub_self])
    rw [Ideal.span_insert]
    exact Submodule.mem_sup.mpr ⟨_, ht, _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      sub_add_cancel _ _⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hfj, hyj⟩

end Algebraization

/-- If the nodes impose independent conditions on the forms of degree `2 * d - 5`, every irreducible
class of a form is prime. -/
private theorem prime_of_irreducible {d : ℕ} {f : Forms} (hd : 3 ≤ d) (hf : f.IsHomogeneous d)
    (hn : HasOnlyFinitelyManyNodes f) (hind : IndependentConditions f (2 * d - 5))
    [IsDomain (Cone f)] (n : ℕ) (g : Forms) (hg : g.IsHomogeneous n)
    (hi : Irreducible (Ideal.Quotient.mk (Ideal.span {f}) g)) :
    Prime (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  obtain ⟨J, hj, hhom, hht, hfj, hgj⟩ := surface_component hf (form_ne_zero hn) hg hi
  have hdiv : ¬ f ∣ g := fun h =>
    hi.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
  obtain ⟨N, _, ⟨A⟩⟩ := exists_atlas hd hf hn hdiv hg hj hht hfj hgj hhom
  obtain ⟨F, hF⟩ := atlas_tower hd hf hn hind A
  exact prime_of_surface hi J hj hgj
    (tower_cut hd hf (form_ne_zero hn) hg hi hht hfj hgj hhom A F hF)

end

/--
Resolved true: Cheltsov proved that a hypersurface in `ℙ⁴` of degree `d ≥ 3` with at most isolated
ordinary double points, fewer than `(d - 1)²` of them, is factorial, which by his Remark 1.2 means
that `ℂ[x₀, …, x₄] / (f)` is a unique factorization domain; his Example 1.3 shows the bound is
sharp. Source: AIM workshop Numerical invariants of singularities and higher-dimensional algebraic
varieties, problem list, Problem 18 (Cheltsov); resolution: I. Cheltsov, Factorial
threefold hypersurfaces, J. Algebraic Geom. 19 (2010), 781-791, arXiv:0803.3301, Theorem 1.4: for X
⊂ ℙ⁴ of degree d ≥ 3 with at most isolated ordinary double points, |Sing(X)| < (d - 1)² implies X
factorial; Remark 1.2: X factorial ⟺ every Weil divisor is Cartier ⟺ ℂ[x, y, z, t, u]/⟨f⟩ is a
unique factorization domain ⟺ Sing(X) imposes independent linear conditions on forms of degree 2d -
5; Example 1.3: xg + yh = 0 with general g, h has (d - 1)² nodes and is not factorial,
https://arxiv.org/abs/0803.3301.
-/
public theorem factorialBelowBound_holds : factorialBelowBound := by
  intro d f hd hf hn hb
  have := isDomain_cone hd hf hn
  have hind := independent_conditions hd hf hn hb
  have := cone_ufd hf (prime_of_irreducible hd hf hn hind)
  exact ⟨inferInstance, fun a ha => UniqueFactorizationMonoid.exists_prime_factors a ha⟩

end MathlibExt.AlgebraicGeometry.FactorialHypersurfacesAIMAlgebraicGeometryProblem318Wanted
