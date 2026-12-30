/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Smooth.Flat
public import MathlibExt.AlgebraicGeometry.HuberPairProjectiveTrace
public import MathlibExt.AlgebraicGeometry.PerfectoidTiltedTrace
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingSites
public import MathlibExt.RingTheory.Perfectoid.AlmostIdentity

/-!
# The tilt of a finite étale map of affine untilts is finite étale

Let `P ⟶ Q` be a map of affine untilts whose map of rings is finite étale and whose plus subring
upstairs is the integral closure of the one downstairs. Then the tilted map has the same
properties.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidFiniteEtaleTilting

open CategoryTheory TensorProduct
open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.RingTheory.Perfectoid
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal
open PerfectoidSeparabilityIdempotent.Internal PerfectoidTiltedTrace.Internal
open HuberPairProjectiveTrace.Internal

/-- An algebra which is finite and projective as a module has a finite dual basis. -/
private theorem exists_dualBasis (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Projective R S] : ∃ n : ℕ, Nonempty (DualBasis R S (Fin n)) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R S
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, ⟨{
    vec := fun i ↦ f (Pi.single i 1)
    coord := fun i ↦ (LinearMap.proj i).comp g
    sum_coord_smul := fun s ↦ ?_ }⟩⟩
  have h1 : f (g s) = s := LinearMap.congr_fun hg s
  conv_rhs => rw [← h1, ← (Pi.basisFun R (Fin n)).sum_repr (g s), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Pi.basisFun_apply]
  rfl

section Contraction

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
  (B : DualBasis R S ι)

/-- Contraction of the first factor of the tensor square with the trace. -/
private def contraction : S ⊗[R] S →ₗ[R] S :=
  TensorProduct.lift ((LinearMap.lsmul R S).comp B.trace)

private theorem contraction_tmul (a b : S) : contraction B (a ⊗ₜ b) = B.trace a • b := rfl

private theorem contraction_one_tmul_mul (s : S) (x : S ⊗[R] S) :
    contraction B ((1 : S) ⊗ₜ[R] s * x) = s * contraction B x := by
  induction x with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contraction_tmul, contraction_tmul,
      mul_smul_comm]

/-- The contraction of a separability idempotent is `1`. -/
private theorem contraction_idempotent {e : S ⊗[R] S}
    (h1 : ∀ s : S, ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) * e = 0)
    (h2 : Algebra.TensorProduct.lmul' R e = 1) : contraction B e = 1 := by
  -- the contraction as a sum over the dual basis
  have key : ∀ x : S ⊗[R] S, contraction B x =
      ∑ i, TensorProduct.lift ((LinearMap.lsmul R S).comp (B.coord i))
        ((B.vec i) ⊗ₜ[R] (1 : S) * x) := by
    intro x
    induction x with
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, map_add]
    | tmul a b =>
      rw [contraction_tmul, B.trace_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm a]
      rfl
  have key' : ∀ x : S ⊗[R] S, Algebra.TensorProduct.lmul' R x =
      ∑ i, TensorProduct.lift ((LinearMap.lsmul R S).comp (B.coord i))
        ((1 : S) ⊗ₜ[R] (B.vec i) * x) := by
    intro x
    induction x with
    | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, map_add]
    | tmul a b =>
      rw [Algebra.TensorProduct.lmul'_apply_tmul]
      conv_lhs => rw [← B.sum_coord_smul a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc]
      rfl
  refine (key e).trans (Eq.trans ?_ ((key' e).symm.trans h2))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h3 := h1 (B.vec i)
  rw [sub_mul, sub_eq_zero] at h3
  rw [h3]

/-- The contraction of the product of `s ⊗ 1` with a separability idempotent is `s`. -/
private theorem contraction_tmul_one_mul {e : S ⊗[R] S}
    (h1 : ∀ s : S, ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) * e = 0)
    (h2 : Algebra.TensorProduct.lmul' R e = 1) (s : S) :
    contraction B (s ⊗ₜ[R] (1 : S) * e) = s := by
  have h3 := h1 s
  rw [sub_mul, sub_eq_zero] at h3
  rw [← h3, contraction_one_tmul_mul, contraction_idempotent B h1 h2, mul_one]

end Contraction

variable {p : ℕ} [hp : Fact p.Prime] {P Q : AffineUntilting p} (f : P ⟶ Q)

/-- If every element of the plus subring upstairs is integral over the plus subring of the base,
then the products of a power-bounded element with topologically nilpotent elements of the base are
integral over the plus subring of the base. -/
private theorem isIntegral_of_mem_powerbounded [Algebra Q.pair.ring P.pair.ring]
    (hf : algebraMap Q.pair.ring P.pair.ring = f.original.hom)
    (hplus : ∀ s : P.pair.ring, s ∈ P.pair.plus →
      (f.original.hom.comp Q.pair.plus.subtype).IsIntegralElem s)
    {t : Q.pair.ring} (ht : IsTopologicallyNilpotent t) {y : P.pair.ring}
    (hy : y ∈ P.pair.powerbounded) :
    IsIntegral Q.pair.plus (t • y) := by
  change ((algebraMap Q.pair.ring P.pair.ring).comp Q.pair.plus.subtype).IsIntegralElem (t • y)
  rw [hf, Algebra.smul_def, hf]
  exact hplus _ (HuberPair.mem_plus_of_isTopologicallyNilpotent
    (HuberPair.isTopologicallyNilpotent_mul (ht.map f.original.continuous) hy))

/-- For a finite étale map of affine untilts, there are finitely many elements `a i` and `b i` of
the integral tilt upstairs and an additive map `τ` to the integral tilt downstairs, linear over the
latter, such that `y ↦ ∑ i, τ (y * a i) * b i` is multiplication by the uniformizer modulo its
square. -/
private theorem exists_approximate_dualBasis (F : Frame Q)
    (hfin : PerfectoidUntiltingSites.IsFiniteEtale p f) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → IntegralRing p P.pair)
      (τ : IntegralRing p P.pair →+ IntegralRing p Q.pair),
      (∀ r y, τ (f.integral r * y) = r * τ y) ∧
        ∀ y, (F.map f).ϖ ^ 2 ∣ ∑ i, f.integral (τ (y * a i)) * b i - (F.map f).ϖ * y := by
  let := f.original.hom.toAlgebra
  obtain ⟨hf1, hf2, hf3⟩ := hfin
  have hf : algebraMap Q.pair.ring P.pair.ring = f.original.hom := rfl
  have : Module.FinitePresentation Q.pair.ring P.pair.ring :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective Q.pair.ring P.pair.ring := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, ⟨B⟩⟩ := exists_dualBasis Q.pair.ring P.pair.ring
  -- the separability idempotent
  obtain ⟨e, he1, he2⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified Q.pair.ring P.pair.ring)
  have hmul : ∀ x : P.pair.ring ⊗[Q.pair.ring] P.pair.ring, x * e =
      ((1 : P.pair.ring) ⊗ₜ[Q.pair.ring] Algebra.TensorProduct.lmul' Q.pair.ring x) * e := by
    intro x
    induction x with
    | add x y hx hy => rw [add_mul, hx, hy, map_add, tmul_add, add_mul]
    | tmul a b =>
      have h1 := he1 a
      rw [sub_mul, sub_eq_zero] at h1
      have h2 : a ⊗ₜ[Q.pair.ring] b = ((1 : P.pair.ring) ⊗ₜ[Q.pair.ring] b) * (a ⊗ₜ 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [Algebra.TensorProduct.lmul'_apply_tmul, h2, mul_assoc, ← h1, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm b a]
  have hee : e * e = e := by
    rw [hmul e, he2]
    exact one_mul e
  obtain ⟨s, hs⟩ := exists_integral_multiple f F hf e hee
  set G := F.map f with hG
  -- the trace on power-bounded elements
  let t : ℕ → Q.pair.ring := fun n ↦ sharp p Q.pair (rt p F.ϖ n)
  have hu : IsUnit (sharp p Q.pair F.ϖ) := F.isUniformizer.isUnit
  have ht : ∀ n, t n ^ p ^ n = sharp p Q.pair F.ϖ := fun n ↦
    congrArg (Subtype.val : Q.pair.powerbounded → Q.pair.ring)
      (PreTilt.untilt_iterate_frobeniusEquiv_symm_pow F.ϖ n)
  have htn : ∀ n, IsTopologicallyNilpotent (t n) := fun n ↦
    HuberPair.isTopologicallyNilpotent_of_pow (pow_pos hp.out.pos n) (by
      rw [ht]; exact F.isUniformizer.nilpotent)
  have hint : ∀ y ∈ P.pair.powerbounded, ∀ n, IsIntegral Q.pair.plus (t n • y) := fun y hy n ↦
    isIntegral_of_mem_powerbounded f hf (fun s hs ↦ (hf3 s).mp hs) (htn n) hy
  let T : P.pair.powerbounded →+ Q.pair.powerbounded :=
    { toFun := fun x ↦ ⟨B.trace x, B.trace_mem_powerbounded p hu ht htn (hint x x.2)⟩
      map_zero' := Subtype.ext (map_zero B.trace)
      map_add' := fun x y ↦ Subtype.ext (map_add B.trace (x : P.pair.ring) y) }
  have hTcoe : ∀ x, (T x : Q.pair.ring) = B.trace (x : P.pair.ring) := fun _ ↦ rfl
  have hT : ∀ r x, T (powerboundedMap f.original r * x) = r * T x := by
    intro r x
    apply Subtype.ext
    change B.trace (f.original.hom r * (x : P.pair.ring)) = r * B.trace (x : P.pair.ring)
    rw [← hf, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hTp : ∀ x, PreTilt.untilt (F.ϖ ^ 2) ∣ T (x ^ p) - T x ^ p := by
    intro x
    obtain ⟨c, hc⟩ := F.isUniformizer.sq_dvd
    obtain ⟨u, hu'⟩ := hu
    have hd : (p : Q.pair.ring) = ((u ^ 2 : Q.pair.ringˣ) : Q.pair.ring) * c := by
      rw [Units.val_pow_eq_pow_val, hu']
      exact congrArg Subtype.val hc
    obtain ⟨g, hg, hg'⟩ := B.exists_trace_pow_sub p (hu' ▸ u.isUnit) ht htn (hint x x.2)
      c.2 hd
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    change B.trace ((x : P.pair.ring) ^ p) - B.trace (x : P.pair.ring) ^ p =
      sharp p Q.pair (F.ϖ ^ 2) * g
    rw [hg', sharp_pow, Units.val_pow_eq_pow_val, hu']
  obtain ⟨τ, hτ1, hτ2⟩ := exists_tilted_linearMap f F T hT hTp
  choose α z hα using fun x : P.pair.powerbounded ↦ exists_eq_untilt_add x
  refine ⟨{x // x ∈ s}, inferInstance, fun i ↦ α i.1.1, fun i ↦ α i.1.2, τ, hτ1, fun y ↦ ?_⟩
  obtain ⟨K, _, q, ρ, hq, hρ, hρ0, hqp⟩ := exists_reduction G
  have hqα : ∀ x, ρ (α x) = q x := by
    intro x
    conv_rhs => rw [hα x, map_add, map_mul, hqp, zero_mul, add_zero]
    exact hρ _
  have hGϖ : (PreTilt.untilt (G.ϖ ^ 2) : P.pair.powerbounded) =
      powerboundedMap f.original (PreTilt.untilt (F.ϖ ^ 2)) := by
    have h1 : G.ϖ ^ 2 = f.integral (F.ϖ ^ 2) := (map_pow f.integral F.ϖ 2).symm
    rw [h1, untilt_integral]
  have hqT : ∀ x x' : P.pair.powerbounded, q x = q x' → q (powerboundedMap f.original (T x)) =
      q (powerboundedMap f.original (T x')) := by
    intro x x' h
    have h1 : PreTilt.untilt (G.ϖ ^ 2) ∣ x - x' := by rw [← hq, map_sub, h, sub_self]
    obtain ⟨w, hw⟩ := h1
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub, hq, hw, hGϖ, hT, map_mul]
    exact dvd_mul_right _ _
  have hρτ : ∀ y', ρ (f.integral (τ y')) =
      q (powerboundedMap f.original (T (PreTilt.untilt y'))) := by
    intro y'
    rw [hρ, untilt_integral, ← sub_eq_zero, ← map_sub, ← map_sub, hq]
    obtain ⟨w, hw⟩ := hτ2 y'
    rw [hw, map_mul, ← hGϖ]
    exact dvd_mul_right _ _
  -- the dual basis identity
  have hid : ∑ i : {x // x ∈ s}, powerboundedMap f.original (T (PreTilt.untilt y * i.1.1)) * i.1.2 =
      PreTilt.untilt G.ϖ * PreTilt.untilt y := by
    apply Subtype.ext
    have h1 := congrArg (contraction B)
      (congrArg (fun x ↦ (sharp p P.pair y) ⊗ₜ[Q.pair.ring] (1 : P.pair.ring) * x) hs)
    beta_reduce at h1
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      contraction_tmul_one_mul B he1 he2, Finset.mul_sum, map_sum] at h1
    have h2 : (((PreTilt.untilt G.ϖ : P.pair.powerbounded) * PreTilt.untilt y :
        P.pair.powerbounded) : P.pair.ring) = sharp p P.pair y * sharp p P.pair G.ϖ :=
      mul_comm _ _
    rw [h2, h1, Finset.sum_coe_sort s (fun x ↦ powerboundedMap f.original
      (T (PreTilt.untilt y * x.1)) * x.2)]
    refine (map_sum P.pair.powerbounded.subtype _ _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, contraction_tmul, Algebra.smul_def, hf]
    rfl
  rw [← hρ0, map_sub, map_sum, sub_eq_zero, map_mul, hρ, hρ, ← map_mul, ← hid, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ρ (f.integral (τ (y * α i.1.1)) * α i.1.2) =
    q (powerboundedMap f.original (T (PreTilt.untilt y * i.1.1)) * i.1.2)
  rw [map_mul ρ, hqα, hρτ, map_mul q]
  congr 1
  refine hqT _ _ ?_
  rw [map_mul, map_mul q, map_mul q, ← hρ (α i.1.1), hqα]

section DualBasis

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
  (B : DualBasis R S ι)

include B in
/-- An algebra with a finite dual basis is finite as a module. -/
private theorem module_finite_of_dualBasis : Module.Finite R S :=
  Module.Finite.of_surjective (Fintype.linearCombination R B.vec) fun s ↦
    ⟨fun i ↦ B.coord i s, B.sum_coord_smul s⟩

include B in
/-- An algebra with a finite dual basis is projective as a module. -/
private theorem module_projective_of_dualBasis : Module.Projective R S :=
  Module.Projective.of_split (LinearMap.pi B.coord) (Fintype.linearCombination R B.vec)
    (LinearMap.ext fun s ↦ B.sum_coord_smul s)

end DualBasis

/-- The ring of the tilt of an affine untilt is perfect. -/
private theorem perfectRing_tilt (Y : AffineUntilting p) : PerfectRing Y.tilt.pair.ring p where
  bijective_frobenius := by
    constructor
    · have := HuberPair.isReduced Y.tilt.pair.toHuberPair
      exact frobenius_inj Y.tilt.pair.ring p
    · intro x
      obtain ⟨F⟩ := nonempty_frame Y
      have hn := isTopologicallyNilpotent_integralMap Y.tilt F.isUniformizer.nilpotent
      obtain ⟨u, hu⟩ := isUnit_integralMap Y.tilt F.isUniformizer.isUnit
      obtain ⟨n, hn'⟩ := HuberPair.exists_pow_mul_mem_powerbounded hn x
      obtain ⟨j, hj⟩ : ∃ j, p * n = n + j := Nat.exists_eq_add_of_le
        (Nat.le_mul_of_pos_left n hp.out.pos)
      have hmem : TiltModel.integralMap p Y.pair Y.tilt F.ϖ ^ (p * n) * x ∈
          Y.tilt.pair.powerbounded := by
        rw [hj, add_comm, pow_add, mul_assoc]
        exact mul_mem (pow_mem (integralMap_mem_powerbounded _ _) j) hn'
      obtain ⟨a, ha⟩ := exists_integralMap_eq_of_mem_powerbounded Y.tilt hmem
      refine ⟨((u⁻¹ : Y.tilt.pair.ringˣ) : Y.tilt.pair.ring) ^ n *
        TiltModel.integralMap p Y.pair Y.tilt (rt p a 1), ?_⟩
      change (_ * _) ^ p = x
      have h1 : rt p a 1 ^ p = a := by simpa using rt_pow (p := p) a 1
      rw [mul_pow, ← map_pow, h1, ha, ← hu, ← pow_mul, mul_comm n p, ← mul_assoc, ← mul_pow,
        Units.inv_mul, one_pow, one_mul]

/-- For a finite étale map of affine untilts, multiplication by the uniformizer on the integral tilt
upstairs is a finite sum of products of linear functionals, with values in the integral tilt
downstairs, with elements. -/
private theorem exists_integral_dualBasis (F : Frame Q)
    (hfin : PerfectoidUntiltingSites.IsFiniteEtale p f) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → IntegralRing p P.pair)
      (lam : ι → IntegralRing p P.pair →+ IntegralRing p Q.pair),
      (∀ i r y, lam i (f.integral r * y) = r * lam i y) ∧
        ∀ y, ∑ i, f.integral (lam i y) * b i = (F.map f).ϖ * y := by
  obtain ⟨ι, _, a, b, τ, hτ, happ⟩ := exists_approximate_dualBasis f F hfin
  let lam : ι → IntegralRing p P.pair →+ IntegralRing p Q.pair := fun i ↦
    τ.comp (AddMonoidHom.mulRight (a i))
  have hlam : ∀ i y, lam i y = τ (y * a i) := fun _ _ ↦ rfl
  have hlam' : ∀ i r y, lam i (f.integral r * y) = r * lam i y := by
    intro i r y
    rw [hlam, hlam, mul_assoc, hτ]
  let ψ : IntegralRing p P.pair →+ IntegralRing p P.pair :=
    { toFun := fun y ↦ ∑ i, f.integral (lam i y) * b i
      map_zero' := Finset.sum_eq_zero fun i _ ↦ by rw [map_zero, map_zero, zero_mul]
      map_add' := fun y z ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add, add_mul] }
  have hψ : ∀ y, ψ y = ∑ i, f.integral (lam i y) * b i := fun _ ↦ rfl
  have hreg : ∀ y, f.integral F.ϖ * y = 0 → y = 0 := fun y hy ↦
    eq_zero_of_mul_eq_zero (F.map f).isUniformizer.isUnit hy
  have : IsAdicComplete (Ideal.span {f.integral F.ϖ}) (IntegralRing p P.pair) :=
    isAdicComplete_integralRing P.tilt (F.map f).isUniformizer.isUnit
      (F.map f).isUniformizer.nilpotent
  obtain ⟨v, hv, hvψ⟩ := AlmostIdentity.Internal.exists_correction f.integral hreg ψ (fun r y ↦ by
    rw [hψ, hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam', map_mul, mul_assoc]) (fun y ↦ by
    rw [hψ]
    exact happ y)
  refine ⟨ι, inferInstance, fun i ↦ v (b i), lam, hlam', fun y ↦ ?_⟩
  have h1 := hvψ y
  rw [hψ, map_sum] at h1
  rw [← Finset.sum_congr rfl fun i _ ↦ hv (lam i y) (b i)]
  exact h1

/-- If multiplication by the uniformizer on the integral tilt upstairs is a finite sum of products
of linear functionals with elements, then the ring of the tilt upstairs has a finite dual basis over
the ring of the tilt downstairs. -/
private theorem exists_dualBasis_tilted [Algebra Q.tilt.pair.ring P.tilt.pair.ring]
    (hf : algebraMap Q.tilt.pair.ring P.tilt.pair.ring = f.tilted.hom) (F : Frame Q)
    {ι : Type} [Fintype ι] (b : ι → IntegralRing p P.pair)
    (lam : ι → IntegralRing p P.pair →+ IntegralRing p Q.pair)
    (hlam : ∀ i r y, lam i (f.integral r * y) = r * lam i y)
    (hb : ∀ y, ∑ i, f.integral (lam i y) * b i = (F.map f).ϖ * y) :
    Nonempty (DualBasis Q.tilt.pair.ring P.tilt.pair.ring ι) := by
  let j := TiltModel.integralMap p Q.pair Q.tilt
  let i := TiltModel.integralMap p P.pair P.tilt
  have hcomm : ∀ r, algebraMap Q.tilt.pair.ring P.tilt.pair.ring (j r) = i (f.integral r) := by
    intro r
    rw [hf]
    exact (f.sharp r).1
  have hjc : IsUnit (j F.ϖ) := isUnit_integralMap Q.tilt F.isUniformizer.isUnit
  have hic : IsUnit (i (f.integral F.ϖ)) :=
    isUnit_integralMap P.tilt (F.map f).isUniformizer.isUnit
  have hj : ∀ x, ∃ (n : ℕ) (r : IntegralRing p Q.pair), j F.ϖ ^ n * x = j r := by
    intro x
    obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded
      (isTopologicallyNilpotent_integralMap Q.tilt F.isUniformizer.nilpotent) x
    obtain ⟨r, hr⟩ := exists_integralMap_eq_of_mem_powerbounded Q.tilt hn
    exact ⟨n, r, hr.symm⟩
  have hi : ∀ x, ∃ (n : ℕ) (y : IntegralRing p P.pair), i (f.integral F.ϖ) ^ n * x = i y := by
    intro x
    obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded
      (isTopologicallyNilpotent_integralMap P.tilt (F.map f).isUniformizer.nilpotent) x
    obtain ⟨r, hr⟩ := exists_integralMap_eq_of_mem_powerbounded P.tilt hn
    exact ⟨n, r, hr.symm⟩
  choose lam' hlam' using fun k ↦ AlmostIdentity.Internal.exists_extension f.integral j i hcomm hjc
    (integralMap_injective P.tilt) hj hi (lam k) (hlam k)
  obtain ⟨u, hu⟩ := hic
  refine ⟨{
    vec := fun k ↦ ((u⁻¹ : P.tilt.pair.ringˣ) : P.tilt.pair.ring) * i (b k)
    coord := lam'
    sum_coord_smul := fun m ↦ ?_ }⟩
  have hint : ∀ y, ∑ k, lam' k (i y) • (((u⁻¹ : P.tilt.pair.ringˣ) : P.tilt.pair.ring) * i (b k)) =
      i y := by
    intro y
    have h1 := congrArg i (hb y)
    rw [map_sum, map_mul] at h1
    have h2 : i ((F.map f).ϖ) = u := hu.symm
    rw [h2] at h1
    calc ∑ k, lam' k (i y) • (((u⁻¹ : P.tilt.pair.ringˣ) : P.tilt.pair.ring) * i (b k))
        = ((u⁻¹ : P.tilt.pair.ringˣ) : P.tilt.pair.ring) *
            ∑ k, i (f.integral (lam k y) * b k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hlam', Algebra.smul_def, hcomm, map_mul]
          ring
      _ = i y := by rw [h1, Units.inv_mul_cancel_left]
  obtain ⟨n, y, hy⟩ := hi m
  have h3 : j F.ϖ ^ n • m = i y := by rw [Algebra.smul_def, map_pow, hcomm, hy]
  have h4 := hint y
  rw [← h3] at h4
  simp only [map_smul, smul_assoc, ← Finset.smul_sum] at h4
  exact (hjc.pow n).smul_left_cancel.mp h4

/-- An element stabilizing a finitely generated submodule which contains a unit is integral. -/
private theorem isIntegral_of_mul_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {L : Submodule R S} (hL : L.FG) {c : S} (hc : IsUnit c) (hcL : c ∈ L) {x : S}
    (hx : ∀ l ∈ L, x * l ∈ L) : IsIntegral R x := by
  have : Module.Finite R L := Module.Finite.iff_fg.mpr hL
  let g : L →ₗ[R] L := (LinearMap.mulLeft R x).restrict hx
  obtain ⟨q, hq, hq0⟩ := LinearMap.exists_monic_and_aeval_eq_zero R g
  refine ⟨q, hq, ?_⟩
  have key : ∀ (q : Polynomial R) (l : L), ((Polynomial.aeval g q l : L) : S) =
      Polynomial.aeval x q * l := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      intro l
      rw [map_add, map_add, add_mul, LinearMap.add_apply, Submodule.coe_add, hq, hr]
    | monomial n a =>
      intro l
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.algebraMap_end_eq_smul_id,
        smul_mul_assoc]
      have hpow : ∀ (n : ℕ) (l : L), (((g ^ n) l : L) : S) = x ^ n * l := by
        intro n
        induction n with
        | zero => intro l; simp
        | succ n ih =>
          intro l
          rw [pow_succ', mul_apply_eq_comp]
          change x * (((g ^ n) l : L) : S) = _
          rw [ih, pow_succ']
          ring
      change ((a • (g ^ n) l : L) : S) = _
      rw [Submodule.coe_smul, hpow, Algebra.smul_def, mul_assoc]
  have h1 := key q ⟨c, hcL⟩
  rw [hq0] at h1
  exact hc.mul_left_eq_zero.mp h1.symm

/-- If multiplication by the uniformizer on the integral tilt upstairs is a finite sum of products
of linear functionals with elements, then the multiples of the square of the uniformizer are
integral over the plus subring of the tilt downstairs. -/
private theorem isIntegralElem_of_sq_mul (F : Frame Q) {ι : Type} [Fintype ι]
    (b : ι → IntegralRing p P.pair) (lam : ι → IntegralRing p P.pair →+ IntegralRing p Q.pair)
    (hb : ∀ y, ∑ i, f.integral (lam i y) * b i = (F.map f).ϖ * y) (y : IntegralRing p P.pair) :
    (f.tilted.hom.comp Q.tilt.pair.plus.subtype).IsIntegralElem
      (TiltModel.integralMap p P.pair P.tilt ((F.map f).ϖ ^ 2 * y)) := by
  let := (f.tilted.hom.comp Q.tilt.pair.plus.subtype).toAlgebra
  let i := TiltModel.integralMap p P.pair P.tilt
  let L : Submodule Q.tilt.pair.plus P.tilt.pair.ring :=
    Submodule.span Q.tilt.pair.plus (Set.range fun k ↦ i (b k))
  have hmem : ∀ s, i ((F.map f).ϖ ^ 2 * s) ∈ L := by
    intro s
    have h1 : (F.map f).ϖ ^ 2 * s = ∑ k, f.integral (F.ϖ * lam k s) * b k := by
      rw [sq, mul_assoc, ← hb s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, ← mul_assoc]; rfl
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have h2 : TiltModel.integralMap p Q.pair Q.tilt (F.ϖ * lam k s) ∈ Q.tilt.pair.plus := by
      rw [integralMap_mem_plus, sharp_mul]
      exact HuberPair.mem_plus_of_isTopologicallyNilpotent
        (HuberPair.isTopologicallyNilpotent_mul F.isUniformizer.nilpotent (sharp_mem _))
    have h3 : i (f.integral (F.ϖ * lam k s) * b k) =
        (⟨_, h2⟩ : Q.tilt.pair.plus) • i (b k) := by
      rw [map_mul, Algebra.smul_def]
      congr 1
      exact (f.sharp _).1.symm
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine isIntegral_of_mul_mem (R := Q.tilt.pair.plus) (L := L)
    (Submodule.fg_span (Set.finite_range _)) (c := i ((F.map f).ϖ ^ 2 * 1)) ?_ (hmem 1) ?_
  · refine isUnit_integralMap P.tilt ?_
    rw [mul_one, sharp_pow]
    exact (F.map f).isUniformizer.isUnit.pow 2
  · intro l hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨k, rfl⟩ := hl
      change i _ * i (b k) ∈ L
      rw [← map_mul, mul_assoc]
      exact hmem _
    | zero => rw [mul_zero]; exact L.zero_mem
    | add l l' _ _ h h' => rw [mul_add]; exact L.add_mem h h'
    | smul a l _ h => rw [mul_smul_comm]; exact L.smul_mem _ h

/-- An element of `C'` integral over the plus subring of `C` lies in the plus subring of `C'`. -/
theorem Internal.mem_plus_of_isIntegralElem {C C' : HuberPair} (g : RingMap C C') {x : C'.ring}
    (hx : (g.hom.comp C.plus.subtype).IsIntegralElem x) : x ∈ C'.plus := by
  obtain ⟨q, hq, hq0⟩ := hx
  let i : C.plus →+* C'.plus := (g.hom.comp C.plus.subtype).codRestrict C'.plus fun a ↦
    g.plus _ a.2
  have hint : IsIntegral C'.plus x := by
    refine ⟨q.map i, hq.map i, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hq0
  have := C'.plus_integral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := C'.plus) (A := C'.ring)).mp hint
  rw [← hy]
  exact y.2

/-- Assume that the multiples of the square of the uniformizer in the integral tilt upstairs are
integral over the plus subring of the tilt downstairs. If the sharp of an element of the integral
tilt upstairs is integral over the plus subring downstairs, then the element is integral over the
plus subring of the tilt downstairs. -/
private theorem isIntegralElem_of_sharp (F : Frame Q)
    (hsq : ∀ y : IntegralRing p P.pair, (f.tilted.hom.comp Q.tilt.pair.plus.subtype).IsIntegralElem
      (TiltModel.integralMap p P.pair P.tilt ((F.map f).ϖ ^ 2 * y)))
    {y : IntegralRing p P.pair}
    (hy : (f.original.hom.comp Q.pair.plus.subtype).IsIntegralElem (sharp p P.pair y)) :
    (f.tilted.hom.comp Q.tilt.pair.plus.subtype).IsIntegralElem
      (TiltModel.integralMap p P.pair P.tilt y) := by
  obtain ⟨q, hq, hq0⟩ := hy
  let := (f.tilted.hom.comp Q.tilt.pair.plus.subtype).toAlgebra
  let i := TiltModel.integralMap p P.pair P.tilt
  let d := q.natDegree
  -- lifts of the coefficients to the integral tilt of the base
  let r : ℕ → Q.pair.powerbounded := fun k ↦ ⟨q.coeff k, Q.pair.plus_bound (q.coeff k).2⟩
  choose ρ z hρ using fun k ↦ exists_eq_untilt_add (r k)
  have hρmem : ∀ k, TiltModel.integralMap p Q.pair Q.tilt (ρ k) ∈ Q.tilt.pair.plus := by
    intro k
    rw [integralMap_mem_plus]
    have h1 : (q.coeff k : Q.pair.ring) = sharp p Q.pair (ρ k) + p * z k :=
      congrArg Subtype.val (hρ k)
    have h2 : sharp p Q.pair (ρ k) = q.coeff k - p * z k := by rw [h1]; ring
    rw [h2]
    exact sub_mem (q.coeff k).2 (HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul Q.pair.p_nilpotent (z k).2))
  let c : ℕ → Q.tilt.pair.plus := fun k ↦ ⟨_, hρmem k⟩
  let t : Polynomial Q.tilt.pair.plus :=
    ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ (k + 1)
  have ht : t.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun k hk ↦ ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hk)
  let e : IntegralRing p P.pair :=
    y ^ (d + 1) + ∑ k ∈ Finset.range d, f.integral (ρ k) * y ^ (k + 1)
  have heval : Polynomial.aeval (i y) (Polynomial.X ^ (d + 1) + t) = i e := by
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum, map_add, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_pow]
    congr 1
    exact (f.sharp (ρ k)).1
  -- the value is divisible by the square of the uniformizer
  obtain ⟨K, _, qK, ρK, -, hρK, hρK0, hqp⟩ := exists_reduction (F.map f)
  have hzero : PreTilt.untilt y ^ d + ∑ k ∈ Finset.range d,
      powerboundedMap f.original (r k) * PreTilt.untilt y ^ k = 0 := by
    apply Subtype.ext
    have h1 := hq0
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one,
      one_mul, add_comm] at h1
    refine ((map_add P.pair.powerbounded.subtype _ _).trans ?_).trans h1
    rw [map_pow, map_sum]
    rfl
  have hred : ρK e = 0 := by
    have h1 : ∀ k, ρK (f.integral (ρ k)) = qK (powerboundedMap f.original (r k)) := by
      intro k
      rw [hρK, untilt_integral, hρ k, map_add, map_add, map_mul, map_natCast, map_mul, hqp,
        zero_mul, add_zero]
    have h2 : ρK e = qK (PreTilt.untilt y * (PreTilt.untilt y ^ d + ∑ k ∈ Finset.range d,
        powerboundedMap f.original (r k) * PreTilt.untilt y ^ k)) := by
      rw [map_add, map_pow, map_sum, map_mul, map_add, map_pow, map_sum, hρK y, mul_add,
        ← pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, h1, hρK y]
      ring
    rw [h2, hzero, mul_zero, map_zero]
  obtain ⟨s, hs⟩ := (hρK0 e).mp hred
  have hint : IsIntegral Q.tilt.pair.plus (i e) := by
    rw [hs]
    exact hsq s
  exact IsIntegral.of_aeval_monic (Polynomial.monic_X_pow_add ht)
    (by
      rcases subsingleton_or_nontrivial Q.tilt.pair.plus with h | h
      · exact absurd (Subsingleton.elim (0 : Q.tilt.pair.plus) 1) (fun h01 ↦ by
          have h2 := congrArg Subtype.val h01
          have : Nontrivial Q.tilt.pair.ring := CharP.nontrivial_of_char_ne_one
            (R := Q.tilt.pair.ring) (v := p) hp.out.ne_one
          exact zero_ne_one h2)
      · have h1 : (Polynomial.X ^ (d + 1) + t).degree = ((d + 1 : ℕ) : WithBot ℕ) :=
          (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])).trans
            (Polynomial.degree_X_pow _)
        rw [Polynomial.natDegree_eq_of_degree_eq_some h1]
        exact Nat.succ_ne_zero d) (heval ▸ hint)

/-- **The tilt of a finite étale map is finite étale.** For a prime `p`, if the map of rings of a
map of affine untilts is finite étale and the plus subring upstairs is the integral closure of the
plus subring downstairs, the same holds for the tilted map. -/
theorem isFiniteEtale_tilted (hfin : PerfectoidUntiltingSites.IsFiniteEtale p f) :
    PerfectoidLocalModels.IsFiniteEtale (P := Q.tilt.pair.toHuberPair)
      (Q := P.tilt.pair.toHuberPair) f.tilted := by
  obtain ⟨F⟩ := nonempty_frame Q
  obtain ⟨ι, _, b, lam, hlam, hb⟩ := exists_integral_dualBasis f F hfin
  let := f.tilted.hom.toAlgebra
  obtain ⟨B⟩ := exists_dualBasis_tilted f rfl F b lam hlam hb
  have h1 : Module.Finite Q.tilt.pair.ring P.tilt.pair.ring := module_finite_of_dualBasis B
  have h2 : Module.Projective Q.tilt.pair.ring P.tilt.pair.ring := module_projective_of_dualBasis B
  have h3 : Module.FinitePresentation Q.tilt.pair.ring P.tilt.pair.ring :=
    Module.finitePresentation_of_projective _ _
  have := perfectRing_tilt P
  have := perfectRing_tilt Q
  have h4 : Algebra.FormallyEtale Q.tilt.pair.ring P.tilt.pair.ring :=
    PerfectEtale.formallyEtale p
  refine ⟨h1, ⟨h4, inferInstance⟩, fun x ↦ ⟨fun hx ↦ ?_,
    Internal.mem_plus_of_isIntegralElem f.tilted⟩⟩
  obtain ⟨y, rfl, hy⟩ := (P.tilt.plus x).mp hx
  obtain ⟨-, -, hf3⟩ := hfin
  exact isIntegralElem_of_sharp f F (isIntegralElem_of_sq_mul f F b lam hb) ((hf3 _).mp hy)

end MathlibExt.AlgebraicGeometry.PerfectoidFiniteEtaleTilting
