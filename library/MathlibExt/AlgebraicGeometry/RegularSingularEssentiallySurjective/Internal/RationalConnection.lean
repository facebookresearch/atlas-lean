/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.MatrixEntries
public import MathlibExt.AlgebraicGeometry.RegularSingularHorizontalMatrices
import MathlibExt.Analysis.Complex.RationalSingularities
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Rational connection matrices from their analytic behaviour

A matrix function that is holomorphic off `S`, has simple poles at the points of `S` and is, near
infinity, a rational gauge transform of a matrix that is `O(1/z)`, is a rational connection matrix,
regular singular at every point and at infinity (`exists_regularSingular_matrix`). It has polynomial
growth at infinity, so it is rational by Liouville's theorem. A connection matrix with a simple pole
at `a`, or `O(1/z)` at infinity, preserves the standard logarithmic lattice there.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Polynomial Filter Bornology Asymptotics
open scoped Topology
open MathlibExt.AlgebraicGeometry.RegularSingularConnections

/-! ### Regularity of rational functions -/

private theorem X_sub_C_mem (a z : ℂ) :
    (RatFunc.X - RatFunc.C a : RationalFunctions) ∈ finiteLocalRing z := by
  rw [mem_finiteLocalRing_iff, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    RatFunc.denom_algebraMap]
  simp

/-- A rational function with a finite limit at `a` is regular at `a`. -/
private theorem mem_finiteLocalRing_of_tendsto {f : RationalFunctions} {a c : ℂ}
    (h : Tendsto (fun z => f.eval (RingHom.id ℂ) z) (𝓝[≠] a) (𝓝 c)) : f ∈ finiteLocalRing a := by
  refine mem_finiteLocalRing_iff.2 ?_
  rcases f.analyticAt_eval_or_pole a with ⟨hreg, _⟩ | ⟨_, hpole⟩
  · exact hreg
  · exact absurd hpole (h.not_tendsto (Metric.disjoint_nhds_cobounded c))

/-- A non-zero polynomial has no zero near infinity. -/
private theorem eventually_eval_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in cobounded ℂ, p.eval z ≠ 0 := by
  have hfin : {z : ℂ | p.eval z = 0}.Finite :=
    (p.roots.toFinset.finite_toSet).subset fun z hz => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
      exact hz
  exact isBounded_def.1 hfin.isBounded

/-- A rational function is regular near infinity. -/
private theorem eventually_mem_finiteLocalRing (f : RationalFunctions) :
    ∀ᶠ z in cobounded ℂ, f ∈ finiteLocalRing z :=
  (eventually_eval_ne_zero f.denom_ne_zero).mono fun _ hz => mem_finiteLocalRing_iff.2 hz

private theorem isBigO_pow_natDegree {p : ℂ[X]} (hp : p ≠ 0) :
    (fun z : ℂ => z ^ p.natDegree) =O[cobounded ℂ] fun z => p.eval z :=
  (isBigO_self_const_mul (leadingCoeff_ne_zero.2 hp) _ _).trans
    p.isEquivalent_cobounded_leading_monomial.symm.isBigO

private theorem eval_mul_denom (f : RationalFunctions) :
    ∀ᶠ z in cobounded ℂ, f.eval (RingHom.id ℂ) z * f.denom.eval z = f.num.eval z :=
  (eventually_eval_ne_zero f.denom_ne_zero).mono fun z hz => by
    rw [RatFunc.eval, eval₂_id, eval₂_id, div_mul_cancel₀ _ hz]

/-- Regularity at infinity in terms of the degree. -/
private theorem mem_infinityLocalRing_iff {f : RationalFunctions} :
    f ∈ infinityLocalRing ↔ f = 0 ∨ f.intDegree ≤ 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have key : RatFunc.inftyValuation ℂ f ≤ 1 ↔ f.intDegree ≤ 0 := by
      rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero ℂ hf,
        ← WithZero.exp_zero, WithZero.exp_le_exp]
    rw [← key]
    simp only [hf, false_or]
    unfold infinityLocalRing
    exact Iff.rfl

/-- A rational function bounded near infinity is regular at infinity. -/
private theorem mem_infinityLocalRing_of_isBigO {f : RationalFunctions}
    (h : (fun z => f.eval (RingHom.id ℂ) z) =O[cobounded ℂ] fun _ => (1 : ℂ)) :
    f ∈ infinityLocalRing := by
  refine mem_infinityLocalRing_iff.2 (or_iff_not_imp_left.2 fun hf => ?_)
  by_contra hdeg
  have hlt : f.denom.natDegree < f.num.natDegree := by
    rw [RatFunc.intDegree] at hdeg
    omega
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have h1 : (fun z => f.num.eval z) =O[cobounded ℂ] fun z => f.denom.eval z :=
    (h.mul (isBigO_refl (fun z => f.denom.eval z) (cobounded ℂ))).congr' (eval_mul_denom f)
      (Eventually.of_forall fun z => one_mul _)
  have h2 := ((isBigO_pow_natDegree hnum).trans h1).trans f.denom.isBigO_cobounded_pow_natDegree
  have h3 := h2.trans_isLittleO (isLittleO_pow_pow_cobounded_of_lt (R := ℂ) hlt)
  refine isLittleO_irrefl ?_ h3
  exact ((eventually_ne_cobounded (0 : ℂ)).mono fun z hz => pow_ne_zero _ hz).frequently

/-- The normalized derivation differentiates polynomials. -/
private theorem derivation_poly (δ : RationalDerivative) (p : ℂ[X]) :
    δ.derivation (algebraMap ℂ[X] RationalFunctions p) =
      algebraMap ℂ[X] RationalFunctions (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n a =>
    have hC : δ.derivation (RatFunc.C a) = 0 := δ.derivation.map_algebraMap a
    have e : ∀ (b : ℂ) (m : ℕ), algebraMap ℂ[X] RationalFunctions (monomial m b) =
        RatFunc.C b * RatFunc.X ^ m := fun b m => by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [derivative_monomial, e, e, Derivation.leibniz, Derivation.leibniz_pow, hC, δ.coordinate]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, nsmul_eq_mul, map_mul, map_natCast]
    ring

private theorem natDegree_wronskian_add_one_le (p q : ℂ[X]) (hpq : p.natDegree ≤ q.natDegree)
    (hne : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have h1 := natDegree_derivative_le p
  have h2 := natDegree_derivative_le q
  have hq : 1 ≤ q.natDegree := by
    by_contra h0
    have hq0 : q.natDegree = 0 := by omega
    have hp0 : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hq0, eq_C_of_natDegree_eq_zero hp0] at hne
    simp at hne
  have ha := natDegree_mul_le (p := derivative p) (q := q)
  have hb := natDegree_mul_le (p := p) (q := derivative q)
  have hsub := natDegree_sub_le (derivative p * q) (p * derivative q)
  by_cases hp : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp] at hne ⊢
    simp only [derivative_C, zero_mul, zero_sub, natDegree_neg, natDegree_C, zero_add] at hne ⊢
    calc (C (p.coeff 0) * derivative q).natDegree + 1
        ≤ (derivative q).natDegree + 1 := by
          gcongr
          exact natDegree_C_mul_le _ _
      _ ≤ q.natDegree := by omega
  · omega

/-- `t δ` keeps the valuation ring at infinity. -/
private theorem X_mul_derivation_mem (δ : RationalDerivative) {f : RationalFunctions}
    (hf : f ∈ infinityLocalRing) : RatFunc.X * δ.derivation f ∈ infinityLocalRing := by
  rcases mem_infinityLocalRing_iff.1 hf with rfl | hdeg
  · simp
  have hpq0 : f.num.natDegree ≤ f.denom.natDegree := by
    have h := hdeg
    rw [RatFunc.intDegree] at h
    omega
  set p := f.num
  set q := f.denom
  have hq0 : q ≠ 0 := f.denom_ne_zero
  have hf' : f = algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q :=
    (RatFunc.num_div_denom f).symm
  have hqK : algebraMap ℂ[X] RationalFunctions q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] RationalFunctions)).2 hq0
  have hδ : RatFunc.X * δ.derivation f = algebraMap ℂ[X] RationalFunctions
      (X * (derivative p * q - p * derivative q)) / algebraMap ℂ[X] RationalFunctions (q ^ 2) := by
    rw [hf', Derivation.leibniz_div, derivation_poly, derivation_poly]
    simp only [map_mul, map_sub, map_pow, smul_eq_mul, RatFunc.algebraMap_X]
    field_simp
  rw [hδ]
  refine mem_infinityLocalRing_iff.2 ?_
  by_cases hw : derivative p * q - p * derivative q = 0
  · left; simp [hw]
  · right
    have hpq : p.natDegree ≤ q.natDegree := hpq0
    have hnum : X * (derivative p * q - p * derivative q) ≠ 0 := mul_ne_zero X_ne_zero hw
    rw [RatFunc.intDegree_div
      ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] RationalFunctions)).2 hnum)
      ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] RationalFunctions)).2 (pow_ne_zero 2 hq0)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_X_mul hw,
      natDegree_pow]
    have := natDegree_wronskian_add_one_le p q hpq hw
    omega

/-! ### Standard lattices -/

/-- If `τ δ` preserves the subring `O` and `τ A` has entries in `O`, then the vectors with
coordinates in `O` form a finitely generated full lattice that `τ ∇` preserves. -/
private theorem exists_stable_lattice (δ : RationalDerivative) (O : Subring RationalFunctions)
    {τ : RationalFunctions} (hτ : ∀ f ∈ O, τ * δ.derivation f ∈ O) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions} (hA : ∀ i j, τ * A i j ∈ O) :
    ∃ Λ : Submodule O (Fin r → RationalFunctions), Λ.FG ∧
      Submodule.span RationalFunctions (Λ : Set (Fin r → RationalFunctions)) = ⊤ ∧
        ∀ v, v ∈ Λ → τ • connection δ A v ∈ Λ := by
  let e : Fin r → Fin r → RationalFunctions := fun i => Pi.single i 1
  have hmem : ∀ v, v ∈ Submodule.span O (Set.range e) ↔ ∀ i, v i ∈ O := fun v => by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨?_, fun h => ⟨fun i => ⟨v i, h i⟩, ?_⟩⟩
    · rintro ⟨c, rfl⟩ i
      simp [e, Finset.sum_apply, Pi.single_apply, Subring.smul_def]
    · funext j
      simp [e, Finset.sum_apply, Pi.single_apply, Subring.smul_def]
  refine ⟨Submodule.span O (Set.range e), Submodule.fg_span (Set.finite_range _), ?_,
    fun v hv => (hmem _).2 fun i => ?_⟩
  · rw [eq_top_iff, ← (Pi.basisFun RationalFunctions (Fin r)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    exact Submodule.subset_span ⟨i, rfl⟩
  · simp only [Pi.smul_apply, connection, smul_eq_mul, mul_sub, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine sub_mem (hτ _ ((hmem v).1 hv i)) (sum_mem fun j _ => ?_)
    rw [← mul_assoc]
    exact mul_mem (hA i j) ((hmem v).1 hv j)

/-- A connection matrix with at most a simple pole at `a` is regular singular at `a`. -/
private theorem regularSingularAt_of_mem (δ : RationalDerivative) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions} {a : ℂ}
    (hA : ∀ i j, (RatFunc.X - RatFunc.C a) * A i j ∈ finiteLocalRing a) :
    RegularSingularAt δ A a :=
  exists_stable_lattice δ _ (fun _ hf => mul_mem (X_sub_C_mem a a) (δ.hasDerivAt_eval hf).1) hA

/-- A connection matrix `A` with `t A` regular at infinity is regular singular at infinity. -/
private theorem regularSingularAtInfinity_of_mem (δ : RationalDerivative) {r : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions}
    (hA : ∀ i j, RatFunc.X * A i j ∈ infinityLocalRing) : RegularSingularAtInfinity δ A :=
  exists_stable_lattice δ _
    (fun _ hf => by simpa only [neg_mul] using neg_mem (X_mul_derivation_mem δ hf))
    fun i j => by simpa only [neg_mul] using neg_mem (hA i j)

/-- If `H K + δ(H) = A H` with `H` invertible and `t K` regular at infinity, then `A` is regular
singular at infinity. -/
private theorem regularSingularAtInfinity_of_rel (δ : RationalDerivative) {r : ℕ}
    {A H K : Matrix (Fin r) (Fin r) RationalFunctions} (hH : IsUnit H.det)
    (hrel : H * K + H.map δ.derivation = A * H)
    (hK : ∀ i j, RatFunc.X * K i j ∈ infinityLocalRing) : RegularSingularAtInfinity δ A := by
  obtain ⟨Λ, hfg, hspan, hstab⟩ := regularSingularAtInfinity_of_mem δ hK
  have hconn : ∀ v, connection δ A (H.mulVec v) = H.mulVec (connection δ K v) := fun v => by
    have h1 : (fun i => δ.derivation (H.mulVec v i)) =
        (H.map δ.derivation).mulVec v + H.mulVec fun i => δ.derivation (v i) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.map_apply, map_sum,
        Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      rw [add_comm]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) rfl
    have h2 : connection δ A (H.mulVec v) =
        (fun i => δ.derivation (H.mulVec v i)) - A.mulVec (H.mulVec v) := rfl
    have h3 : connection δ K v = (fun i => δ.derivation (v i)) - K.mulVec v := rfl
    rw [h2, h1, h3, Matrix.mulVec_mulVec, ← hrel, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
    abel
  let f : (Fin r → RationalFunctions) →ₗ[infinityLocalRing] (Fin r → RationalFunctions) :=
    (Matrix.mulVecLin H).restrictScalars infinityLocalRing
  refine ⟨Λ.map f, hfg.map f, ?_, ?_⟩
  · have hsub : (Λ.map f : Set (Fin r → RationalFunctions)) = Matrix.mulVecLin H '' Λ := rfl
    rw [hsub, Submodule.span_image, hspan, Submodule.map_top, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det H).2 hH)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨(-RatFunc.X : RationalFunctions) • connection δ K v, hstab v hv, ?_⟩
    change H.mulVec ((-RatFunc.X : RationalFunctions) • connection δ K v) =
      (-RatFunc.X : RationalFunctions) • connection δ A (H.mulVec v)
    rw [hconn, Matrix.mulVec_smul]

/-! ### Growth and rationality -/

/-- Polynomial growth at infinity. -/
private def PolyGrowth (f : ℂ → ℂ) : Prop := ∃ N : ℕ, f =O[cobounded ℂ] (· ^ N)

/-- Bounded functions have polynomial growth. -/
private theorem PolyGrowth.of_isBigO_one {f : ℂ → ℂ} (h : f =O[cobounded ℂ] fun _ => (1 : ℂ)) :
    PolyGrowth f := ⟨0, by simpa using h⟩

/-- Polynomial growth depends only on the values near infinity. -/
private theorem PolyGrowth.congr {f g : ℂ → ℂ} (hf : PolyGrowth f) (h : f =ᶠ[cobounded ℂ] g) :
    PolyGrowth g := hf.imp fun _ hN => hN.congr' h EventuallyEq.rfl

/-- Sums have polynomial growth. -/
private theorem PolyGrowth.add {f g : ℂ → ℂ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun z => f z + g z := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨max N M, (hN.trans (isBigO_pow_pow_cobounded_of_le (le_max_left N M))).add
    (hM.trans (isBigO_pow_pow_cobounded_of_le (le_max_right N M)))⟩

/-- Products have polynomial growth. -/
private theorem PolyGrowth.mul {f g : ℂ → ℂ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth fun z => f z * g z := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨N + M, (hN.mul hM).congr_right fun z => (pow_add z N M).symm⟩

/-- Finite sums have polynomial growth. -/
private theorem PolyGrowth.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, PolyGrowth (f i)) : PolyGrowth fun z => ∑ i ∈ s, f i z := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction f PolyGrowth (fun _ _ h h' => h.add h')
    (PolyGrowth.of_isBigO_one (isBigO_zero _ _)) hf

/-- Rational functions have polynomial growth. -/
private theorem polyGrowth_eval (f : RationalFunctions) :
    PolyGrowth fun z => f.eval (RingHom.id ℂ) z := by
  have h1 : (fun _ => (1 : ℂ)) =O[cobounded ℂ] fun z => f.denom.eval z := by
    have h := (isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le f.denom.natDegree)).trans
      (isBigO_pow_natDegree f.denom_ne_zero)
    simpa using h
  have h2 : (fun z => (f.denom.eval z)⁻¹) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
    have h := h1.inv_rev (Eventually.of_forall fun z h0 => absurd h0 one_ne_zero)
    simpa using h
  refine (PolyGrowth.mul ⟨_, f.num.isBigO_cobounded_pow_natDegree⟩
    (PolyGrowth.of_isBigO_one h2)).congr ?_
  filter_upwards with z
  rw [RatFunc.eval, eval₂_id, eval₂_id, div_eq_mul_inv]

/-- **Rationality of functions meromorphic on the sphere.** A function holomorphic off a finite
set `S`, meromorphic at the points of `S` and of polynomial growth at infinity agrees off `S` with
a rational function whose reduced denominator does not vanish off `S`. -/
private theorem exists_ratFunc_eq {S : Finset ℂ} {f : ℂ → ℂ}
    (hf : ∀ z, z ∉ S → DifferentiableAt ℂ f z) (hS : ∀ a ∈ S, MeromorphicAt f a)
    {N : ℕ} (hinf : f =O[cobounded ℂ] (· ^ N)) :
    ∃ r : RatFunc ℂ, (∀ z, z ∉ S → r.denom.eval z ≠ 0) ∧
      ∀ z, z ∉ S → r.eval (RingHom.id ℂ) z = f z := by
  classical
  choose! n hn using hS
  let Q : ℂ[X] := ∏ a ∈ S, (X - C a) ^ (n a)
  have hQeval : ∀ z, Q.eval z = ∏ a ∈ S, (z - a) ^ (n a) := fun z => by
    simp [Q, eval_prod]
  have hQne : ∀ z, z ∉ S → Q.eval z ≠ 0 := fun z hz => by
    rw [hQeval, Finset.prod_ne_zero_iff]
    intro a ha
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => hz (h ▸ ha))
  let g : ℂ → ℂ := fun z => Q.eval z * f z
  have hg : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ S
    · let Q' : ℂ[X] := ∏ b ∈ S.erase z, (X - C b) ^ (n b)
      have hsplit : g = fun w => Q'.eval w * ((w - z) ^ (n z) • f w) := by
        funext w
        simp only [g, hQeval, Q', eval_prod, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]
        rw [← Finset.mul_prod_erase S (fun b => (w - b) ^ (n b)) hz]
        ring
      rw [hsplit]
      exact (Q'.differentiable z).mul (hn z hz).differentiableAt
    · exact (Q.differentiable z).mul (hf z hz)
  have hgrowth : g =O[cobounded ℂ] (· ^ (Q.natDegree + N)) :=
    (Q.isBigO_cobounded_pow_natDegree.mul hinf).congr_right fun z => (pow_add z _ _).symm
  obtain ⟨p, -, hp⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow hgrowth
  have hQ0 : ∀ z, z ∉ S → Q ≠ 0 := fun z hz h => hQne z hz (by rw [h, eval_zero])
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) Q, fun z hz h => ?_,
    fun z hz => ?_⟩
  · exact hQne z hz (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p Q) h)
  · have hQK : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 (hQ0 z hz)
    set r := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) Q with hr
    have hrQ : r * algebraMap ℂ[X] (RatFunc ℂ) Q = algebraMap ℂ[X] (RatFunc ℂ) p :=
      div_mul_cancel₀ _ hQK
    have hrden : r.denom.eval₂ (RingHom.id ℂ) z ≠ 0 := by
      rw [eval₂_id]
      exact fun h => hQne z hz (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p Q) h)
    have hQden : (algebraMap ℂ[X] (RatFunc ℂ) Q).denom.eval₂ (RingHom.id ℂ) z ≠ 0 := by
      rw [RatFunc.denom_algebraMap]
      simp
    have key := RatFunc.eval_mul (RingHom.id ℂ) z hrden hQden
    rw [hrQ, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at key
    simp only [Algebra.algebraMap_self, RingHom.id_apply, eval₂_id] at key
    have hfz : Q.eval z * f z = p.eval z := congrFun hp z
    have hrz : r.eval (RingHom.id ℂ) z * Q.eval z = p.eval z := key.symm
    exact mul_right_cancel₀ (hQne z hz) (hrz.trans (by rw [← hfz, mul_comm]))

/-- **Rational matrices from meromorphic matrices.** A matrix function holomorphic off a finite set
`S`, meromorphic at the points of `S` and of polynomial growth at infinity, entrywise, is the
evaluation off `S` of a rational matrix with poles in `S`. -/
private theorem exists_rationalMatrix_eq {S : Finset ℂ} {m n : ℕ} {Ω : ℂ → Matrix (Fin m) (Fin n) ℂ}
    (hf : ∀ i j z, z ∉ S → DifferentiableAt ℂ (fun w => Ω w i j) z)
    (hS : ∀ i j, ∀ a ∈ S, MeromorphicAt (fun w => Ω w i j) a)
    (hinf : ∀ i j, ∃ N : ℕ, (fun w => Ω w i j) =O[cobounded ℂ] (· ^ N)) :
    ∃ A : Matrix (Fin m) (Fin n) RationalFunctions, PolesWithin S A ∧
      ∀ z, z ∉ S → evaluated A z = Ω z := by
  choose N hN using hinf
  choose r hrden hreval using fun i j => exists_ratFunc_eq (hf i j) (hS i j) (hN i j)
  refine ⟨fun i j => r i j, fun z hz i j => hrden i j z hz, fun z hz => ?_⟩
  ext i j
  exact hreval i j z hz

/-! ### Rational connection matrices -/

private theorem eval_sum_mul {ι : Type*} (s : Finset ι) {f g : ι → RationalFunctions} {z : ℂ}
    (hf : ∀ i, f i ∈ finiteLocalRing z) (hg : ∀ i, g i ∈ finiteLocalRing z) :
    RatFunc.eval (RingHom.id ℂ) z (∑ i ∈ s, f i * g i) =
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) z (f i) * RatFunc.eval (RingHom.id ℂ) z (g i) := by
  classical
  have hden : ∀ {h : RationalFunctions}, h ∈ finiteLocalRing z →
      h.denom.eval₂ (RingHom.id ℂ) z ≠ 0 := fun hh => by
    rw [eval₂_id]
    exact mem_finiteLocalRing_iff.1 hh
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, RatFunc.eval_add _ _
      (hden (mul_mem (hf i) (hg i))) (hden (sum_mem fun j _ => mul_mem (hf j) (hg j))),
      RatFunc.eval_mul _ _ (hden (hf i)) (hden (hg i)), ih]

private theorem evaluated_mul_eq {r : ℕ} {M N : Matrix (Fin r) (Fin r) RationalFunctions} {z : ℂ}
    (hM : ∀ i j, M i j ∈ finiteLocalRing z) (hN : ∀ i j, N i j ∈ finiteLocalRing z) :
    evaluated (M * N) z = evaluated M z * evaluated N z := by
  ext i j
  change RatFunc.eval (RingHom.id ℂ) z ((M * N) i j) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact eval_sum_mul _ (hM i) fun k => hN k j

variable {r : ℕ}

/-- The logarithmic derivative of a matrix that is bounded with bounded inverse near infinity,
together with the model term, is `O(1/z)`. -/
private theorem isBigO_mul_gauge {F : ℂ → Matrix (Fin r) (Fin r) ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) {z | ρ < ‖z‖})
    (hC : ∀ z i j, ‖F z i j‖ ≤ C ∧ ‖(F z)⁻¹ i j‖ ≤ C) (B : Matrix (Fin r) (Fin r) ℂ)
    (i j : Fin r) :
    (fun z => z * (derivEntries F z * (F z)⁻¹ + F z * (z⁻¹ • B) * (F z)⁻¹) i j)
      =O[cobounded ℂ] fun _ => (1 : ℂ) := by
  have hF1 : ∀ i j, (fun z => F z i j) =O[cobounded ℂ] fun _ => (1 : ℂ) := fun i j =>
    IsBigO.of_bound C (Eventually.of_forall fun z => by simpa using (hC z i j).1)
  have hF2 : ∀ i j, (fun z => (F z)⁻¹ i j) =O[cobounded ℂ] fun _ => (1 : ℂ) := fun i j =>
    IsBigO.of_bound C (Eventually.of_forall fun z => by simpa using (hC z i j).2)
  have hone : ∀ {f g : ℂ → ℂ}, f =O[cobounded ℂ] (fun _ => (1 : ℂ)) →
      g =O[cobounded ℂ] (fun _ => (1 : ℂ)) → (fun z => f z * g z) =O[cobounded ℂ]
        fun _ => (1 : ℂ) := fun hf hg => by simpa using hf.mul hg
  have hd : ∀ i j, (fun z => z * derivEntries F z i j) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
    intro i j
    refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).mem_of_mem (i := 2 * ρ + 1) trivial]
      with z hz
    have hz' : 2 * ρ + 1 ≤ ‖z‖ := hz
    have hz0 : 0 < ‖z‖ / 2 := by linarith
    have hsub : ∀ w ∈ Metric.closedBall z (‖z‖ / 2), ρ < ‖w‖ := fun w hw => by
      have h1 : ‖w - z‖ ≤ ‖z‖ / 2 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
      have h2 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        have h := norm_sub_le w (w - z)
        rwa [sub_sub_cancel] at h
      linarith
    have hdc : DiffContOnCl ℂ (fun w => F w i j) (Metric.ball z (‖z‖ / 2)) :=
      DifferentiableOn.diffContOnCl fun w hw =>
        ((hF i j).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (hsub w (Metric.closure_ball_subset_closedBall hw)))).differentiableWithinAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hz0 hdc
      (C := C) fun w _ => (hC w i j).1
    rw [norm_one, mul_one, norm_mul]
    change ‖z‖ * ‖deriv (fun w => F w i j) z‖ ≤ 2 * C
    calc ‖z‖ * ‖deriv (fun w => F w i j) z‖ ≤ ‖z‖ * (C / (‖z‖ / 2)) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg z)
      _ = 2 * C := by
          have : ‖z‖ ≠ 0 := by linarith
          field_simp
  have h1 : (fun z => ∑ k, z * derivEntries F z i k * (F z)⁻¹ k j) =O[cobounded ℂ]
      fun _ => (1 : ℂ) := IsBigO.fun_sum fun k _ => hone (hd i k) (hF2 k j)
  have h2 : (fun z => ∑ k, (∑ l, F z i l * B l k) * (F z)⁻¹ k j) =O[cobounded ℂ]
      fun _ => (1 : ℂ) := IsBigO.fun_sum fun k _ => hone (IsBigO.fun_sum fun l _ =>
        hone (hF1 i l) (isBigO_const_const _ one_ne_zero _)) (hF2 k j)
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  rw [Matrix.add_apply, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc z z⁻¹, mul_inv_cancel₀ hz, one_mul, Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => mul_assoc _ _ _) ?_
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_apply]

/-- A matrix with simple poles that a rational gauge makes `O(1/z)` at `∞` is regular singular. -/
theorem exists_regularSingular_matrix (δ : RationalDerivative) {S : Finset ℂ}
    {Ω F : ℂ → Matrix (Fin r) (Fin r) ℂ} {H : Matrix (Fin r) (Fin r) RationalFunctions}
    {B : Matrix (Fin r) (Fin r) ℂ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hΩ : ∀ i j z, z ∉ S → DifferentiableAt ℂ (fun w => Ω w i j) z)
    (hΩS : ∀ a ∈ S, ∃ Θ : ℂ → Matrix (Fin r) (Fin r) ℂ, EntriesAnalyticAt Θ a ∧
      ∀ᶠ z in 𝓝[≠] a, z ∉ S ∧ Ω z = (z - a)⁻¹ • Θ z)
    (hH : IsUnit H.det) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) {z | ρ < ‖z‖})
    (hFC : ∀ z i j, ‖F z i j‖ ≤ C ∧ ‖(F z)⁻¹ i j‖ ≤ C)
    (hrel : ∀ z, ρ < ‖z‖ → Ω z = derivEntries (evaluated H) z * (evaluated H z)⁻¹ +
      evaluated H z * (derivEntries F z * (F z)⁻¹ + F z * (z⁻¹ • B) * (F z)⁻¹) *
        (evaluated H z)⁻¹) :
    ∃ A : Matrix (Fin r) (Fin r) RationalFunctions, PolesWithin S A ∧
      (∀ a, RegularSingularAt δ A a) ∧ RegularSingularAtInfinity δ A ∧
        ∀ z, z ∉ S → evaluated A z = Ω z := by
  let Ω₂ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z =>
    derivEntries F z * (F z)⁻¹ + F z * (z⁻¹ • B) * (F z)⁻¹
  have hΩ₂ : ∀ i j, (fun z => z * Ω₂ z i j) =O[cobounded ℂ] fun _ => (1 : ℂ) :=
    isBigO_mul_gauge hρ hF hFC B
  have hreg : ∀ M : Matrix (Fin r) (Fin r) RationalFunctions,
      ∀ᶠ z in cobounded ℂ, ∀ i j, M i j ∈ finiteLocalRing z := fun M => by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact fun j => eventually_mem_finiteLocalRing (M i j)
  have hlarge : ∀ᶠ z in cobounded ℂ, ρ < ‖z‖ := by
    filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).mem_of_mem (i := ρ + 1) trivial] with z hz
    exact (lt_add_one ρ).trans_le hz
  have hHH : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
  -- near infinity the connection matrix satisfies `Ω H = H' + H Ω₂`
  have hinf : ∀ᶠ z in cobounded ℂ, (evaluated H z)⁻¹ = evaluated H⁻¹ z ∧
      evaluated H⁻¹ z * evaluated H z = 1 ∧
      Ω z = evaluated (H.map δ.derivation) z * evaluated H⁻¹ z +
        evaluated H z * Ω₂ z * evaluated H⁻¹ z := by
    filter_upwards [hreg H, hreg H⁻¹, hlarge] with z h1 h2 h3
    have hone : evaluated H z * evaluated H⁻¹ z = 1 := by
      rw [← evaluated_mul_eq h1 h2, hHH]
      ext i j
      rw [Matrix.one_apply]
      change RatFunc.eval (RingHom.id ℂ) z ((1 : Matrix (Fin r) (Fin r) RationalFunctions) i j) = _
      rw [Matrix.one_apply]
      split_ifs
      · exact RatFunc.eval_one _ _
      · exact RatFunc.eval_zero _ _
    have hinv : (evaluated H z)⁻¹ = evaluated H⁻¹ z := Matrix.inv_eq_right_inv hone
    have hd : derivEntries (evaluated H) z = evaluated (H.map δ.derivation) z := by
      ext i j
      exact (δ.hasDerivAt_eval (h1 i j)).2.deriv
    refine ⟨hinv, mul_eq_one_comm.1 hone, ?_⟩
    rw [hrel z h3, hinv, hd]
  -- polynomial growth, so rationality
  have hgrowth : ∀ i j, PolyGrowth fun z => Ω z i j := by
    intro i j
    have hΩ₂1 : ∀ k l, PolyGrowth fun z => Ω₂ z k l := fun k l => by
      refine PolyGrowth.of_isBigO_one ?_
      have hinv : (fun z : ℂ => z⁻¹) =O[cobounded ℂ] fun _ => (1 : ℂ) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).mem_of_mem (i := 1) trivial] with z hz
        rw [norm_one, mul_one, norm_inv]
        exact inv_le_one_of_one_le₀ hz
      refine (hinv.mul (hΩ₂ k l)).congr' ?_ (Eventually.of_forall fun _ => mul_one _)
      filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hsum := (PolyGrowth.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
      (polyGrowth_eval ((H.map δ.derivation) i k)).mul (polyGrowth_eval (H⁻¹ k j))).add
      (PolyGrowth.sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
        (PolyGrowth.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
          (polyGrowth_eval (H i l)).mul (hΩ₂1 l k)).mul (polyGrowth_eval (H⁻¹ k j)))
    refine hsum.congr ?_
    filter_upwards [hinf] with z hz
    rw [hz.2.2, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [Matrix.mul_apply]
    rfl
  obtain ⟨A, hA, hAe⟩ := exists_rationalMatrix_eq (S := S) (Ω := Ω) hΩ
    (fun i j a ha => by
      obtain ⟨Θ, hΘ, hev⟩ := hΩS a ha
      have h : MeromorphicAt (fun z => (z - a)⁻¹ * Θ z i j) a :=
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul (hΘ i j).meromorphicAt
      refine h.congr ?_
      filter_upwards [hev] with z hz
      rw [hz.2, Matrix.smul_apply, smul_eq_mul]) hgrowth
  have hAmem : ∀ z, z ∉ S → ∀ i j, A i j ∈ finiteLocalRing z := fun z hz i j =>
    mem_finiteLocalRing_iff.2 (hA z hz i j)
  have hXeval : ∀ a z : ℂ, RatFunc.eval (RingHom.id ℂ) z
      (RatFunc.X - RatFunc.C a : RationalFunctions) = z - a := fun a z => by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.eval_algebraMap]
    simp
  refine ⟨A, hA, fun a => regularSingularAt_of_mem δ fun i j => ?_, ?_, hAe⟩
  · by_cases ha : a ∈ S
    · obtain ⟨Θ, hΘ, hev⟩ := hΩS a ha
      refine mem_finiteLocalRing_of_tendsto (c := Θ a i j) ?_
      refine ((hΘ i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hev, self_mem_nhdsWithin] with z hz hza
      have hzz : z - a ≠ 0 := sub_ne_zero.2 hza
      rw [RatFunc.eval_mul _ _ (by simpa using mem_finiteLocalRing_iff.1 (X_sub_C_mem a z))
        (by simpa using mem_finiteLocalRing_iff.1 (hAmem z hz.1 i j)), hXeval]
      have h1 : RatFunc.eval (RingHom.id ℂ) z (A i j) = Ω z i j :=
        congrFun (congrFun (hAe z hz.1) i) j
      rw [h1, hz.2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hzz, one_mul]
    · exact Subring.mul_mem _ (X_sub_C_mem a a) (hAmem a ha i j)
  · -- infinity: `K = H⁻¹ (A H - δ(H))` agrees with `Ω₂`
    let K : Matrix (Fin r) (Fin r) RationalFunctions := H⁻¹ * (A * H - H.map δ.derivation)
    have hK : H * K + H.map δ.derivation = A * H := by
      rw [← mul_assoc, hHH, one_mul, sub_add_cancel]
    refine regularSingularAtInfinity_of_rel δ hH hK fun i j => mem_infinityLocalRing_of_isBigO ?_
    refine (hΩ₂ i j).congr' ?_ EventuallyEq.rfl
    have hS : ∀ᶠ z in cobounded ℂ, z ∉ S := isBounded_def.1 S.finite_toSet.isBounded
    filter_upwards [hinf, hreg H, hreg K, hreg (H.map δ.derivation), hS]
      with z ⟨hinv, hone, hΩz⟩ h1 h2 h3 h4
    have hval : evaluated H z * evaluated K z + evaluated (H.map δ.derivation) z =
        Ω z * evaluated H z := by
      rw [← hAe z h4, ← evaluated_mul_eq (hAmem z h4) h1, ← hK, ← evaluated_mul_eq h1 h2]
      ext k l
      refine (RatFunc.eval_add _ _ ?_ ?_).symm
      · simpa using mem_finiteLocalRing_iff.1 (by
          rw [Matrix.mul_apply]
          exact sum_mem fun m _ => mul_mem (h1 k m) (h2 m l) : (H * K) k l ∈ finiteLocalRing z)
      · simpa using mem_finiteLocalRing_iff.1 (h3 k l)
    have hKz : evaluated K z = Ω₂ z := by
      have h5 : Ω z * evaluated H z =
          evaluated (H.map δ.derivation) z + evaluated H z * Ω₂ z := by
        rw [hΩz, add_mul, mul_assoc, hone, mul_one, mul_assoc, hone, mul_one]
      rw [h5, add_comm] at hval
      have h6 := congrArg (evaluated H⁻¹ z * ·) (add_left_cancel hval)
      simpa only [← mul_assoc, hone, one_mul] using h6
    have hXe : RatFunc.eval (RingHom.id ℂ) z (RatFunc.X : RationalFunctions) = z := by simp
    rw [RatFunc.eval_mul _ _ (by simp) (by simpa using mem_finiteLocalRing_iff.1 (h2 i j)), hXe]
    exact congrArg (z * ·) (congrFun (congrFun hKz i) j).symm

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
