/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension
public import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper
public import MathlibExt.Topology.Sheaves.ExactNearCompact

import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.RingTheory.Ideal.IntegralKrullDim

/-!
# Cohomological dimension of closed algebraic subsets on complex points

Let `y : Y ⟶ Spec ℂ` be a separated scheme of finite type over `ℂ` and `T` a closed subset of `Y` of
Krull dimension at most `n` whose complex points form a compact set in the analytic topology.

## Main results

* `exactNear_setOf_schemePoint_mem`: a complex of flasque sheaves of modules on the complex points
  of `Y` that is exact in all degrees greater than `e` is exact near the complex points of `T` in
  all degrees greater than `e + 2 * n`.
-/

public section

open CategoryTheory Filter Topology TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.Topology.Sheaves

namespace MathlibExt.AlgebraicGeometry.ComplexAnalytification

open ComplexPoints

section NoetherCoordinates

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}

/-- Every regular function `g` on `U` is integral over the regular functions `a i` at the complex
points of `S`: there is a monic polynomial, whose coefficients are complex polynomials in `m`
variables, that vanishes at the value of `g` once the variables are given the values of the `a i`,
at all points of `S` in `U` simultaneously. -/
private def IntegralOver {U : Y.Opens} {m : ℕ} (a : Fin m → Γ(Y, U)) (S : Set (ComplexPoints y)) :
    Prop :=
  ∀ g : Γ(Y, U), ∃ q : Polynomial (MvPolynomial (Fin m) ℂ), q.Monic ∧
    ∀ p ∈ S, ∀ hp : p.Mem U,
      (q.map (MvPolynomial.eval fun i ↦ eval (a i) p hp)).IsRoot (eval g p hp)

private theorem finiteType_constHom [LocallyOfFiniteType y] {U : Y.Opens} (hU : IsAffineOpen U) :
    (constHom (y := y) U).FiniteType := by
  have h := y.finiteType_appLE (isAffineOpen_top (Spec (.of ℂ))) hU (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)

/-- **Noether coordinates.** Let `T` be a closed set of Krull dimension at most `n` that meets an
affine open set `U`. There are `m ≤ n` regular functions on `U` over which every regular function on
`U` is integral at the complex points of `T`. -/
private theorem exists_integralOver [LocallyOfFiniteType y] {U : Y.Opens} (hU : IsAffineOpen U)
    {T : Set Y} (hT : IsClosed T) {n : ℕ} (hn : topologicalKrullDim T ≤ n)
    (hne : (T ∩ U).Nonempty) :
    ∃ (m : ℕ) (_ : m ≤ n) (a : Fin m → Γ(Y, U)),
      IntegralOver a {p : ComplexPoints y | p.schemePoint ∈ T} := by
  let := (constHom (y := y) U).toAlgebra
  have hft : Algebra.FiniteType ℂ Γ(Y, U) := finiteType_constHom hU
  -- the ideal of functions vanishing on `T`
  let Z : Set (PrimeSpectrum Γ(Y, U)) := hU.fromSpec ⁻¹' T
  have hZ : IsClosed Z := hT.preimage hU.fromSpec.continuous
  let J := PrimeSpectrum.vanishingIdeal Z
  have hJZ : PrimeSpectrum.zeroLocus (J : Set Γ(Y, U)) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  have hZne : Z.Nonempty := by
    obtain ⟨t, htT, htU⟩ := hne
    rw [← hU.range_fromSpec] at htU
    obtain ⟨z, rfl⟩ := htU
    exact ⟨z, htT⟩
  have : Nontrivial (Γ(Y, U) ⧸ J) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun hJ ↦ ?_
    rw [hJ] at hJZ
    rw [← hJZ, Submodule.top_coe, PrimeSpectrum.zeroLocus_univ] at hZne
    exact Set.not_nonempty_empty hZne
  -- its quotient ring has dimension at most `n`
  have hmem (z : PrimeSpectrum (Γ(Y, U) ⧸ J)) :
      hU.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk J) z) ∈ T := by
    have h : PrimeSpectrum.comap (Ideal.Quotient.mk J) z ∈
        PrimeSpectrum.zeroLocus (J : Set Γ(Y, U)) := by
      intro g hg
      change Ideal.Quotient.mk J g ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg]
      exact z.asIdeal.zero_mem
    rw [hJZ] at h
    exact h
  have hdim : ringKrullDim (Γ(Y, U) ⧸ J) ≤ n := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hφ : IsInducing fun z ↦ (⟨_, hmem z⟩ : T) := by
      rw [← IsInducing.subtypeVal.of_comp_iff]
      exact hU.fromSpec.isOpenEmbedding.isInducing.comp
        (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
          Ideal.Quotient.mk_surjective).isInducing
    exact hφ.topologicalKrullDim_le.trans hn
  -- Noether normalization of the quotient
  obtain ⟨m, ν, hν, hνi⟩ := exists_integral_inj_algHom_of_fg ℂ (Γ(Y, U) ⧸ J)
  have hm : m ≤ n := by
    let := ν.toRingHom.toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) (Γ(Y, U) ⧸ J) := ⟨hνi⟩
    have h := ringKrullDim_ge_of_integral_of_injective (A := MvPolynomial (Fin m) ℂ)
      (B := Γ(Y, U) ⧸ J) hν
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact_mod_cast h.trans hdim
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (I := J) (ν (MvPolynomial.X i))
  refine ⟨m, hm, a, fun g ↦ ?_⟩
  obtain ⟨q, hq, hq0⟩ := hνi (Ideal.Quotient.mk J g)
  refine ⟨q, hq, fun p hpT hp ↦ ?_⟩
  -- evaluation at a complex point over `T` factors through the quotient
  have hker : ∀ f ∈ J, evalHom p hp f = 0 := by
    intro f hf
    by_contra h0
    have h₁ : p.schemePoint ∈ Y.basicOpen f :=
      (schemePoint_mem_iff p _).mpr ((mem_basicOpen_iff f hp).mpr h0)
    have h₂ : p.schemePoint ∈ (U : Set Y) := (schemePoint_mem_iff p U).mpr hp
    rw [← hU.range_fromSpec] at h₂
    obtain ⟨z, hz⟩ := h₂
    have hzT : z ∈ Z := by
      change hU.fromSpec z ∈ T
      rw [hz]
      exact hpT
    rw [← hz] at h₁
    have h₃ : z ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen f := h₁
    rw [hU.fromSpec_preimage_basicOpen] at h₃
    exact h₃ ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hf z hzT)
  have hlift : (Ideal.Quotient.lift J (evalHom p hp) hker).comp (ν : _ →+* _) =
      MvPolynomial.eval fun i ↦ eval (a i) p hp := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · have h₁ : ν (MvPolynomial.C c) = Ideal.Quotient.mk J (constHom (y := y) U c) :=
        ν.commutes c
      change Ideal.Quotient.lift J (evalHom p hp) hker (ν (MvPolynomial.C c)) = _
      rw [h₁, Ideal.Quotient.lift_mk, evalHom_apply, eval_constHom, MvPolynomial.eval_C]
    · change Ideal.Quotient.lift J (evalHom p hp) hker (ν (MvPolynomial.X i)) = _
      rw [← ha i, Ideal.Quotient.lift_mk, evalHom_apply, MvPolynomial.eval_X]
  have h := congrArg (Ideal.Quotient.lift J (evalHom p hp) hker) hq0
  rw [Polynomial.hom_eval₂, map_zero] at h
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← hlift]
  exact h

private theorem IntegralOver.mono {U : Y.Opens} {m : ℕ} {a : Fin m → Γ(Y, U)}
    {S S' : Set (ComplexPoints y)} (h : IntegralOver a S) (hS : S' ⊆ S) : IntegralOver a S' :=
  fun g ↦
    let ⟨q, hq, hq0⟩ := h g
    ⟨q, hq, fun p hp ↦ hq0 p (hS hp)⟩

/-- If every regular function on an affine open set `U` is integral over the functions `a i` at the
points of `S`, then the joint level sets of the `a i` on the points of `S` in `U` are finite. -/
private theorem IntegralOver.finite_level [LocallyOfFiniteType y] {U : Y.Opens}
    (hU : IsAffineOpen U) {m : ℕ} {a : Fin m → Γ(Y, U)} {S : Set (ComplexPoints y)}
    (h : IntegralOver a S) (c : Fin m → ℂ) :
    {p ∈ S | ∃ hp : p.Mem U, ∀ i, eval (a i) p hp = c i}.Finite := by
  let := (constHom (y := y) U).toAlgebra
  have hft : Algebra.FiniteType ℂ Γ(Y, U) := finiteType_constHom hU
  obtain ⟨G, hG⟩ := hft.out
  choose q hq hq0 using h
  have hF : (Set.pi Set.univ fun g : G ↦
      {z : ℂ | ((q g).map (MvPolynomial.eval c)).IsRoot z}).Finite :=
    Set.Finite.pi fun g ↦ Polynomial.finite_setOfPred_isRoot ((hq g).map _).ne_zero
  refine Set.Finite.of_finite_image (f := fun p (g : G) ↦ evalExtend U (g : Γ(Y, U)) p)
    (hF.subset ?_) ?_
  · rintro _ ⟨p, ⟨hpS, hpU, hpc⟩, rfl⟩ g -
    have h₁ := hq0 g p hpS hpU
    rw [show (fun i ↦ eval (a i) p hpU) = c from funext hpc] at h₁
    change ((q g).map (MvPolynomial.eval c)).IsRoot (evalExtend U (g : Γ(Y, U)) p)
    rwa [evalExtend_of_mem _ hpU]
  · rintro p ⟨-, hpU, -⟩ p' ⟨-, hpU', -⟩ heq
    refine eq_of_forall_eval_eq hU hpU hpU' ?_
    let φ : Γ(Y, U) →ₐ[ℂ] ℂ :=
      { evalHom p hpU with commutes' := fun c ↦ eval_constHom c p hpU }
    let φ' : Γ(Y, U) →ₐ[ℂ] ℂ :=
      { evalHom p' hpU' with commutes' := fun c ↦ eval_constHom c p' hpU' }
    have hφ : φ = φ' := AlgHom.ext_of_adjoin_eq_top hG fun g hg ↦ by
      have h₁ := congrFun heq ⟨g, hg⟩
      simp only [evalExtend_of_mem _ hpU, evalExtend_of_mem _ hpU'] at h₁
      exact h₁
    exact fun g ↦ DFunLike.congr_fun hφ g

/-- If every regular function on `U` is integral over the functions `a i` at the points of `S`, and
the `a i` are bounded on the points of `S` in `U`, then so is every regular function on `U`. -/
private theorem IntegralOver.exists_bound {U : Y.Opens} {m : ℕ} {a : Fin m → Γ(Y, U)}
    {S : Set (ComplexPoints y)} (h : IntegralOver a S) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ S, ∀ hp : p.Mem U, ∀ i, ‖eval (a i) p hp‖ ≤ R) (g : Γ(Y, U)) :
    ∃ B : ℝ, ∀ p ∈ S, ∀ hp : p.Mem U, ‖eval g p hp‖ ≤ B := by
  obtain ⟨q, hq, hq0⟩ := h g
  -- the coefficients of the equation are bounded
  have hb (l : ℕ) : ∃ B : NNReal, ∀ v ∈ Metric.closedBall (0 : Fin m → ℂ) R,
      ‖MvPolynomial.eval v (q.coeff l)‖₊ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin m → ℂ) R).exists_bound_of_continuousOn
      (MvPolynomial.continuous_eval (q.coeff l)).continuousOn
    exact ⟨B.toNNReal, fun v hv ↦ (hB v hv).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hb
  refine ⟨((∑ l ∈ Finset.range q.natDegree, B l + 1 : NNReal) : ℝ), fun p hpS hp ↦ ?_⟩
  have hv : (fun i ↦ eval (a i) p hp) ∈ Metric.closedBall (0 : Fin m → ℂ) R := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    exact hR p hpS hp
  have hmonic := hq.map (MvPolynomial.eval fun i ↦ eval (a i) p hp)
  have h₁ := (hq0 p hpS hp).norm_lt_cauchyBound hmonic.ne_zero
  rw [Polynomial.cauchyBound, hmonic.leadingCoeff, nnNorm_one, div_one, hq.natDegree_map] at h₁
  refine NNReal.coe_le_coe.mpr (h₁.le.trans (add_le_add_left (Finset.sup_le fun l hl ↦ ?_) 1))
  refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered hl)
  rw [Polynomial.coeff_map]
  exact hB l _ hv

end NoetherCoordinates

section RealCoordinates

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {U : Y.Opens} {m : ℕ}

/-- The real part, for `b = (i, false)`, or the imaginary part, for `b = (i, true)`, of the value of
the regular function `a i` at a complex point, extended by zero. -/
private noncomputable def coord (a : Fin m → Γ(Y, U)) (b : Fin m × Bool) (p : ComplexPoints y) :
    ℝ :=
  cond b.2 (evalExtend U (a b.1) p).im (evalExtend U (a b.1) p).re

private theorem continuousOn_coord (a : Fin m → Γ(Y, U)) (b : Fin m × Bool) :
    ContinuousOn (coord (y := y) a b) {p | p.Mem U} := by
  obtain ⟨i, _ | _⟩ := b
  · exact Complex.continuous_re.comp_continuousOn (continuousOn_evalExtend U (a i))
  · exact Complex.continuous_im.comp_continuousOn (continuousOn_evalExtend U (a i))

/-- The `2 * m` real coordinates have finite joint level sets. -/
private theorem IntegralOver.finite_coord [LocallyOfFiniteType y] (hU : IsAffineOpen U)
    {a : Fin m → Γ(Y, U)} {S : Set (ComplexPoints y)} (h : IntegralOver a S)
    (c : Fin m × Bool → ℝ) : {p ∈ S | p.Mem U ∧ ∀ b, coord a b p = c b}.Finite := by
  refine (h.finite_level hU fun i ↦ ⟨c (i, false), c (i, true)⟩).subset ?_
  rintro p ⟨hpS, hpU, hp⟩
  refine ⟨hpS, hpU, fun i ↦ ?_⟩
  rw [← evalExtend_of_mem _ hpU]
  exact Complex.ext (hp (i, false)) (hp (i, true))

/-- On the set where the sum of the squares of the real coordinates is `R`, any `2 * m - 1` of them
have finite joint level sets. -/
private theorem IntegralOver.finite_coord_sphere [LocallyOfFiniteType y] (hU : IsAffineOpen U)
    {a : Fin m → Γ(Y, U)} {S : Set (ComplexPoints y)} (h : IntegralOver a S) (R : ℝ)
    (b₀ : Fin m × Bool) (c : Fin m × Bool → ℝ) :
    {p ∈ S | (p.Mem U ∧ ∑ b, coord a b p ^ 2 = R) ∧ ∀ b ≠ b₀, coord a b p = c b}.Finite := by
  classical
  -- the missing coordinate is determined up to sign
  let D : ℝ := R - ∑ b ∈ Finset.univ.erase b₀, c b ^ 2
  refine ((h.finite_coord hU (Function.update c b₀ √D)).union
    (h.finite_coord hU (Function.update c b₀ (-√D)))).subset ?_
  rintro p ⟨hpS, ⟨hpU, hpR⟩, hp⟩
  have hsum : coord a b₀ p ^ 2 = D := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)] at hpR
    rw [Finset.sum_congr rfl fun b hb ↦ by rw [hp b (Finset.ne_of_mem_erase hb)]] at hpR
    linarith
  have hupd (r : ℝ) (hr : coord a b₀ p = r) (b : Fin m × Bool) :
      coord a b p = Function.update c b₀ r b := by
    rcases eq_or_ne b b₀ with rfl | hb
    · rw [Function.update_self, hr]
    · rw [Function.update_of_ne hb, hp b hb]
  have hD : √D = |coord a b₀ p| := by rw [← hsum, Real.sqrt_sq_eq_abs]
  rcases abs_choice (coord a b₀ p) with hr | hr
  · exact Or.inl ⟨hpS, hpU, hupd _ (by rw [hD, hr])⟩
  · exact Or.inr ⟨hpS, hpU, hupd _ (by rw [hD, hr, neg_neg])⟩

end RealCoordinates

section Dimension

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)} {k : Type} [Ring k]

/-- **Cohomological dimension of closed algebraic subsets.** Let `Y` be a separated scheme of finite
type over `ℂ` and `I` a complex of flasque sheaves of `k`-modules on its complex points, with the
analytic topology, that is exact in all degrees greater than `e`. Let `T` be a closed subset of `Y`
of Krull dimension at most `n` whose complex points form a compact set. Then `I` is exact near this
set in all degrees `j` greater than `e + 2 * n`. -/
theorem exactNear_setOf_schemePoint_mem [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of (ComplexPoints y))) ℤ)
    (hI : ∀ i, (I.X i).IsFlasque) {e : ℤ} (hex : ∀ i, e < i → I.ExactAt i) {n : ℕ}
    (T : Closeds Y) (hT : topologicalKrullDim T ≤ n)
    (hc : IsCompact {p : ComplexPoints y | p.schemePoint ∈ T}) {i j l : ℤ} (hij : i + 1 = j)
    (hjl : j + 1 = l) (hj : e + 2 * n < j) :
    ExactNear (I.d i j) (I.d j l) {p : ComplexPoints y | p.schemePoint ∈ T} := by
  have : T2Space (ComplexPoints y) := ComplexPoints.t2Space y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsNoetherian Y := {}
  -- Noetherian induction on `T`: remove an affine open subset, on which Noether coordinates give
  -- `2 * m` real functions with finite joint level sets, for some `m ≤ n`
  induction T using WellFoundedLT.induction with
  | _ T ih =>
  rcases (T : Set Y).eq_empty_or_nonempty with hT0 | ⟨t, ht⟩
  · have h0 : {p : ComplexPoints y | p.schemePoint ∈ T} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      have hp' : p.schemePoint ∈ (T : Set Y) := hp
      rw [hT0] at hp'
      exact hp'
    rw [h0]
    exact exactNear_empty _ _
  -- remove an affine open set that meets `T`
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := (⊤ : Y.Opens)) trivial
  let T' : Closeds Y := ⟨(T : Set Y) ∩ (U : Set Y)ᶜ, T.isClosed.inter U.isOpen.isClosed_compl⟩
  have hlt : T' < T := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ ?_
    have ht' : t ∈ (T' : Set Y) := by rw [he]; exact ht
    exact ht'.2 htU
  have hclosed (F : Closeds Y) : IsClosed {p : ComplexPoints y | p.schemePoint ∈ F} := by
    have h := (isOpen_setOf_mem (y := y) ⟨(F : Set Y)ᶜ, F.isClosed.isOpen_compl⟩).isClosed_compl
    convert h using 1
    ext p
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← schemePoint_mem_iff]
    exact not_not.symm
  have h' := ih T' hlt
    ((IsEmbedding.inclusion hlt.le).isInducing.topologicalKrullDim_le.trans hT)
    (hc.of_isClosed_subset (hclosed T') fun p hp ↦ hp.1)
  -- Noether coordinates on `T ∩ U`, and the sum of the squares of their real coordinates
  obtain ⟨m, hm, a, ha⟩ := exists_integralOver (y := y) hU T.isClosed hT ⟨t, ht, htU⟩
  obtain ⟨N, hN⟩ : ∃ N : ComplexPoints y → ℝ, ∀ p, N p = ∑ b, coord a b p ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hNc : ContinuousOn N {p | p.Mem U} :=
    (continuousOn_finsetSum _ fun b _ ↦ (continuousOn_coord a b).pow 2).congr fun p _ ↦ hN p
  have hopen {r : Set ℝ} (hr : IsOpen r) : IsOpen {p | p.Mem U ∧ N p ∈ r} :=
    hNc.isOpen_inter_preimage (isOpen_setOf_mem U) hr
  refine exactNear_iff.mpr fun O hO z hz ↦ ?_
  obtain ⟨V, hV, -, hzV⟩ :=
    (exactNear_iff.mp h' O (fun p hp ↦ hO hp.1) z hz).exists_open
  -- the points outside the neighbourhood `V` of the removed part have bounded coordinates
  have hVU (p : ComplexPoints y) (hpT : p.schemePoint ∈ T) (hpV : p ∉ V) : p.Mem U := by
    by_contra hpU
    exact hpV (hV ⟨hpT, fun h ↦ hpU ((schemePoint_mem_iff p U).mp h)⟩)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧
      ∀ p : ComplexPoints y, p.schemePoint ∈ T → p ∉ V → N p < R := by
    obtain ⟨B, hB⟩ := (hc.diff V.isOpen).bddAbove_image (hNc.mono fun p hp ↦ hVU p hp.1 hp.2)
    refine ⟨max B 0 + 1, by positivity, fun p hpT hpV ↦ ?_⟩
    exact ((hB ⟨p, ⟨hpT, hpV⟩, rfl⟩).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  -- cut the complex points of `T` along the sphere where the sum of the squares is `R`
  let K₁ : Set (ComplexPoints y) := {p | p.schemePoint ∈ T ∧ p.Mem U ∧ N p ≤ R}
  let K₂ : Set (ComplexPoints y) := {p | p.schemePoint ∈ T ∧ ¬ (p.Mem U ∧ N p < R)}
  have hK₁ : IsCompact K₁ := by
    have hcl : IsClosed ({p : ComplexPoints y | p.schemePoint ∈ T} ∩
        {p | p.Mem U ∧ N p ∈ Set.Ioi R}ᶜ) :=
      (hclosed T).inter (hopen isOpen_Ioi).isClosed_compl
    have hb := (ha.mono Set.inter_subset_left).exists_bound (S := {p : ComplexPoints y |
      p.schemePoint ∈ T} ∩ {p | p.Mem U ∧ N p ∈ Set.Ioi R}ᶜ) (Real.sqrt_nonneg R)
      fun p hp hpU i ↦ by
        refine Real.le_sqrt_of_sq_le ?_
        have h₁ : N p ≤ R := not_lt.mp fun h ↦ hp.2 ⟨hpU, h⟩
        rw [hN] at h₁
        refine le_trans ?_ h₁
        rw [Fintype.sum_prod_type, ← evalExtend_of_mem _ hpU, Complex.sq_norm, Complex.normSq_apply]
        refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ b, coord a (i, b) p ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i))
        rw [Fintype.sum_bool, add_comm, sq, sq]
        rfl
    convert isCompact_inter_setOf_mem hU hcl hb using 1
    ext p
    constructor
    · rintro ⟨hpT, hpU, hpR⟩
      exact ⟨⟨hpT, fun h ↦ hpR.not_gt h.2⟩, hpU⟩
    · rintro ⟨hp, hpU⟩
      exact ⟨hp.1, hpU, not_lt.mp fun h ↦ hp.2 ⟨hpU, h⟩⟩
  have hK₂ : IsCompact K₂ := hc.inter_right (hopen isOpen_Iio).isClosed_compl
  have hunion : {p : ComplexPoints y | p.schemePoint ∈ T} = K₁ ∪ K₂ := by
    ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim (·.1) (·.1)⟩
    by_cases h : p.Mem U ∧ N p < R
    · exact Or.inl ⟨hp, h.1, h.2.le⟩
    · exact Or.inr ⟨hp, h⟩
  have := hI (i - 1)
  rw [hunion]
  refine LiftsNear.union (I.d_comp_d (i - 1) i j) hK₁ hK₂ ?_ (hzV.mono fun p hp ↦ ?_) ?_
  · refine exactNear_iff.mp (exactNear_of_finite_fibres I hI hex Finset.univ (coord a) hK₁
      (fun b _ ↦ (continuousOn_coord a b).mono fun p hp ↦ hp.2.1) (fun c ↦ ?_) hij hjl ?_) O
      (fun p hp ↦ hO hp.1) z hz
    · exact (ha.finite_coord hU c).subset fun p hp ↦
        ⟨hp.1.1, hp.1.2.1, fun b ↦ hp.2 b (Finset.mem_univ b)⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      omega
  · by_contra hpV
    exact hp.2 ⟨hVU p hp.1 hpV, hR p hp.1 hpV⟩
  · rcases isEmpty_or_nonempty (Fin m × Bool) with hempty | ⟨⟨b₀⟩⟩
    · have h0 : K₁ ∩ K₂ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp ↦ hp.2.2 ⟨hp.1.2.1, ?_⟩
        rw [hN]
        simpa using hR0
      rw [h0]
      exact exactNear_empty _ _
    · have hm0 : 0 < m := b₀.1.pos
      refine exactNear_of_finite_fibres I hI hex (Finset.univ.erase b₀) (coord a) (hK₁.inter hK₂)
        (fun b _ ↦ (continuousOn_coord a b).mono fun p hp ↦ hp.1.2.1) (fun c ↦ ?_)
        (by omega) hij ?_
      · refine (ha.finite_coord_sphere hU R b₀ c).subset fun p hp ↦
          ⟨hp.1.1.1, ⟨hp.1.1.2.1, ?_⟩, fun b hb ↦
            hp.2 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)⟩
        have h₁ : N p = R := le_antisymm hp.1.1.2.2
          (not_lt.mp fun h ↦ hp.1.2.2 ⟨hp.1.1.2.1, h⟩)
        rwa [hN] at h₁
      · rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool]
        omega

end Dimension

end MathlibExt.AlgebraicGeometry.ComplexAnalytification
