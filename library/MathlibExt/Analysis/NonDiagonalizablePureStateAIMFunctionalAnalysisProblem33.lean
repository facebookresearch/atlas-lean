/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import MathlibExt.Analysis.StatesOnEll2

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.InnerProductSpace.MaxProductOverlaps

/-!
# A non-diagonalizable pure state on the bounded operators of ℓ²

`everyPureStateDiagonalizable_refuted` refutes Anderson's conjecture by constructing a pure
state on `B(ℓ²)`. For each Hilbert basis there is a projection whose diagonal entries have
real part at most `15 / 16`. Every finite family of these projections shares a unit fixed vector.
Compactness and extremality then give a pure state whose value on each projection has real part one.

The finite blocks use unit vectors supported on graphs of low-degree polynomials over prime
fields. The root bound controls their pairwise overlaps.

The definitions `Ell2` and `IsState` follow the Kadison-Singer entry in Oberwolfach Reports
17/2011. Earlier refutations used additional set-theoretic axioms: the Continuum Hypothesis
(Akemann-Weaver) and Martin's Axiom (Farah-Weaver).


## Attribution
Source: AimPL: Set theory and C* algebras, Problem 5.3, http://aimpl.org/settheorycstar/5/.
UnsolvedMath record UM-20001474 (`AIM-FUNCTIONAL_ANALYSIS-0033`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33Wanted

open MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted (Ell2 IsState)

/-- A pure state on `B(ℓ²)`: a state that is not a proper convex combination of two other states. -/
def IsPureState (φ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ) : Prop :=
  IsState φ ∧ ∀ ψ₁ ψ₂ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsState ψ₁ → IsState ψ₂ →
    ∀ t : ℝ, 0 < t → t < 1 → φ = (t : ℂ) • ψ₁ + ((1 - t : ℝ) : ℂ) • ψ₂ → ψ₁ = φ

/-- A state `φ` on `B(ℓ²)` is diagonalizable: `φ(T) = lim_{k → U} ⟨T eₖ, eₖ⟩` for some orthonormal
basis `(eₖ)` of `ℓ²` and some ultrafilter `U` on `ℕ` (Mathlib's inner product is conjugate-linear
in the first argument, so `⟨T eₖ, eₖ⟩` is `inner ℂ (e k) (T (e k))`). -/
def IsDiagonalizable (φ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (e : HilbertBasis ℕ ℂ Ell2) (U : Ultrafilter ℕ), ∀ T : Ell2 →L[ℂ] Ell2,
    Filter.Tendsto (fun k => inner ℂ (e k) (T (e k))) (U : Filter ℕ) (nhds (φ T))

/-- Anderson's conjecture, the statement whose consistency with ZFC AimPL Problem 5.3 (Set theory
and C* algebras) asks about: every pure state on `B(ℓ²)` is diagonalizable. -/
def everyPureStateDiagonalizable : Prop :=
  ∀ φ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsPureState φ → IsDiagonalizable φ

noncomputable section

open Set Filter
open scoped ComplexOrder InnerProductSpace Topology

local notation "Op" => Ell2 →L[ℂ] Ell2
private abbrev Functional := Op →ₗ[ℂ] ℂ

private def stateSpace : Set (Op → ℂ) :=
  range ((↑) : Functional → Op → ℂ) ∩
    ({f | f 1 = 1} ∩ ⋂ T : Op, {f | 0 ≤ f (star T * T)})

private lemma mem_stateSpace {f : Op → ℂ} :
    f ∈ stateSpace ↔ ∃ ψ : Functional, IsState ψ ∧ ⇑ψ = f := by
  constructor
  · rintro ⟨⟨ψ, rfl⟩, h, h'⟩
    exact ⟨ψ, ⟨h, mem_iInter.mp h'⟩, rfl⟩
  · rintro ⟨ψ, h, rfl⟩
    exact ⟨⟨ψ, rfl⟩, h.1, mem_iInter.mpr h.2⟩

private lemma contractive_of_state {A : Type} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₗ[ℂ] ℂ) (h₁ : f 1 = 1)
    (hpos : ∀ a, 0 ≤ f (star a * a)) (a : A) : ‖f a‖ ≤ ‖a‖ := by
  let g : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ f fun b hb => by
    obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
    exact hpos c
  let l : A →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass g
  have hn : (‖l.toContinuousLinearMap‖ : ℂ) = 1 := l.ofReal_opNorm_eq_map_one.trans h₁
  have h : ‖l.toContinuousLinearMap‖ = 1 := by exact_mod_cast hn
  change ‖l.toContinuousLinearMap a‖ ≤ ‖a‖
  simpa only [h, one_mul] using l.toContinuousLinearMap.le_opNorm a

private lemma compact_stateSpace : IsCompact stateSpace := by
  apply (isCompact_univ_pi fun T : Op => isCompact_closedBall (0 : ℂ) ‖T‖).of_isClosed_subset
  · refine (LinearMap.isClosed_range_coe Op ℂ (RingHom.id ℂ)).inter ?_
    exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_iInter fun T => isClosed_le continuous_const (continuous_apply (star T * T)))
  · intro f hf T _
    obtain ⟨ψ, hψ, rfl⟩ := mem_stateSpace.mp hf
    exact mem_closedBall_zero_iff.mpr (contractive_of_state ψ hψ.1 hψ.2 T)

private def vectorState (x : Ell2) : Functional where
  toFun T := inner ℂ x (T x)
  map_add' _ _ := inner_add_right ..
  map_smul' _ _ := inner_smul_right ..

private lemma vectorState_isState {x : Ell2} (hx : ‖x‖ = 1) : IsState (vectorState x) := by
  constructor
  · change inner ℂ x x = 1
    simp [inner_self_eq_norm_sq_to_K, hx]
  · intro T
    change 0 ≤ inner ℂ x (T.adjoint (T x))
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    positivity

/-- Saturating a contraction is a closed face condition on states. -/
private lemma pureState_of_common_fixed_vectors {ι : Type} (P : ι → Op)
    (hP : ∀ i, ‖P i‖ ≤ 1)
    (hfix : ∀ s : Finset ι, ∃ x : Ell2, ‖x‖ = 1 ∧ ∀ i ∈ s, P i x = x) :
    ∃ φ : Functional, IsPureState φ ∧ ∀ i, (φ (P i)).re = 1 := by
  let F (i : ι) : Set (Op → ℂ) := {f | (f (P i)).re = 1}
  have hc (i) : IsClosed (F i) :=
    isClosed_eq (Complex.continuous_re.comp (continuous_apply (P i))) continuous_const
  let K := stateSpace ∩ ⋂ i, F i
  have hK : IsCompact K := compact_stateSpace.inter_right (isClosed_iInter hc)
  have hn : K.Nonempty := by
    apply compact_stateSpace.inter_iInter_nonempty F hc
    intro s
    obtain ⟨x, hx, h⟩ := hfix s
    refine ⟨vectorState x, mem_stateSpace.mpr ⟨_, vectorState_isState hx, rfl⟩, ?_⟩
    refine mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_
    change (inner ℂ x (P i x)).re = 1
    rw [h i hi, inner_self_eq_norm_sq_to_K, hx]
    norm_num
  obtain ⟨f, hf⟩ := hK.extremePoints_nonempty hn
  obtain ⟨hfK, hext⟩ := mem_extremePoints_iff_left.mp hf
  obtain ⟨φ, hφ, rfl⟩ := mem_stateSpace.mp hfK.1
  have hφP (i) : (φ (P i)).re = 1 := mem_iInter.mp hfK.2 i
  refine ⟨φ, ⟨hφ, ?_⟩, hφP⟩
  intro ψ χ hψ hχ t ht ht' he
  have hcomb (T : Op) := LinearMap.congr_fun he T
  have hseg : ⇑φ ∈ openSegment ℝ (⇑ψ) (⇑χ) := by
    refine ⟨t, 1 - t, ht, sub_pos.mpr ht', by ring, ?_⟩
    ext T
    exact (hcomb T).symm
  have hbound {θ : Functional} (hθ : IsState θ) (i) : (θ (P i)).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((contractive_of_state θ hθ.1 hθ.2 _).trans (hP i))
  have hface (i) : (ψ (P i)).re = 1 ∧ (χ (P i)).re = 1 := by
    have h := congrArg Complex.re (hcomb (P i))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hφP] at h
    constructor
    · nlinarith only [h, hbound hψ i, mul_nonneg (sub_nonneg.mpr ht'.le)
        (sub_nonneg.mpr (hbound hχ i)), ht]
    · nlinarith only [h, hbound hχ i, mul_nonneg ht.le (sub_nonneg.mpr (hbound hψ i)), ht']
  apply DFunLike.coe_injective
  exact hext _ ⟨mem_stateSpace.mpr ⟨_, hψ, rfl⟩, mem_iInter.mpr fun i => (hface i).1⟩
    _ ⟨mem_stateSpace.mpr ⟨_, hχ, rfl⟩, mem_iInter.mpr fun i => (hface i).2⟩ hseg

private abbrev Vec (D : Type) := EuclideanSpace ℂ D

private def graphVector {D : Type} [Fintype D] [DecidableEq D] (f : D → D) : Vec (D × D) :=
  WithLp.toLp 2 fun xy => if xy.2 = f xy.1 then 1 else 0

private lemma graph_inner {D : Type} [Fintype D] [DecidableEq D] (f g : D → D) :
    inner ℂ (graphVector f) (graphVector g) =
      ((Finset.univ.filter fun x => f x = g x).card : ℂ) := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have he (x : D) : (∑ y : D, inner ℂ (graphVector f (x, y)) (graphVector g (x, y))) =
      if f x = g x then 1 else 0 := by
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : f x = g x <;> simp [graphVector, h]
    · intro y _ hy
      simp [graphVector, hy]
    · simp
  simp_rw [he]
  simp

private lemma graph_norm {D : Type} [Fintype D] [DecidableEq D] (f : D → D) :
    ‖graphVector f‖ ^ 2 = Fintype.card D := by
  have h := congrArg Complex.re (graph_inner f f)
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

private def direction {D : Type} [Fintype D] [DecidableEq D] (f : D → D) : Vec (D × D) :=
  ((‖graphVector f‖⁻¹ : ℝ) : ℂ) • graphVector f

private lemma direction_unit {D : Type} [Fintype D] [Nonempty D] [DecidableEq D] (f : D → D) :
    ‖direction f‖ = 1 := by
  have h : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : ‖graphVector f‖ ≠ 0 := by nlinarith [graph_norm f]
  simp [direction, norm_smul, hn]

private lemma direction_overlap {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    (f g : D → D) :
    ‖inner ℂ (direction f) (direction g)‖ =
      (Finset.univ.filter fun x => f x = g x).card / (Fintype.card D : ℝ) := by
  have he : ‖graphVector f‖ = ‖graphVector g‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((graph_norm f).trans (graph_norm g).symm)
  unfold direction
  rw [inner_smul_left, inner_smul_right, graph_inner, norm_mul, norm_mul, he]
  simp only [RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    Complex.norm_natCast]
  rw [div_eq_mul_inv, ← graph_norm g, sq, mul_inv]
  ring

private lemma small_agreement {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {u v : Fin n → ZMod p} (hne : u ≠ v) :
    (Finset.univ.filter fun x => (Polynomial.ofFn n u).eval x =
      (Polynomial.ofFn n v).eval x).card < n := by
  classical
  let d := Polynomial.ofFn n (u - v)
  have hd : d ≠ 0 := fun h => hne (sub_eq_zero.mp
    (Polynomial.injective_ofFn n (h.trans (map_zero _).symm)))
  refine (Polynomial.card_le_degree_of_subset_roots (p := d) ?_).trans_lt
    (Polynomial.ofFn_natDegree_lt hn _)
  intro x hx
  apply (Polynomial.mem_roots hd).mpr
  simpa [d, map_sub, Polynomial.eval_sub] using sub_eq_zero.mpr (Finset.mem_filter.mp hx).2

/-- Distinct low-degree polynomials give unit vectors with small pairwise inner products. -/
private lemma many_directions (r b : ℕ) :
    ∃ (D L : Type) (_ : Fintype D) (_ : Nonempty D) (_ : Fintype L)
      (v : L → Vec D), (∀ l, ‖v l‖ = 1) ∧
      (∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ 1 / 2) ∧
      b * (Fintype.card D ^ r) ^ 2 < Fintype.card L := by
  classical
  let n := 4 * r + 1
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * n + b + 1)
  let instPrime : Fact p.Prime := ⟨hprime⟩
  let D := ZMod p
  let v (l : Fin n → D) := direction (Polynomial.ofFn n l).eval
  refine ⟨D × D, Fin n → D, inferInstance, inferInstance, inferInstance, v,
    fun _ => direction_unit _, ?_, ?_⟩
  · intro i j hij
    rw [show ‖inner ℂ (v i) (v j)‖ = _ from direction_overlap _ _]
    have h := small_agreement (n := n) (p := p) (by dsimp [n]; omega) hij
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    simp only [D, ZMod.card]
    rw [div_le_iff₀ hp']
    calc
      _ ≤ (n : ℝ) := by exact_mod_cast h.le
      _ ≤ _ := by
        have hp2 : (2 : ℝ) * n ≤ p := by exact_mod_cast (show 2 * n ≤ p by omega)
        linarith
  · simp only [D, Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_prod]
    rw [← sq, ← pow_mul, ← pow_mul, show 2 * (r * 2) = 4 * r by omega,
      show n = 4 * r + 1 by rfl, pow_succ]
    exact (Nat.mul_lt_mul_of_pos_right (by omega : b < p) (pow_pos hprime.pos _)).trans_eq
      (Nat.mul_comm ..)


/-- Two directions of coherence at most one half cannot both have large overlaps. -/
private lemma unique_large_overlap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v x : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖inner ℂ u v‖ ≤ 1 / 2)
    (hx : 3 / 4 * ‖x‖ ^ 2 < ‖inner ℂ u x‖ ^ 2)
    (hx' : 3 / 4 * ‖x‖ ^ 2 < ‖inner ℂ v x‖ ^ 2) : False := by
  have hn : ‖x‖ ≠ 0 := by
    intro h
    simp [norm_eq_zero.mp h] at hx
  let y := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hn]
  have scale (a : E) : ‖inner ℂ a y‖ ^ 2 = ‖inner ℂ a x‖ ^ 2 / ‖x‖ ^ 2 := by
    simp [y, inner_smul_right_eq_smul, norm_smul, mul_pow, div_eq_inv_mul]
  have h1 : 3 / 4 < ‖inner ℂ u y‖ ^ 2 :=
    by rwa [scale, lt_div_iff₀ (sq_pos_of_ne_zero hn)]
  have h2 : 3 / 4 < ‖inner ℂ v y‖ ^ 2 :=
    by rwa [scale, lt_div_iff₀ (sq_pos_of_ne_zero hn)]
  have h3 := (InnerProductSpace.isGreatest_norm_inner_sq_mul_norm_inner_sq u v hu hv).2
    ⟨y, hy, rfl⟩
  have h4 := mul_lt_mul_of_pos_right h1 (by linarith : 0 < ‖inner ℂ v y‖ ^ 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 3 / 2 + (1 + ‖inner ℂ u v‖) by positivity)]

/-- A finite energy bound controls how many distinct directions can have an exceptional slice. -/
private lemma select_direction {D L κ : Type} [Fintype D] [Fintype L]
    (v : L → Vec D) (hu : ∀ i, ‖v i‖ = 1)
    (hsep : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ 1 / 2)
    (x : κ → Vec D) (M ε : ℝ) (hε : 0 < ε)
    (hb : ∀ s : Finset κ, ∑ k ∈ s, ‖x k‖ ^ 2 ≤ M)
    (hsize : M < Fintype.card L * ε) :
    ∃ i, ∀ k, ‖inner ℂ (v i) (x k)‖ ^ 2 ≤ 3 / 4 * ‖x k‖ ^ 2 + ε := by
  classical
  by_contra! h
  choose k hk using h
  have large (i) : 3 / 4 * ‖x (k i)‖ ^ 2 < ‖inner ℂ (v i) (x (k i))‖ ^ 2 := by
    linarith [hk i]
  have inj : Function.Injective k := by
    intro i j hij
    by_contra hne
    exact unique_large_overlap (hu i) (hu j) (hsep i j hne) (large i) (hij ▸ large j)
  have le (i) : ε ≤ ‖x (k i)‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (v i) (x (k i))
    rw [hu, one_mul] at h1
    nlinarith [hk i, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1,
      sq_nonneg ‖x (k i)‖]
  have hsum := hb (Finset.univ.map ⟨k, inj⟩)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at hsum
  have hcard := Finset.sum_le_sum (s := Finset.univ) fun i _ => le i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcard
  linarith


private abbrev Rest (S D : Type) (s : S) := {t : S // t ≠ s} → D

/-- Split off one tensor coordinate, leaving the other coordinates as the row index. -/
private def slices {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] (s : S) :
    Vec (S → D) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Rest S D s => Vec D) :=
  let e := (Equiv.funSplitAt s D).trans ((Equiv.prodComm ..).trans (Equiv.sigmaEquivProd ..).symm)
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans (.piLpCurry ℂ 2 fun _ _ => ℂ)

private def rowProjection {J D : Type} [Fintype J] [Fintype D] (v : Vec D) :
    PiLp 2 (fun _ : J => Vec D) →L[ℂ] PiLp 2 (fun _ : J => Vec D) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => inner ℂ v (x j) • v
      map_add' := fun x y => by
        ext j d
        simp [inner_add_right, add_smul, add_mul]
      map_smul' := fun c x => by
        ext j d
        simp [inner_smul_right, mul_smul, mul_assoc] }

private def place {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] (s : S) (v : Vec D) :
    Vec (S → D) →L[ℂ] Vec (S → D) :=
  (slices s).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    rowProjection v ∘L (slices s).toContinuousLinearEquiv.toContinuousLinearMap

private lemma place_sq {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (v : Vec D) (hv : ‖v‖ = 1) (x : Vec (S → D)) :
    ‖place s v x‖ ^ 2 = ∑ j, ‖inner ℂ v (slices s x j)‖ ^ 2 := by
  change ‖(slices s).symm (rowProjection v (slices s x))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  change ‖inner ℂ v (slices s x j) • v‖ ^ 2 = _
  rw [norm_smul, hv, mul_one]

private lemma sum_slice_sq {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (x : Vec (S → D)) : ∑ j, ‖slices s x j‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map]

private lemma place_contraction {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (v : Vec D) (hv : ‖v‖ = 1) : ‖place s v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), place_sq s v hv, ← sum_slice_sq s x]
  refine Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  simpa [hv] using norm_inner_le_norm (𝕜 := ℂ) v (slices s x j)

private def productVector {S D : Type} [Fintype S] (w : S → Vec D) : Vec (S → D) :=
  WithLp.toLp 2 fun a => ∏ s, w s (a s)

private lemma productVector_ne {S D : Type} [Fintype S] [Fintype D] (w : S → Vec D)
    (h : ∀ s, ‖w s‖ = 1) : productVector w ≠ 0 := by
  classical
  have hex (s) : ∃ d, w s d ≠ 0 := by
    by_contra! h'
    have hz : w s = 0 := by ext d; exact h' d
    simpa [hz] using h s
  choose d hd using hex
  exact fun hz => (Finset.prod_ne_zero_iff.mpr (fun s _ => hd s))
    (congrArg (fun z : Vec (S → D) => z d) hz)

private lemma slices_product {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (w : S → Vec D) (j : Rest S D s) :
    ∃ c : ℂ, slices s (productVector w) j = c • w s := by
  classical
  refine ⟨∏ t : {t : S // t ≠ s}, w t (j t), ?_⟩
  ext d
  change (∏ t, w t (((Equiv.funSplitAt s D).symm (d, j)) t)) = _ * w s d
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun t : S => t ≠ s)]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp [Equiv.funSplitAt, Equiv.piSplitAt, t.property]
  · rw [Finset.prod_eq_single (⟨s, by simp⟩ : {t : S // ¬ t ≠ s})]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · intro t _ ht
      exact False.elim (ht (Subtype.ext (not_ne_iff.mp t.property)))
    · simp

private lemma place_product {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (w : S → Vec D) (h : ‖w s‖ = 1) :
    place s (w s) (productVector w) = productVector w := by
  apply (slices s).injective
  change (slices s) ((slices s).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext j d
  change (inner ℂ (w s) (slices s (productVector w) j) • w s) d = _
  obtain ⟨c, hc⟩ := slices_product s w j
  rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, h]
  simp

private lemma slice_energy {S D : Type} [Fintype S] [DecidableEq S] [Fintype D]
    (s : S) (x : ℕ → Vec (S → D)) (M : ℝ)
    (hb : ∀ u : Finset ℕ, ∑ k ∈ u, ‖x k‖ ^ 2 ≤ M) (a : Finset (ℕ × Rest S D s)) :
    ∑ i ∈ a, ‖slices s (x i.1) i.2‖ ^ 2 ≤ M := by
  classical
  let u := a.image Prod.fst
  calc
    _ ≤ ∑ i ∈ u ×ˢ Finset.univ, ‖slices s (x i.1) i.2‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
      · intros; positivity
    _ = ∑ k ∈ u, ‖x k‖ ^ 2 := by rw [Finset.sum_product]; simp_rw [sum_slice_sq]
    _ ≤ M := hb u


private abbrev Basis := HilbertBasis ℕ ℂ Ell2
private abbrev Slot (m : ℕ) := Fin m → Bool

private def encodeBasis : Basis ↪ (ℕ → Bool) := by
  classical
  apply Classical.choice
  apply (Cardinal.le_def ..).mp
  let f (e : Basis) (i j : ℕ) := (e i) j
  have h : Function.Injective f := by
    intro a b hab
    apply DFunLike.ext
    intro i
    apply lp.ext
    exact congrFun hab i
  calc
    _ ≤ _ := Cardinal.mk_le_of_injective h
    _ = _ := by simp only [Cardinal.mk_arrow, Cardinal.mk_complex, Cardinal.mk_nat,
      Cardinal.mk_bool, Cardinal.lift_id, Cardinal.continuum_power_aleph0,
      Cardinal.two_power_aleph0]

private def slot (e : Basis) (m : ℕ) : Slot m := fun i => encodeBasis e i

/-- A sufficiently long binary prefix distinguishes the bases in any finite family. -/
private lemma distinct_slots (a : Finset Basis) :
    ∃ m, Function.Injective (fun e : a => slot e m) := by
  classical
  have ev (e f : a) : ∀ᶠ m : ℕ in atTop, slot e m = slot f m → e = f := by
    by_cases he : e = f
    · exact Eventually.of_forall fun _ _ => he
    have hne : encodeBasis e ≠ encodeBasis f := fun h => he (Subtype.ext (encodeBasis.injective h))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    filter_upwards [eventually_gt_atTop i] with m hm
    exact fun h => (hi (congrFun h ⟨i, hm⟩)).elim
  exact (eventually_all.mpr fun e => eventually_all.mpr (ev e)).exists

private structure Directions (m : ℕ) where
  D : Type
  L : Type
  finD : Fintype D
  nonemptyD : Nonempty D
  finL : Fintype L
  vector : L → Vec D
  unit : ∀ l, ‖vector l‖ = 1
  overlap : ∀ i j, i ≠ j → ‖inner ℂ (vector i) (vector j)‖ ≤ 1 / 2
  size : 2 ^ (m + 4) * (Fintype.card D ^ Fintype.card (Slot m)) ^ 2 < Fintype.card L

attribute [local instance] Directions.finD Directions.nonemptyD Directions.finL

private def directions (m : ℕ) : Directions m := by
  apply Classical.choice
  obtain ⟨D, L, fD, nD, fL, v, h, h', h''⟩ := many_directions (Fintype.card (Slot m)) (2 ^ (m + 4))
  exact ⟨⟨D, L, fD, nD, fL, v, h, h', h''⟩⟩

private abbrev Config (m : ℕ) := Slot m → (directions m).D
private abbrev Block (m : ℕ) := Vec (Config m)
private abbrev Space := lp Block 2

private def coordinate (z : Σ m, Config m) : Space := by
  classical
  exact lp.single 2 z.1 (EuclideanSpace.single z.2 1)

private lemma coordinate_inner (z : Σ m, Config m) (y : Space) :
    inner ℂ (coordinate z) y = y z.1 z.2 := by
  classical
  simp [coordinate, lp.inner_single_left, EuclideanSpace.inner_single_left]

private def identify : Space ≃ₗᵢ[ℂ] Ell2 := by
  classical
  let I := Σ m, Config m
  have inf : Infinite I := Infinite.of_injective
    (fun m : ℕ => (⟨m, Classical.arbitrary _⟩ : I)) fun _ _ h => congrArg Sigma.fst h
  let e : ℕ ≃ I := Classical.choice (nonempty_equiv_of_countable ..)
  let v (k : ℕ) := coordinate (e k)
  have hor : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show inner ℂ (v i) (v j) = _ from coordinate_inner (e i) (v j)]
    generalize hi : e i = a
    change (coordinate (e j)) a.1 a.2 = _
    generalize hj : e j = b
    have he : i = j ↔ a = b := hi ▸ hj ▸ e.injective.eq_iff.symm
    obtain ⟨m, x⟩ := a
    obtain ⟨n, y⟩ := b
    by_cases h : m = n
    · subst n
      have hxy : i = j ↔ x = y := he.trans sigma_mk_injective.eq_iff
      simp [coordinate, lp.single_apply, PiLp.single_apply, hxy]
    · have hij : i ≠ j := fun hij => h (congrArg Sigma.fst (he.mp hij))
      simp [coordinate, lp.single_apply, h, hij]
  refine (HilbertBasis.mkOfOrthogonalEqBot hor ?_).repr
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply lp.ext
  funext m
  ext d
  have hm := hy (v (e.symm ⟨m, d⟩))
    (Submodule.subset_span (Set.mem_range_self (e.symm ⟨m, d⟩)))
  simpa [v, coordinate_inner] using hm

/-- Bessel's inequality bounds the total squared mass in a block by its dimension. -/
private lemma block_energy {y : ℕ → Space} (hy : Orthonormal ℂ y) (m : ℕ) (u : Finset ℕ) :
    ∑ k ∈ u, ‖y k m‖ ^ 2 ≤ Fintype.card (Config m) := by
  classical
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Config m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have h := hy.sum_inner_products_le (s := u) (coordinate ⟨m, d⟩)
      simp_rw [norm_inner_symm (y _) (coordinate _), coordinate_inner] at h
      simpa [coordinate, lp.norm_single (by norm_num : 0 < (2 : ENNReal)),
        PiLp.norm_single] using h
    _ = _ := by simp

private lemma choose_block (e : Basis) (m : ℕ) :
    ∃ l : (directions m).L, ∀ k,
      ‖place (slot e m) ((directions m).vector l) (identify.symm (e k) m)‖ ^ 2 ≤
        3 / 4 * ‖identify.symm (e k) m‖ ^ 2 + (1 / 2 : ℝ) ^ m / 16 := by
  classical
  let c := directions m
  let s := slot e m
  let x (k : ℕ) := identify.symm (e k) m
  let N := Fintype.card (Config m)
  let J := Rest (Slot m) c.D s
  let t : ℝ := (1 / 2) ^ m / 16
  have ht : 0 < t := by positivity
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hy := e.orthonormal.comp_linearIsometry identify.symm.toLinearIsometry
  have hN : Fintype.card J ≤ N := by
    have h := Fintype.card_congr (Equiv.funSplitAt s c.D)
    rw [Fintype.card_prod] at h
    exact (Nat.le_mul_of_pos_left (Fintype.card J) (Fintype.card_pos (α := c.D))).trans_eq h.symm
  -- Give each row an equal share of the error budget for this block.
  have hsize : (N : ℝ) < Fintype.card c.L * (t / Fintype.card J) := by
    have hs : (2 : ℝ) ^ (m + 4) * (N : ℝ) ^ 2 < Fintype.card c.L := by
      exact_mod_cast (by simpa only [N, Fintype.card_fun] using c.size :
        2 ^ (m + 4) * N ^ 2 < Fintype.card c.L)
    have hj : (Fintype.card J : ℝ) ≤ N := by exact_mod_cast hN
    have ht' : t = 1 / (2 ^ (m + 4) : ℝ) := by simp [t, pow_add]; ring
    rw [ht', ← mul_div_assoc, lt_div_iff₀ hJ, mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (m + 4))
      (by positivity : 0 ≤ (N : ℝ))) (sub_nonneg.mpr hj)]
  obtain ⟨l, hl⟩ := select_direction c.vector c.unit c.overlap
    (fun i : ℕ × J => slices s (x i.1) i.2) N _ (div_pos ht hJ)
    (slice_energy s x N (block_energy hy m)) hsize
  refine ⟨l, fun k => ?_⟩
  rw [place_sq _ _ (c.unit l)]
  calc
    _ ≤ ∑ j : J, (3 / 4 * ‖slices s (x k) j‖ ^ 2 + t / Fintype.card J) :=
      Finset.sum_le_sum fun j _ => hl (k, j)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slice_sq]
      simp [t, x]
      field_simp


private def blockProjection (e : Basis) (m : ℕ) : Block m →L[ℂ] Block m :=
  place (slot e m) ((directions m).vector (choose_block e m).choose)

private lemma blockProjection_bound (e : Basis) (m : ℕ) : ‖blockProjection e m‖ ≤ 1 :=
  place_contraction _ _ ((directions m).unit _)

private def directSum (e : Basis) : Space →L[ℂ] Space :=
  lp.mapCLM 2 (blockProjection e) zero_le_one (blockProjection_bound e)

private def projection (e : Basis) : Op :=
  identify.toContinuousLinearEquiv.toContinuousLinearMap ∘L directSum e ∘L
    identify.symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma projection_bound (e : Basis) : ‖projection e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖identify (directSum e (identify.symm x))‖ ≤ 1 * ‖x‖
  rw [LinearIsometryEquiv.norm_map, ← identify.symm.norm_map x]
  exact (directSum e).le_of_opNorm_le
    (lp.norm_mapCLM_le 2 (blockProjection e) zero_le_one (blockProjection_bound e)) _

private lemma common_vector (a : Finset Basis) :
    ∃ x : Ell2, ‖x‖ = 1 ∧ ∀ e ∈ a, projection e x = x := by
  classical
  obtain ⟨m, hm⟩ := distinct_slots a
  let c := directions m
  -- Distinct slots allow the chosen directions to be factors of one product vector.
  let label (s : Slot m) := Function.extend (fun e : a => slot e m)
    (fun e => (choose_block e m).choose) (fun _ => (choose_block default m).choose) s
  let w (s : Slot m) := c.vector (label s)
  let z : Space := lp.single 2 m (productVector w)
  have hz : ‖z‖ ≠ 0 := by
    dsimp only [z]
    rw [lp.norm_single (by norm_num : 0 < (2 : ENNReal))]
    exact norm_ne_zero_iff.mpr (productVector_ne w fun _ => c.unit _)
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) • identify z, by simp [norm_smul, hz], fun e he => ?_⟩
  rw [map_smul]
  congr 1
  change identify (directSum e (identify.symm (identify z))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply congrArg identify
  apply lp.ext
  funext n
  change blockProjection e n (z n) = z n
  by_cases h : n = m
  · subst n
    have hl : label (slot e m) = (choose_block e m).choose := hm.extend_apply _ _ ⟨e, he⟩
    simpa [blockProjection, z, lp.single_apply, w, hl] using
      place_product (slot e m) w (c.unit _)
  · simp [z, lp.single_apply, Pi.single_eq_of_ne h]

private lemma square_sum (y : Space) : HasSum (fun m => ‖y m‖ ^ 2) (‖y‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) y

private lemma projection_small (e : Basis) (k : ℕ) : ‖projection e (e k)‖ ^ 2 ≤ 7 / 8 := by
  let y := identify.symm (e k)
  have hy : ‖y‖ = 1 := (identify.symm.norm_map _).trans (e.orthonormal.norm_eq_one k)
  have hg : HasSum (fun m : ℕ => (1 / 2 : ℝ) ^ m / 16) (2 / 16) :=
    (summable_geometric_two.hasSum_iff.mpr tsum_geometric_two).div_const _
  have hb (m) : ‖directSum e y m‖ ^ 2 ≤ 3 / 4 * ‖y m‖ ^ 2 + (1 / 2 : ℝ) ^ m / 16 :=
    (choose_block e m).choose_spec k
  have h := hasSum_le hb (square_sum (directSum e y)) (((square_sum y).mul_left (3 / 4)).add hg)
  change ‖identify (directSum e y)‖ ^ 2 ≤ _
  rw [LinearIsometryEquiv.norm_map]
  rw [hy] at h
  linarith


/--
Resolved false in ZFC, so the statement is not consistent: Koszmider constructed, without extra
set-theoretic axioms, a pure state on `B(ℓ²)` that is not of the form `T ↦ lim_{k → u} ⟨T eₖ, eₖ⟩`
for any orthonormal basis `(eₖ)` and ultrafilter `u` on `ℕ` (Theorem 11), a counterexample to
Anderson's conjecture. Source: AimPL: Set theory and C* algebras, Problem 5.3,
http://aimpl.org/settheorycstar/5/; resolution: P. Koszmider, A non-diagonalizable pure state, Proc.
Natl. Acad. Sci. USA 117 (2020), 33084-33089, Theorem 11 (a ZFC construction): there is a
non-diagonalizable pure state on B(ℓ²), i.e. one not of the form lim_u ⟨T(e_k), e_k⟩ for any
orthonormal basis (e_k) of ℓ² and ultrafilter u on ℕ; a counterexample to Anderson's conjecture,
https://doi.org/10.1073/pnas.2011885117.
-/
public theorem everyPureStateDiagonalizable_refuted : ¬ everyPureStateDiagonalizable := by
  obtain ⟨φ, hp, hP⟩ := pureState_of_common_fixed_vectors projection projection_bound common_vector
  intro h
  obtain ⟨e, U, hlim⟩ := h φ hp
  have bound (k : ℕ) : (inner ℂ (e k) (projection e (e k))).re ≤ 15 / 16 := by
    apply (Complex.re_le_norm _).trans
    calc
      _ ≤ ‖e k‖ * ‖projection e (e k)‖ := norm_inner_le_norm _ _
      _ = ‖projection e (e k)‖ := by rw [e.orthonormal.norm_eq_one, one_mul]
      _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        ((projection_small e k).trans (by norm_num))
  have hφ : (φ (projection e)).re ≤ 15 / 16 :=
    le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hlim _))
      (Eventually.of_forall bound)
  rw [hP] at hφ
  norm_num at hφ

end

end MathlibExt.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33Wanted
