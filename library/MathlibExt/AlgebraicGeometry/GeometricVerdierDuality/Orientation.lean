/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Boxes
public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Pushforward
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.Dynamics.ContractionConjugacy

/-!
# The degree of homeomorphisms of the real coordinate space

The degree of a homeomorphism of `ℝ^N` is the rational number by which it acts on the
one-dimensional space `H_c^N(ℝ^N, ℚ)`.

## Main results

* `degree`: the degree, as a homomorphism from the group of homeomorphisms of `ℝ^N` to `ℚ`.
* `degree_addRight`, `degree_eq_one_of_bounded`, `degree_linearHomeo`: translations, Lipschitz
  homeomorphisms at bounded distance from the identity, and complex linear automorphisms of
  `ℂ^d = ℝ^{2d}` have degree one.
* `exists_degree_one_germ_of_complex`: a map which is strictly differentiable at a point, with
  invertible complex linear derivative, coincides near the point with a homeomorphism of degree
  one.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Topology Set
open scoped NNReal

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.Dynamics.ContractionConjugacy
open MathlibExt.Topology.Sheaves

variable {N : ℕ}

/-- A chosen isomorphism from `H_c^N(ℝ^N, ℚ)` to `ℚ`. -/
irreducible_def coordTrace (N : ℕ) : HcOn (Y := Coord N) N univ ≃ₗ[ℚ] ℚ := (hcOn_univ_equiv N).some

/-- A homeomorphism of `ℝ^N`, as a morphism in the category of topological spaces. -/
def homeoHom (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) : Coord N ⟶ Coord N := TopCat.ofHom ⟨G, G.continuous⟩

/-- A homeomorphism of `ℝ^N` is a closed embedding. -/
theorem homeoHom_isClosedEmbedding (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) :
    IsClosedEmbedding (homeoHom G) := G.isClosedEmbedding

/-- If a continuous map `f : Y ⟶ Y'` has open range, the image `f(Y)` and the whole space `Y'`
satisfy `Compat`: their intersection is open in `Y'` and closed in `f(Y)`. -/
theorem compat_image_univ {Y Y' : TopCat.{0}} {f : Y ⟶ Y'} (hf : IsOpen (range f)) :
    Compat (f '' univ) univ :=
  Compat.of_subset_isOpen (by rwa [image_univ]) (subset_univ _)

/-- The range of a homeomorphism of `ℝ^N` is open in `ℝ^N`. -/
theorem isOpen_range_homeoHom (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) : IsOpen (range (homeoHom G)) :=
  G.isOpenEmbedding.isOpen_range

/-- The pushforward along a homeomorphism of `ℝ^N` on `H_c^N(ℝ^N, ℚ)`. -/
def homeoPush (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) :
    HcOn (Y := Coord N) N univ →ₗ[ℚ] HcOn (Y := Coord N) N univ :=
  hcPush N (homeoHom_isClosedEmbedding G) (compat_image_univ (isOpen_range_homeoHom G))

private theorem homeoPush_mul (G H : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (α : HcOn (Y := Coord N) N univ) :
    homeoPush (G * H) α = homeoPush G (homeoPush H α) :=
  (hcPush_comp N (homeoHom_isClosedEmbedding H) (homeoHom_isClosedEmbedding G)
    (homeoHom_isClosedEmbedding (G * H)) _ _ _ (fun x _ => by
      obtain ⟨y, rfl⟩ := G.surjective x
      exact ⟨y, trivial, rfl⟩) α).symm

private theorem homeoPush_one (α : HcOn (Y := Coord N) N univ) : homeoPush 1 α = α :=
  hcPush_id N (homeoHom_isClosedEmbedding 1) _ α

/-- The degree of a homeomorphism of `ℝ^N`: the rational number by which pushforward along it acts
on `H_c^N(ℝ^N, ℚ)`. -/
def degree : ((Fin N → ℝ) ≃ₜ (Fin N → ℝ)) →* ℚ where
  toFun G := coordTrace N (homeoPush G ((coordTrace N).symm 1))
  map_one' := by rw [homeoPush_one, LinearEquiv.apply_symm_apply]
  map_mul' G H := by
    rw [homeoPush_mul]
    obtain ⟨c, hc⟩ : ∃ c : ℚ, homeoPush H ((coordTrace N).symm 1) = c • (coordTrace N).symm 1 :=
      ⟨coordTrace N (homeoPush H ((coordTrace N).symm 1)), by
        apply (coordTrace N).injective
        rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]⟩
    rw [hc, map_smul, map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm]

/-- The isomorphism `coordTrace N` from `H_c^N(ℝ^N, ℚ)` to `ℚ` maps the pushforward of a class along
a homeomorphism `G` of `ℝ^N` to the degree of `G` times the image of the class. -/
theorem coordTrace_homeoPush (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) (α : HcOn (Y := Coord N) N univ) :
    coordTrace N (homeoPush G α) = degree G * coordTrace N α := by
  have h : α = coordTrace N α • (coordTrace N).symm 1 := by
    apply (coordTrace N).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

private theorem degree_ne_zero (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) : degree G ≠ 0 := by
  intro h
  have h₁ : degree (G * G⁻¹) = 0 := by rw [map_mul, h, zero_mul]
  rw [mul_inv_cancel, map_one] at h₁
  exact one_ne_zero h₁

/-! ### Divisible elements have degree one -/

/-- A nonzero rational number which is an `m`-th power for every `m ≠ 0` is `1`. -/
private theorem rat_eq_one_of_forall_pow {q : ℚ} (hq : q ≠ 0)
    (h : ∀ m : ℕ, m ≠ 0 → ∃ r : ℚ, r ^ m = q) : q = 1 := by
  have key : ∀ a : ℕ, a ≠ 0 → (∀ m : ℕ, m ≠ 0 → ∃ r : ℕ, r ^ m = a) → a = 1 := by
    intro a ha h
    obtain ⟨r, hr⟩ := h a ha
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow ha] at hr
      exact ha hr.symm
    by_contra h1
    have hr2 : 2 ≤ r := by
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · have : r = 1 := by omega
        subst this
        rw [one_pow] at hr
        exact absurd hr.symm h1
      · exact h2
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h3 : 2 ^ a ≤ r ^ a := Nat.pow_le_pow_left hr2 a
    omega
  have hpos : 0 < q := by
    obtain ⟨r, hr⟩ := h 2 two_ne_zero
    exact lt_of_le_of_ne (hr ▸ sq_nonneg r) hq.symm
  have hnum : q.num.natAbs = 1 := key _ (by simpa using hq) fun m hm => by
    obtain ⟨r, hr⟩ := h m hm
    exact ⟨r.num.natAbs, by rw [← hr, Rat.num_pow, Int.natAbs_pow]⟩
  have hden : q.den = 1 := key _ q.den_ne_zero fun m hm => by
    obtain ⟨r, hr⟩ := h m hm
    exact ⟨r.den, by rw [← hr, Rat.den_pow]⟩
  have hnum' : q.num = 1 := by
    have := Rat.num_pos.2 hpos
    omega
  rw [← Rat.num_div_den q, hnum', hden]
  norm_num

private theorem degree_eq_one_of_forall_pow {G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)}
    (h : ∀ m : ℕ, m ≠ 0 → ∃ H : (Fin N → ℝ) ≃ₜ (Fin N → ℝ), H ^ m = G) : degree G = 1 :=
  rat_eq_one_of_forall_pow (degree_ne_zero G) fun m hm => by
    obtain ⟨H, hH⟩ := h m hm
    exact ⟨degree H, by rw [← map_pow, hH]⟩

/-- Translations of `ℝ^N` have degree one. -/
theorem degree_addRight (v : Fin N → ℝ) : degree (Homeomorph.addRight v) = 1 := by
  refine degree_eq_one_of_forall_pow fun m hm => ⟨Homeomorph.addRight ((m : ℝ)⁻¹ • v), ?_⟩
  have h : ∀ (k : ℕ) (w : Fin N → ℝ), Homeomorph.addRight w ^ k = Homeomorph.addRight (k • w) := by
    intro k w
    induction k with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext x i
      simp [add_smul]
      ring
  rw [h]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm), one_smul]

/-- A Lipschitz homeomorphism of `ℝ^N` at bounded distance from the identity has degree one. -/
theorem degree_eq_one_of_bounded (G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ)) {K : ℝ≥0}
    (hG : LipschitzWith K G) {C : ℝ} (hC : ∀ x, ‖G x - x‖ ≤ C) : degree G = 1 := by
  let L : ℝ≥0 := (K + 2)⁻¹
  have hL : 0 < L := by positivity
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hL' : (0 : ℝ) ≤ L := NNReal.coe_nonneg L
  have hK' : (0 : ℝ) ≤ K := NNReal.coe_nonneg K
  let M : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) := Homeomorph.smulOfNeZero (L : ℝ) hL0
  have hK : L * (K + 1) < 1 := by
    have : L * (K + 2) = 1 := inv_mul_cancel₀ (by positivity)
    calc L * (K + 1) < L * (K + 2) := by gcongr; norm_num
      _ = 1 := this
  have hnorm : ‖(L : ℝ)‖ = L := Real.norm_of_nonneg hL'
  have hM : ∀ x y, dist (M x) (M y) = L * dist x y := fun x y => by
    change dist ((L : ℝ) • x) ((L : ℝ) • y) = _
    rw [dist_smul₀, hnorm]
  have hP : LipschitzWith (L * (K + 1)) M := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hM]
    push_cast
    have h₀ : 0 ≤ dist x y := dist_nonneg
    have h₁ := mul_nonneg (mul_nonneg hL' hK') h₀
    linarith
  have hQ : LipschitzWith (L * (K + 1)) (M * G) := LipschitzWith.of_dist_le_mul fun x y => by
    change dist (M (G x)) (M (G y)) ≤ _
    rw [hM]
    push_cast
    have h₀ : 0 ≤ dist x y := dist_nonneg
    have h₁ := mul_le_mul_of_nonneg_left (hG.dist_le_mul x y) hL'
    have h₂ := mul_nonneg hL' h₀
    linarith
  obtain ⟨k, hk⟩ := exists_homeomorph_conj_of_contracting M (M * G) hK hP hQ (C := L * C)
    fun x => by
      change ‖(L : ℝ) • G x - (L : ℝ) • x‖ ≤ _
      rw [← smul_sub, norm_smul, hnorm]
      exact mul_le_mul_of_nonneg_left (hC x) hL'
  have h₁ : k * M = M * G * k := Homeomorph.ext hk
  have h₂ := congrArg degree h₁
  rw [map_mul, map_mul, map_mul] at h₂
  have h₃ : degree k * degree M ≠ 0 := mul_ne_zero (degree_ne_zero k) (degree_ne_zero M)
  have h₄ : degree k * degree M * degree G = degree k * degree M * 1 := by
    rw [mul_one]
    linear_combination -h₂
  exact mul_left_cancel₀ h₃ h₄

/-! ### Complex linear maps have degree one -/

/-- A chosen real linear isomorphism from `ℂ^d` to `ℝ^{2d}`. -/
irreducible_def realCoord (d : ℕ) : (Fin d → ℂ) ≃L[ℝ] (Fin (2 * d) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm])

/-- The homeomorphism of `ℝ^{2d}` attached to a complex linear automorphism of `ℂ^d` by the
isomorphism `realCoord d`. -/
def linearHomeo (d : ℕ) :
    ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) →* ((Fin (2 * d) → ℝ) ≃ₜ (Fin (2 * d) → ℝ)) where
  toFun A := (realCoord d).symm.toHomeomorph.trans
    (A.toContinuousLinearEquiv.toHomeomorph.trans (realCoord d).toHomeomorph)
  map_one' := by
    ext x
    simp
  map_mul' A B := by
    ext x
    simp

/-- The degree of the homeomorphism of `ℝ^{2d}` attached to an invertible complex matrix. -/
def matrixDegree (d : ℕ) : GL (Fin d) ℂ →* ℚ :=
  degree.comp ((linearHomeo d).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin d → ℂ)).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℂ)).toMonoidHom))

private theorem matrixDegree_eq_one_of_forall_pow {d : ℕ} {u : GL (Fin d) ℂ}
    (h : ∀ m : ℕ, m ≠ 0 → ∃ v : GL (Fin d) ℂ, v ^ m = u) : matrixDegree d u = 1 :=
  rat_eq_one_of_forall_pow (degree_ne_zero _) fun m hm => by
    obtain ⟨v, hv⟩ := h m hm
    exact ⟨matrixDegree d v, by rw [← map_pow, hv]⟩

private theorem matrixDegree_eq_one {d : ℕ} (u : GL (Fin d) ℂ) : matrixDegree d u = 1 := by
  have hu : (u : Matrix (Fin d) (Fin d) ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ u : GL (Fin d) ℂ, (u : Matrix (Fin d) (Fin d) ℂ) = M → matrixDegree d u = 1)
    u hu (fun D hD u hu => ?_) (fun t u hu => ?_) (fun A B hA hB ihA ihB u hu => ?_) u rfl
  · refine matrixDegree_eq_one_of_forall_pow fun m hm => ?_
    choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (D i) (Nat.pos_of_ne_zero hm)
    have hr0 : ∀ i, r i ≠ 0 := fun i h => by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
      apply hD i (Finset.mem_univ i)
      rw [← hr i, h, zero_pow hm]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal r) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hr0 i), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hu]
    change Matrix.diagonal r ^ m = _
    rw [Matrix.diagonal_pow]
    congr 1
    funext i
    exact hr i
  · refine matrixDegree_eq_one_of_forall_pow fun m hm => ?_
    have hpow : ∀ (k : ℕ) (c : ℂ), Matrix.transvection t.i t.j c ^ k =
        Matrix.transvection t.i t.j (k * c) := by
      intro k c
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Matrix.transvection_mul_transvection_same _ _ t.hij]
        congr 1
        push_cast
        ring
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.transvection t.i t.j ((m : ℂ)⁻¹ * t.c)) (by
        rw [Matrix.det_transvection_of_ne _ _ t.hij]
        exact one_ne_zero), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hu]
    change Matrix.transvection t.i t.j ((m : ℂ)⁻¹ * t.c) ^ m = _
    rw [hpow, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm), one_mul]
    rfl
  · have h : u = Matrix.GeneralLinearGroup.mkOfDetNeZero A hA *
        Matrix.GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext hu
    rw [h, map_mul, ihA _ rfl, ihB _ rfl, one_mul]

/-- The homeomorphisms of `ℝ^{2d}` attached to complex linear automorphisms of `ℂ^d` have degree
one. -/
theorem degree_linearHomeo {d : ℕ} (A : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :
    degree (linearHomeo d A) = 1 := by
  have h := matrixDegree_eq_one ((Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℂ)).symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin d → ℂ)).symm A))
  rw [← h]
  simp [matrixDegree]

/-! ### Germs with complex linear derivative -/

/-- The coordinatewise truncation of a vector to the closed ball of radius `δ` around zero. -/
private def clamp (δ : ℝ) (x : Fin N → ℝ) : Fin N → ℝ := fun i => max (-δ) (min δ (x i))

private theorem clamp_eq_self {δ : ℝ} {x : Fin N → ℝ} (h : ‖x‖ ≤ δ) : clamp δ x = x := by
  funext i
  have h₁ := abs_le.1 ((norm_le_pi_norm x i).trans h)
  simp only [clamp]
  rw [min_eq_right h₁.2, max_eq_right h₁.1]

private theorem norm_clamp_le {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin N → ℝ) : ‖clamp δ x‖ ≤ δ := by
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem norm_clamp_sub_le (δ : ℝ) (x y : Fin N → ℝ) :
    ‖clamp δ x - clamp δ y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  simp only [clamp, Pi.sub_apply, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-- A map from `ℝ^N` to itself which is strictly differentiable at `p`, with an invertible
derivative of degree one, coincides on a neighbourhood of `p` with a homeomorphism of `ℝ^N` of
degree one. -/
theorem exists_degree_one_germ {φ : (Fin N → ℝ) → (Fin N → ℝ)} {p : Fin N → ℝ}
    {L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)} (hL : degree L.toHomeomorph = 1)
    (hφ : HasStrictFDerivAt φ (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) p) :
    ∃ G : (Fin N → ℝ) ≃ₜ (Fin N → ℝ), degree G = 1 ∧ ∀ᶠ x in 𝓝 p, φ x = G x := by
  let S : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := L.symm
  let c : ℝ≥0 := (2 * (‖S‖₊ + 1))⁻¹
  have hc : 0 < c := by positivity
  have hSc : ‖S‖₊ * c < 1 := by
    have h₁ : c * (2 * (‖S‖₊ + 1)) = 1 := inv_mul_cancel₀ (by positivity)
    calc ‖S‖₊ * c = c * ‖S‖₊ := mul_comm _ _
      _ < c * (2 * (‖S‖₊ + 1)) := by
        gcongr
        calc ‖S‖₊ < ‖S‖₊ + 1 := by norm_num
          _ ≤ 2 * (‖S‖₊ + 1) := by
            rw [two_mul]; exact le_add_of_nonneg_left zero_le
      _ = 1 := h₁
  obtain ⟨s, hs, hsφ⟩ := hφ.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  have hmem : ∀ x : Fin N → ℝ, p + clamp δ x ∈ s := fun x => hδs (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact norm_clamp_le hδ.le x)
  let h : (Fin N → ℝ) → (Fin N → ℝ) := fun x => S (φ (p + clamp δ x) - φ p) + (x - clamp δ x)
  have hSL : ∀ v, S (L v) = v := fun v => L.symm_apply_apply v
  have hdiff : ∀ x y, ‖h x - h y - (x - y)‖ ≤ (‖S‖₊ * c : ℝ≥0) * ‖x - y‖ := fun x y => by
    have h₁ : h x - h y - (x - y) = S (φ (p + clamp δ x) - φ (p + clamp δ y) -
        L ((p + clamp δ x) - (p + clamp δ y))) := by
      simp only [h, map_sub, hSL, map_add]
      abel
    have h₂ := hsφ (p + clamp δ x) (hmem x) (p + clamp δ y) (hmem y)
    rw [add_sub_add_left_eq_sub] at h₁ h₂
    rw [h₁]
    refine (S.le_opNorm _).trans ?_
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (norm_nonneg S)
    exact mul_le_mul_of_nonneg_left (norm_clamp_sub_le δ x y) (NNReal.coe_nonneg c)
  have happ : ApproximatesLinearOn h
      ((ContinuousLinearEquiv.refl ℝ (Fin N → ℝ) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)) :
        (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) univ (‖S‖₊ * c) := fun x _ y _ => hdiff x y
  have hlt : Subsingleton (Fin N → ℝ) ∨ ‖S‖₊ * c <
      ‖((ContinuousLinearEquiv.refl ℝ (Fin N → ℝ)).symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Fin N → ℝ) with h' | h'
    · exact Or.inl h'
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ (Fin N → ℝ)).symm :
          (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))‖₊ = 1 :=
        NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := Fin N → ℝ))
      rw [this, inv_one]
      exact hSc
  let G₀ : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) := happ.toHomeomorph h hlt
  have hG₀ : ∀ x, G₀ x = h x := fun x => rfl
  have hd₀ : degree G₀ = 1 := by
    refine degree_eq_one_of_bounded G₀ (K := 1 + ‖S‖₊ * c) (C := (‖S‖₊ * c : ℝ≥0) * δ)
      (LipschitzWith.of_dist_le_mul fun x y => ?_) fun x => ?_
    · rw [hG₀, hG₀, dist_eq_norm, dist_eq_norm]
      have h₁ : h x - h y = (h x - h y - (x - y)) + (x - y) := by abel
      rw [h₁]
      refine (norm_add_le _ _).trans ?_
      have h₂ := hdiff x y
      push_cast at h₂ ⊢
      linarith
    · rw [hG₀]
      have h₁ : h x - x = S (φ (p + clamp δ x) - φ p - L ((p + clamp δ x) - p)) := by
        simp only [h, map_sub, hSL, add_sub_cancel_left]
        abel
      have h₂ := hsφ (p + clamp δ x) (hmem x) p (mem_of_mem_nhds hs)
      rw [add_sub_cancel_left] at h₁ h₂
      rw [h₁]
      refine (S.le_opNorm _).trans ?_
      push_cast
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (norm_nonneg S)
      exact mul_le_mul_of_nonneg_left (norm_clamp_le hδ.le x) (NNReal.coe_nonneg c)
  refine ⟨Homeomorph.addRight (φ p) * (L.toHomeomorph * (G₀ * Homeomorph.addRight (-p))), ?_, ?_⟩
  · rw [map_mul, map_mul, map_mul, degree_addRight, degree_addRight, hL, hd₀]
    norm_num
  · filter_upwards [Metric.closedBall_mem_nhds p hδ] with x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    change φ x = L (h (x + -p)) + φ p
    rw [← sub_eq_add_neg]
    simp only [h]
    rw [clamp_eq_self hx, sub_self, add_zero, add_sub_cancel]
    change φ x = L (L.symm (φ x - φ p)) + φ p
    rw [L.apply_symm_apply, sub_add_cancel]

/-- A map from `ℝ^{2d}` to itself which is strictly differentiable at `p`, with an invertible
derivative which is complex linear for the identification `realCoord d` of `ℂ^d` with `ℝ^{2d}`,
coincides on a neighbourhood of `p` with a homeomorphism of `ℝ^{2d}` of degree one. -/
theorem exists_degree_one_germ_of_complex {d : ℕ} {φ : (Fin (2 * d) → ℝ) → (Fin (2 * d) → ℝ)}
    {p : Fin (2 * d) → ℝ} {A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)}
    (hφ : HasStrictFDerivAt φ
      (((realCoord d).symm.trans ((A.restrictScalars ℝ).trans (realCoord d)) :
        (Fin (2 * d) → ℝ) ≃L[ℝ] (Fin (2 * d) → ℝ)) :
          (Fin (2 * d) → ℝ) →L[ℝ] (Fin (2 * d) → ℝ)) p) :
    ∃ G : (Fin (2 * d) → ℝ) ≃ₜ (Fin (2 * d) → ℝ), degree G = 1 ∧ ∀ᶠ x in 𝓝 p, φ x = G x := by
  refine exists_degree_one_germ ?_ hφ
  refine Eq.trans (congrArg degree ?_) (degree_linearHomeo A.toLinearEquiv)
  ext x
  rfl

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
