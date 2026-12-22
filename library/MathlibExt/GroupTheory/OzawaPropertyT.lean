/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OnPropertyT

/-!
# Ozawa's sum-of-squares characterization of property (T)

For a finitely generated group with a finite symmetric generating set, a Kazhdan pair exists
if and only if the group-ring Laplacian admits a positive sum-of-squares gap certificate.

## References

* [N. Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*
  (arXiv:1312.5431v3, Main Theorem and §3); (journal edition, Main Theorem)
  (not read; unverified)][ozawa2016propertyT]
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT

set_option autoImplicit false

universe u v

open scoped Pointwise InnerProductSpace
open MathlibExt.GroupTheory.OnPropertyTWanted OnPropertyT

def KazhdanPropertyT (G : Type*) [Group G] : Prop :=
  ∃ Q : Finset G, ∃ ε : ℝ, ε > 0 ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : G →* (E ≃ₗᵢ[ℂ] E)),
      (∃ v : E, ‖v‖ = 1 ∧ ∀ g ∈ Q, ‖(ρ g) v - v‖ < ε) →
        ∃ w : E, w ≠ 0 ∧ ∀ g : G, (ρ g) w = w

/-! ### Positive-definite functions and unitary representations -/

section

open Matrix UniformSpace
open scoped ComplexOrder MatrixOrder InnerProductSpace

private theorem complex_psd {I : Type*} {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  classical
  apply (posSemidef_iff_submatrix_of_forall_finset (fun s : Finset I => ((↑) : s → I))
    (fun s => ⟨s, fun i hi => ⟨⟨i, hi⟩, rfl⟩⟩)).mpr
  intro s
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA.submatrix ((↑) : s → I)).nonneg
  change (Complex.ofRealHom.mapMatrix (A.submatrix ((↑) : s → I) (↑))).PosSemidef
  rw [hB, map_mul]
  have hstar : Complex.ofRealHom.mapMatrix (star B) =
      (Complex.ofRealHom.mapMatrix B).conjTranspose := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
  rw [hstar]
  exact posSemidef_conjTranspose_mul_self _

@[instance_reducible] private noncomputable def kernelCore {I : Type*} (K : Matrix I I ℂ)
    (hK : K.PosSemidef) :
    PreInnerProductSpace.Core ℂ (I →₀ ℂ) where
  inner f g := f.sum fun i a => g.sum fun j b => star a * K i j * b
  conj_inner_symm f g := by
    simp only [RCLike.star_def] at *
    rw [map_finsuppSum, Finsupp.sum_comm]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => ?_
    simp only [map_mul, ← RCLike.star_def, star_star, hK.1.apply]
    ring
  add_left f g h := by
    rw [Finsupp.sum_add_index'] <;> simp [Finsupp.sum_add, add_mul]
  smul_left r f g := by
    rw [Finsupp.sum_smul_index, Finsupp.mul_sum]
    · exact Finsupp.sum_congr fun i _ => by
        rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun j _ => by simp [star_mul, RCLike.star_def]; ring
    · simp
  re_inner_nonneg f := (Complex.nonneg_iff.mp (hK.2 f)).1

private theorem unitary_coefficient {G : Type u} [Group G] (f : G → ℝ)
    (hK : (Matrix.of fun i j : G => f (i⁻¹ * j)).PosSemidef) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (v : E), ∀ g, (⟪v, ρ g v⟫_ℂ).re = f g := by
  let K : Matrix G G ℂ := .of fun i j => (f (i⁻¹ * j) : ℂ)
  let core : PreInnerProductSpace.Core ℂ (G →₀ ℂ) := kernelCore K (complex_psd hK)
  let semi : SeminormedAddCommGroup (G →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let ip : InnerProductSpace ℂ (G →₀ ℂ) := InnerProductSpace.ofCore core
  let H := Completion (G →₀ ℂ)
  let e : (G →₀ ℂ) →ₗ[ℂ] H := Completion.toComplL.toLinearMap
  let L (g : G) : (G →₀ ℂ) ≃ₗ[ℂ] (G →₀ ℂ) := Finsupp.domLCongr (Equiv.mulLeft g)
  have hL (g : G) (x : G →₀ ℂ) : L g x = x.embDomain (Equiv.mulLeft g).toEmbedding := by
    rw [Finsupp.embDomain_eq_mapDomain]; exact Finsupp.equivMapDomain_eq_mapDomain _ _
  have hd : DenseRange e := Completion.denseRange_coe
  have hn (g : G) (x : G →₀ ℂ) : ‖e (L g x)‖ = ‖e x‖ := by
    change ‖(L g x : Completion (G →₀ ℂ))‖ = ‖(x : Completion (G →₀ ℂ))‖
    rw [Completion.norm_coe, Completion.norm_coe, norm_eq_sqrt_re_inner (𝕜 := ℂ) (L g x),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
    congr 2
    change (L g x).sum (fun i a => (L g x).sum (fun j b => star a * K i j * b)) = _
    simp only [hL, Finsupp.sum_embDomain, Equiv.coe_toEmbedding]
    change x.sum _ = x.sum (fun i a => x.sum fun j b => star a * K i j * b)
    simp [K, mul_assoc]
  let A (g : G) := (L g).extendOfIsometry e e hd hd (hn g)
  have hA (g : G) (x : G →₀ ℂ) : A g (e x) = e (L g x) := (L g).extendOfIsometry_eq ..
  let ρ : G →* (H ≃ₗᵢ[ℂ] H) := {
    toFun := A
    map_one' := by
      ext z
      apply congrFun (hd.equalizer (A 1).continuous continuous_id _) z
      ext1 x
      change A 1 (e x) = e x
      rw [hA]; congr 1; ext j
      change x ((1 : G)⁻¹ * j) = x j
      simp
    map_mul' g k := by
      ext z
      apply congrFun (hd.equalizer (A (g * k)).continuous
        ((A g).continuous.comp (A k).continuous) _) z
      ext1 x
      change A (g * k) (e x) = A g (A k (e x))
      rw [hA, hA, hA]; congr 1; ext j
      change x ((g * k)⁻¹ * j) = x (k⁻¹ * (g⁻¹ * j))
      simp [mul_assoc] }
  let δ : G →₀ ℂ := Finsupp.single 1 1
  refine ⟨H, inferInstance, inferInstance, inferInstance, ρ, e δ, fun g => ?_⟩
  change (⟪e δ, A g (e δ)⟫_ℂ).re = _
  rw [hA]
  change (⟪(δ : Completion (G →₀ ℂ)), (L g δ : Completion (G →₀ ℂ))⟫_ℂ).re = _
  rw [Completion.inner_coe]
  change (δ.sum fun i a => (L g δ).sum fun j b => star a * K i j * b).re = f g
  simp [δ, L, K, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

end

/-! ### From a certificate to a Kazhdan pair -/

section
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E))

private noncomputable def operators : G →* (E →L[ℂ] E) where
  toFun g := (ρ g : E →L[ℂ] E)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

private noncomputable def evaluate : MonoidAlgebra ℝ G →ₐ[ℝ] (E →L[ℂ] E) :=
  MonoidAlgebra.lift ℝ _ G (operators ρ)

variable [CompleteSpace E]

private theorem evaluate_involution (x : MonoidAlgebra ℝ G) :
    evaluate ρ (groupRingInvolution x) = star (evaluate ρ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [groupRingInvolution]
  | add x y hx hy => simp [groupRingInvolution, MonoidAlgebra.mapDomain_add] at *; simp [*]
  | single g r =>
    simp [groupRingInvolution, evaluate, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.lift_single, operators, star_smul, map_inv]
    rfl

omit [CompleteSpace E] in
private theorem evaluate_laplacian (S : Finset G) :
    evaluate ρ (Laplacian S) = S.card - ∑ s ∈ S, operators ρ s := by
  simp [OnPropertyT.Laplacian, evaluate, Nat.card_eq_fintype_card]

omit [CompleteSpace E] in
private theorem laplacian_energy (S : Finset G) (v : E) :
    2 * (⟪evaluate ρ (Laplacian S) v, v⟫_ℂ).re = ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 := by
  have hact : evaluate ρ (Laplacian S) v = ∑ s ∈ S, (v - ρ s v) := by
    rw [evaluate_laplacian, sub_apply, ContinuousLinearMap.natCast_apply,
      sum_apply, Finset.sum_sub_distrib, Finset.sum_const]
    rfl
  rw [hact, sum_inner, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [norm_sub_sq (𝕜 := ℂ), (ρ s).norm_map, inner_sub_left, Complex.sub_re]
  change 2 * (RCLike.re ⟪v, v⟫_ℂ - RCLike.re ⟪ρ s v, v⟫_ℂ) =
    ‖v‖ ^ 2 - 2 * RCLike.re ⟪ρ s v, v⟫_ℂ + ‖v‖ ^ 2
  rw [inner_self_eq_norm_sq]
  ring

private theorem laplacian_selfAdjoint (S : Finset G) (hS : (S : Set G)⁻¹ = S) :
    IsSelfAdjoint (evaluate ρ (Laplacian S)) := by
  rw [isSelfAdjoint_iff, evaluate_laplacian, star_sub, star_natCast, star_sum]
  congr 1
  refine Finset.sum_equiv (Equiv.inv G) (fun i => ?_) (fun i _ => ?_)
  · change i ∈ (S : Set G) ↔ i ∈ (S : Set G)⁻¹
    rw [hS]
  · change star (ρ i : E →L[ℂ] E) = (ρ i⁻¹ : E →L[ℂ] E)
    rw [map_inv, LinearIsometryEquiv.star_eq_symm]
    rfl

omit [CompleteSpace E] in
private theorem fixed_of_laplacian_eq_zero {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) {v : E} (hv : evaluate ρ (Laplacian S) v = 0)
    (g : G) : ρ g v = v := by
  have hsum := (laplacian_energy ρ S v).symm
  rw [hv, inner_zero_left] at hsum
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s (_ : s ∈ S) => sq_nonneg ‖ρ s v - v‖)).mp
    (by simpa using hsum : ∑ s ∈ S, ‖ρ s v - v‖ ^ 2 = 0)
  have hg : g ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => simpa [sub_eq_zero] using hs x hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul]
    change ρ x (ρ y v) = v
    rwa [hy]
  | inv x _ hx =>
    rw [map_inv]
    exact (ρ x).symm_apply_eq.mpr hx.symm

private theorem lower_bound_of_trivial_kernel {T : E →L[ℂ] E} (hT : 0 ≤ T) {Λ : ℝ}
    (hgap : 0 ≤ T ^ 2 - Λ • T) (hker : ∀ v, T v = 0 → v = 0) :
    algebraMap ℝ (E →L[ℂ] E) Λ ≤ T := by
  have hself := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hp : 0 ≤ cfc (fun x : ℝ => x ^ 2 - Λ * x) T := by
    rwa [cfc_sub (· ^ 2) (Λ * ·), cfc_pow_id T 2 hself, cfc_const_mul_id Λ T hself]
  have hsp := (cfc_nonneg_iff _ T).mp hp
  -- The cutoff vanishes above the gap; multiplying by T kills its value at zero as well.
  let f (x : ℝ) := max (Λ - x) 0
  have hf : Continuous f := (continuous_const.sub continuous_id).max continuous_const
  have hTf : T * cfc f T = 0 := by
    nth_rw 1 [← cfc_id' ℝ T hself]
    rw [← cfc_mul (fun x : ℝ => x) f T (by fun_prop) hf.continuousOn,
      ← cfc_const_zero ℝ T]
    apply cfc_congr
    intro x hx
    change x * max (Λ - x) 0 = 0
    rcases (spectrum_nonneg_of_nonneg hT hx).eq_or_lt with h | h
    · simp [← h]
    · have hprod : 0 ≤ x * (x - Λ) := by linarith [hsp x hx]
      have hx' := nonneg_of_mul_nonneg_right hprod h
      rw [max_eq_right (by linarith), mul_zero]
  have hzero : cfc f T = 0 := by
    ext v
    exact hker _ (congrArg (fun A : E →L[ℂ] E => A v) hTf)
  have hmajor := (cfc_le_iff (fun _ : ℝ => Λ) (fun x => x + f x) T
    continuousOn_const (continuous_id.add hf).continuousOn).mpr (fun x _ => by
      dsimp [f]; linarith [le_max_left (Λ - x) 0])
  simpa only [cfc_const Λ T hself, cfc_add T (fun x : ℝ => x) f continuousOn_id hf.continuousOn,
    cfc_id' ℝ T hself, hzero, add_zero] using hmajor

private theorem certificate_operator_gap {S : Finset G} {Λ : ℝ}
    {ξ : Finset (MonoidAlgebra ℝ G)} (hcert :
      OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
        ∑ x ∈ ξ, groupRingInvolution x * x) :
    0 ≤ evaluate ρ (Laplacian S) ^ 2 - Λ • evaluate ρ (Laplacian S) := by
  have he := congrArg (evaluate ρ) hcert
  simp only [map_sub, map_pow, map_smul, map_sum, map_mul, evaluate_involution] at he
  rw [he]
  exact Finset.sum_nonneg fun x _ => star_mul_self_nonneg _

private theorem laplacian_nonneg (S : Finset G) (hS : (S : Set G)⁻¹ = S) :
    0 ≤ evaluate ρ (Laplacian S) := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_def'.mpr
    ⟨laplacian_selfAdjoint ρ S hS, fun v => ?_⟩)
  change 0 ≤ (⟪evaluate ρ (Laplacian S) v, v⟫_ℂ).re
  linarith [laplacian_energy ρ S v, Finset.sum_nonneg (fun s (_ : s ∈ S) => sq_nonneg ‖ρ s v - v‖)]

omit [CompleteSpace E] in
private theorem energy_lower_bound {T : E →L[ℂ] E} {Λ : ℝ}
    (hT : algebraMap ℝ (E →L[ℂ] E) Λ ≤ T) {v : E} (hv : ‖v‖ = 1) :
    Λ ≤ (⟪T v, v⟫_ℂ).re := by
  have h := (ContinuousLinearMap.le_def.mp hT).re_inner_nonneg_left v
  change 0 ≤ (⟪(T - algebraMap ℝ (E →L[ℂ] E) Λ) v, v⟫_ℂ).re at h
  rw [sub_apply, ContinuousLinearMap.algebraMap_apply, inner_sub_left, Complex.sub_re,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, Complex.smul_re] at h
  change 0 ≤ (⟪T v, v⟫_ℂ).re - Λ * RCLike.re ⟪v, v⟫_ℂ at h
  simpa [inner_self_eq_norm_sq, hv] using h

end

private theorem kazhdan_of_certificate {G : Type*} [Group G] {S : Finset G}
    (hS : (S : Set G)⁻¹ = S) (hgen : Subgroup.closure (S : Set G) = ⊤) {Λ : ℝ} (hΛ : 0 < Λ)
    {ξ : Finset (MonoidAlgebra ℝ G)} (hcert :
      OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
        ∑ x ∈ ξ, groupRingInvolution x * x) : KazhdanPropertyT G := by
  let c : ℝ := Λ / (S.card + 1)
  have hc : 0 < c := div_pos hΛ (by positivity)
  refine ⟨S, √c, Real.sqrt_pos.mpr hc, ?_⟩
  rintro E _ _ _ ρ ⟨v, hv, hmove⟩
  by_contra hn
  have hker : ∀ w, evaluate ρ (Laplacian S) w = 0 → w = 0 := by
    intro w hw
    by_contra hw'
    exact hn ⟨w, hw', fixed_of_laplacian_eq_zero ρ hgen hw⟩
  have hlo := lower_bound_of_trivial_kernel (laplacian_nonneg ρ S hS)
    (certificate_operator_gap ρ hcert) hker
  have hsum : (∑ s ∈ S, ‖ρ s v - v‖ ^ 2) ≤ S.card * c := by
    calc _ ≤ ∑ _ ∈ S, c := Finset.sum_le_sum fun s hs => by
           nlinarith [hmove s hs, Real.sq_sqrt hc.le, norm_nonneg (ρ s v - v)]
         _ = _ := by simp
  have hscale : c * (S.card + 1) = Λ := div_mul_cancel₀ _ (by positivity)
  linarith [energy_lower_bound hlo hv, laplacian_energy ρ S v, show (S.card : ℝ) * c = Λ - c by
    linarith only [hscale]]

/-! ### The uniform gap for unitary representations -/

private theorem transfer_displacement {G : Type*} [Group G] (S Q : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : G → ℝ, p 1 = 0 → (∀ g, p g⁻¹ = p g) →
      (∀ g h, p (g * h) ≤ p g + p h) → (∀ s ∈ S, p s ≤ δ) → ∀ q ∈ Q, p q < ε := by
  have hword (g : G) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : G → ℝ, p 1 = 0 → (∀ x, p x⁻¹ = p x) →
      (∀ x y, p (x * y) ≤ p x + p y) → ∀ r : ℝ, (∀ s ∈ S, p s ≤ r) → p g ≤ B * r := by
    have hg : g ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨1, zero_le_one, fun p _ _ _ r h => by simpa using h g hg⟩
    | one => exact ⟨0, le_rfl, fun p h _ _ r _ => by simp [h]⟩
    | inv g _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      exact ⟨b, hb, fun p h1 hi hm r hs => (hi g).trans_le (h p h1 hi hm r hs)⟩
    | mul g h _ _ ih jh =>
      obtain ⟨b, hb, hb'⟩ := ih
      obtain ⟨c, hc, hc'⟩ := jh
      exact ⟨b + c, add_nonneg hb hc, fun p h1 hi hm r hs => by
        rw [add_mul]; exact (hm g h).trans (add_le_add (hb' p h1 hi hm r hs) (hc' p h1 hi hm r hs))⟩
  choose B hB hword using hword
  let C := (∑ q ∈ Q, B q) + 1
  have hp : 0 < C := by dsimp [C]; positivity [Finset.sum_nonneg fun i (_ : i ∈ Q) => hB i]
  refine ⟨ε / C, div_pos hε hp, fun p h1 hi hm hs q hq => ?_⟩
  have hlt : B q < C := by
    dsimp [C]; linarith [Finset.single_le_sum (fun i (_ : i ∈ Q) => hB i) hq]
  exact (hword q p h1 hi hm _ hs).trans_lt ((mul_lt_mul_of_pos_right hlt (div_pos hε hp)).trans_eq
    (by rw [mul_comm, div_mul_cancel₀ _ hp.ne']))

section
variable {G : Type u} [Group G] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : G →* (E ≃ₗᵢ[ℂ] E))

private noncomputable abbrev fixedSpace : Submodule ℂ E :=
  Representation.invariants (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (operators ρ))

private theorem closed_fixedSpace : IsClosed ((fixedSpace ρ : Submodule ℂ E) : Set E) := by
  change IsClosed {x : E | ∀ g, ρ g x = x}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (ρ g).continuous continuous_id

private theorem stable_perp {v : E} (hv : v ∈ (fixedSpace ρ)ᗮ) (g : G) :
    ρ g v ∈ (fixedSpace ρ)ᗮ := by
  intro w hw
  rw [← (show ρ g w = w from hw g), (ρ g).inner_map_map]
  exact hv w hw

private noncomputable def perpRep : G →* ((fixedSpace ρ)ᗮ ≃ₗᵢ[ℂ] (fixedSpace ρ)ᗮ) where
  toFun g :=
    { toFun := fun v => ⟨ρ g v, stable_perp ρ v.property g⟩
      invFun := fun v => ⟨ρ g⁻¹ v, stable_perp ρ v.property g⁻¹⟩
      left_inv := fun v => Subtype.ext (by
        change ρ g⁻¹ (ρ g v) = _; rw [map_inv]; exact (ρ g).symm_apply_apply _)
      right_inv := fun v => Subtype.ext (by
        change ρ g (ρ g⁻¹ v) = _; rw [map_inv]; exact (ρ g).apply_symm_apply _)
      map_add' := fun x y => Subtype.ext ((ρ g).map_add x y)
      map_smul' := fun r x => Subtype.ext ((ρ g).map_smul r x)
      norm_map' := fun x => (ρ g).norm_map x }
  map_one' := by ext v; change ρ 1 _ = _; rw [map_one]; rfl
  map_mul' g h := by ext v; change ρ (g*h) _ = _; rw [map_mul]; rfl

private theorem displacement_inv (g : G) (v : E) : ‖ρ g⁻¹ v - v‖ = ‖ρ g v - v‖ := by
  rw [map_inv, ← (ρ g).norm_map ((ρ g)⁻¹ v - v), map_sub]
  change ‖ρ g ((ρ g).symm v) - ρ g v‖ = _
  rw [(ρ g).apply_symm_apply, norm_sub_rev]

private theorem displacement_mul (g h : G) (v : E) :
    ‖ρ (g*h) v - v‖ ≤ ‖ρ g v - v‖ + ‖ρ h v - v‖ := by
  rw [map_mul]
  change ‖ρ g (ρ h v) - v‖ ≤ _
  calc _ ≤ ‖ρ g (ρ h v) - ρ g v‖ + ‖ρ g v - v‖ := by
             simpa only [dist_eq_norm] using dist_triangle (ρ g (ρ h v)) (ρ g v) v
       _ = _ := by rw [← map_sub, (ρ g).norm_map, add_comm]

end

private theorem generator_pair {G : Type u} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hT : KazhdanPropertyT.{u, v} G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (z : E), ‖z‖ = 1 →
      (∀ s ∈ S, ‖ρ s z - z‖ ≤ δ) → ∃ w : E, w ≠ 0 ∧ ∀ g : G, ρ g w = w := by
  obtain ⟨Q, ε, hε, hpair⟩ := hT
  obtain ⟨δ, hδ, hd⟩ := transfer_displacement S Q hgen hε
  refine ⟨δ, hδ, fun E _ _ _ ρ z hz h => hpair E ρ ⟨z, hz, ?_⟩⟩
  exact hd (fun g => ‖ρ g z - z‖) (by simp) (fun g => displacement_inv ρ g z)
    (fun g h => displacement_mul ρ g h z) h

private theorem laplacian_kills_fixed {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : Finset G) {w : E}
    (hw : w ∈ fixedSpace ρ) : evaluate ρ (OnPropertyT.Laplacian S) w = 0 := by
  rw [evaluate_laplacian, sub_apply, ContinuousLinearMap.natCast_apply, sum_apply]
  change S.card • w - ∑ s ∈ S, ρ s w = 0
  simp only [show ∀ s, ρ s w = w from hw, Finset.sum_const, sub_self]

private theorem uniform_operator_gap {G : Type u} [Group G] (S : Finset G)
    (hS : (S : Set G)⁻¹ = S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hT : KazhdanPropertyT.{u, v} G) : ∃ κ : ℝ, 0 < κ ∧
      ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (x : E), let T := evaluate ρ (OnPropertyT.Laplacian S)
        κ * (⟪T x, x⟫_ℂ).re ≤ (⟪T (T x), x⟫_ℂ).re := by
  obtain ⟨δ, hδ, hk⟩ := generator_pair S hgen hT
  let κ := δ ^ 2 / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, ?_⟩
  intro E _ _ _ ρ x T
  let F := fixedSpace ρ
  have hF : IsClosed (F : Set E) := closed_fixedSpace ρ
  let z := F.starProjection x
  have hz : z ∈ F := F.starProjection_apply_mem x
  let y := x - z
  have hy : y ∈ Fᗮ := F.sub_starProjection_mem_orthogonal x
  have hself : IsSelfAdjoint T := laplacian_selfAdjoint ρ S hS
  have hTz : T z = 0 := laplacian_kills_fixed ρ S hz
  have hTy : T y = T x := by simp [y, map_sub, hTz]
  have hEq : ⟪T x, y⟫_ℂ = ⟪T x, x⟫_ℂ := by
    rw [inner_sub_right, show ⟪T x, z⟫_ℂ = ⟪x, T z⟫_ℂ from hself.isSymmetric x z, hTz,
      inner_zero_right, sub_zero]
  rw [show ⟪T (T x), x⟫_ℂ = ⟪T x, T x⟫_ℂ from hself.isSymmetric _ _]
  change κ * RCLike.re ⟪T x, x⟫_ℂ ≤ RCLike.re ⟪T x, T x⟫_ℂ
  rw [inner_self_eq_norm_sq, ← hEq, ← hTy]
  by_cases h0 : y = 0
  · simp [h0]
  let w : Fᗮ := ⟨y, hy⟩
  have hw : w ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hmove : ∃ s ∈ S, δ * ‖y‖ < ‖ρ s y - y‖ := by
    by_contra! hn
    let c : ℂ := (↑‖w‖)⁻¹
    have hnear (s) (hs : s ∈ S) : ‖perpRep ρ s (c • w) - c • w‖ ≤ δ := by
      rw [map_smul, ← smul_sub, norm_smul]
      change ‖((↑‖y‖ : ℂ)⁻¹)‖ * ‖ρ s y - y‖ ≤ δ
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y), ← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr (hn s hs)
    obtain ⟨a, ha, hfix⟩ := hk Fᗮ (perpRep ρ) (c • w) (norm_smul_inv_norm hw) hnear
    apply ha
    apply Subtype.ext
    change (a : E) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact a.property a.val (fun g => congrArg Subtype.val (hfix g))
  obtain ⟨s, hs, hm⟩ := hmove
  have he := laplacian_energy ρ S y
  change 2 * RCLike.re ⟪T y, y⟫_ℂ = _ at he
  have hco : κ * ‖y‖ ^ 2 ≤ RCLike.re ⟪T y, y⟫_ℂ := by
    have hsq := sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg y)) (norm_nonneg _) |>.mpr hm.le
    have hs' := Finset.single_le_sum (f := fun i => ‖ρ i y - y‖ ^ 2) (fun i _ => sq_nonneg _) hs
    dsimp only [κ]; nlinarith only [hsq, hs', he]
  have hcs := (RCLike.re_le_norm ⟪T y, y⟫_ℂ).trans (norm_inner_le_norm (T y) y)
  have hlin : κ * ‖y‖ ≤ ‖T y‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h0)
    nlinarith only [hco.trans hcs]
  calc _ ≤ κ * (‖T y‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs hκ.le
       _ = ‖T y‖ * (κ * ‖y‖) := by ring
       _ ≤ ‖T y‖ ^ 2 := by rw [sq]; gcongr

/-! ### Separation at an order unit -/

private theorem orderUnit_separate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) {e b : V} (he : e ∈ C)
    (hunit : ∀ x : V, ∃ r : ℝ, 0 ≤ r ∧ r • e + x ∈ C) (hb : b ∉ C) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ e = 1 ∧ φ b ≤ 0 ∧ ∀ x ∈ C, 0 ≤ φ x := by
  have hneg : -e ∉ C := by
    intro hn
    obtain ⟨r, hr, h⟩ := hunit b
    exact hb (by simpa using C.add_mem (C.smul_mem hr hn) h)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hneg (by simp)
  let D := C ⊔ PointedCone.hull ℝ {(-b)}
  have hD : -e ∉ D := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    rcases ht.eq_or_lt with rfl | ht
    · simp only [zero_smul, add_zero] at hxy
      exact hneg (hxy ▸ hx)
    · apply hb ((C.smul_mem_iff ht).mp ?_)
      rw [smul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hxy
      simpa [hxy] using C.add_mem he hx
  let f : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton e 1 he0
  let u : f.domain := ⟨e, Submodule.mem_span_singleton_self _⟩
  have hfu : f u = 1 := LinearPMap.mkSpanSingleton_apply ℝ ℝ _ _
  have hnon : ∀ x : f.domain, (x : V) ∈ D → 0 ≤ f x := by
    intro x hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.property
    have hx' : r • u = x := Subtype.ext hr
    rw [← hx', f.map_smul, hfu, smul_eq_mul, mul_one]
    by_contra! hn
    apply hD
    have hr' : (-r) • -e ∈ D := by simpa [hr] using hx
    exact (D.smul_mem_iff (neg_pos.mpr hn)).mp hr'
  have hsub : C ≤ D := le_sup_left
  have hdense : ∀ y, ∃ x : f.domain, (x : V) + y ∈ D := by
    intro y
    obtain ⟨r, _, hr⟩ := hunit y
    exact ⟨r • u, hsub hr⟩
  obtain ⟨φ, hφ, hpos⟩ := riesz_extension D f hnon hdense
  refine ⟨φ, (hφ u).trans hfu, ?_, fun x hx => hpos x (hsub hx)⟩
  have hright : PointedCone.hull ℝ {-b} ≤ D := le_sup_right
  have h := hpos (-b) (hright (PointedCone.mem_hull_singleton.mpr ⟨1, zero_le_one, one_smul ℝ _⟩))
  simpa using h

/-! ### Exponentials of positive kernels -/

section

open Matrix Filter
open scoped MatrixOrder Topology

private theorem psd_entrywise_exp {I : Type*} {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Real.exp (A i j)).PosSemidef := by
  let P (n : ℕ) : Matrix I I ℝ := .of fun i j => (A i j) ^ n
  have hP (n : ℕ) : (P n).PosSemidef := by
    induction n with
    | zero =>
      simpa [P, Matrix.vecMulVec] using posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ))
    | succ n ih =>
      exact (show P (n + 1) = (P n).hadamard A by ext; simp [P, pow_succ]) ▸ ih.hadamard hA
  let t (n : ℕ) := (n.factorial : ℝ)⁻¹ • P n
  have ht (n : ℕ) : (t n).PosSemidef := (hP n).smul (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)
  have hlim : HasSum t (Matrix.of fun i j => Real.exp (A i j)) := by
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    simpa [t, P, Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (A i j)
  exact Matrix.nonneg_iff_posSemidef.mp (ge_of_tendsto' hlim (fun s =>
    Finset.sum_nonneg (fun n (_ : n ∈ s) => (ht n).nonneg)))

private theorem schoenberg_kernel {I : Type*} (D : Matrix I I ℝ) (a : I → ℝ)
    (h : (Matrix.of fun i j => a i + a j - D i j).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j => Real.exp (-t * D i j)).PosSemidef := by
  let u (i : I) := Real.exp (-t * a i)
  have hG := psd_entrywise_exp (h.smul ht)
  have hR := Matrix.posSemidef_vecMulVec_self_star u
  convert hG.hadamard hR using 1
  ext i j
  simp [Matrix.hadamard_apply, Matrix.vecMulVec, u, ← Real.exp_add]
  ring_nf

end

/-! ### Sums of squares in the real group ring -/

section

variable {G : Type*} [Group G]

private noncomputable local instance groupStarRing : StarRing (MonoidAlgebra ℝ G) where
  star := groupRingInvolution
  star_add := MonoidAlgebra.mapDomain_add _
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [groupRingInvolution]
    | add x y hx hy => simp_all [groupRingInvolution, MonoidAlgebra.mapDomain_add]
    | single => simp [groupRingInvolution]
  star_mul x y := by
    change groupRingInvolution (x * y) = groupRingInvolution y * groupRingInvolution x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [groupRingInvolution]
    | add x z hx hz => simp_all [groupRingInvolution, add_mul, mul_add, MonoidAlgebra.mapDomain_add]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [groupRingInvolution]
      | add y z hy hz =>
        simp_all [groupRingInvolution, mul_add, add_mul, MonoidAlgebra.mapDomain_add]
      | single k s => simp [groupRingInvolution, MonoidAlgebra.single_mul_single, mul_comm r s]

private local instance groupStarModule : StarModule ℝ (MonoidAlgebra ℝ G) where
  star_smul := MonoidAlgebra.mapDomain_smul _

private noncomputable abbrev cone (G : Type*) [Group G] : PointedCone ℝ (MonoidAlgebra ℝ G) :=
  PointedCone.hull ℝ (Set.range fun x : MonoidAlgebra ℝ G => star x * x)

private theorem sq_mem (x : MonoidAlgebra ℝ G) : star x * x ∈ cone G :=
  PointedCone.subset_hull ⟨x, rfl⟩

private theorem q_scale (r : ℝ) (x : MonoidAlgebra ℝ G) :
    star (r • x) * (r • x) = r ^ 2 • (star x * x) := by
  simp [star_smul, smul_smul, sq]

-- A repeated witness can be merged with its duplicate by scaling by √2.
private theorem insert_square (s : Finset (MonoidAlgebra ℝ G)) (a : MonoidAlgebra ℝ G) :
    ∃ t : Finset (MonoidAlgebra ℝ G),
      ∑ x ∈ t, star x * x = star a * a + ∑ x ∈ s, star x * x := by
  classical
  by_cases ha : a ∈ s
  · have h := Finset.sum_erase_add (f := fun x : MonoidAlgebra ℝ G => star x * x) s ha
    obtain ⟨t, ht⟩ := insert_square (s.erase a) (√2 • a)
    refine ⟨t, ?_⟩
    rw [ht, q_scale, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← h]
    rw [two_smul]
    abel
  · exact ⟨insert a s, Finset.sum_insert ha⟩
termination_by s.card
decreasing_by classical exact Finset.card_erase_lt_of_mem ha

private theorem finset_squares_of_cone {b : MonoidAlgebra ℝ G} (hb : b ∈ cone G) :
    ∃ t : Finset (MonoidAlgebra ℝ G), b = ∑ x ∈ t, groupRingInvolution x * x := by
  classical
  obtain ⟨c, hs, hc, rfl⟩ := PointedCone.mem_hull_set.mp hb
  change ∃ t, (∑ x ∈ c.support, c x • x) = ∑ x ∈ t, star x * x
  suffices ∀ s : Finset (MonoidAlgebra ℝ G), (s : Set (MonoidAlgebra ℝ G)) ⊆
      Set.range (fun x : MonoidAlgebra ℝ G => star x * x) →
      ∃ t : Finset (MonoidAlgebra ℝ G), (∑ x ∈ s, c x • x) = ∑ x ∈ t, star x * x from this _ hs
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨∅, rfl⟩
  | @insert x s hx ih =>
    intro hs'
    obtain ⟨t, ht⟩ := ih (fun y hy => hs' (Finset.mem_insert_of_mem hy))
    obtain ⟨q, hq⟩ := hs' (Finset.mem_insert_self x s)
    obtain ⟨t', ht'⟩ := insert_square t (√(c x) • q)
    refine ⟨t', ?_⟩
    change star q * q = x at hq
    rw [Finset.sum_insert hx, ht, ht', q_scale, Real.sq_sqrt (hc x), hq]

private noncomputable abbrev U (g : G) := MonoidAlgebra.of ℝ G g
private noncomputable abbrev d (g : G) : MonoidAlgebra ℝ G := 1 - U g
private noncomputable def q (g : G) : MonoidAlgebra ℝ G := star (d g) * d g

private theorem star_U (g : G) : star (U g) = U g⁻¹ := MonoidAlgebra.mapDomain_single

private theorem q_formula (g : G) : q g = 2 - (U g + U g⁻¹) := by
  simp only [q, d, star_sub, star_one, star_U, sub_mul, mul_sub, one_mul, mul_one,
    U, ← map_mul, inv_mul_cancel, map_one]
  rw [show (2 : MonoidAlgebra ℝ G) = 1 + 1 by norm_num]
  abel

private theorem q_mul_bound (g h : G) :
    (2 : ℝ) • (q g + q h) - q (g * h) ∈ cone G := by
  let b := U g * d h
  have hgh : d (g * h) = d g + b := by simp [b, d, U, map_mul, mul_sub]
  have hb : star b * b = q h := by
    have hinv : star (U g) * U g = 1 := by rw [star_U, U, U, ← map_mul, inv_mul_cancel, map_one]
    change star (U g * d h) * (U g * d h) = _
    rw [star_mul, mul_assoc, ← mul_assoc (star (U g)), hinv, one_mul, q]
  convert sq_mem (d g - b) using 1
  rw [← hb]
  unfold q
  rw [hgh, two_smul]
  generalize d g = a
  simp only [star_add, star_sub]
  noncomm_ring

private theorem double_laplacian (S : Finset G) (hS : (S : Set G)⁻¹ = S) :
    (2 : ℝ) • OnPropertyT.Laplacian S = ∑ s ∈ S, q s := by
  have hi : ∑ s ∈ S, U s⁻¹ = ∑ s ∈ S, U s := by
    refine Finset.sum_equiv (Equiv.inv G) (fun i => ?_) (fun _ _ => rfl)
    change i ∈ (S : Set G) ↔ i ∈ (S : Set G)⁻¹
    rw [hS]
  simp_rw [q_formula]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hi, Finset.sum_const, two_smul]
  simp only [OnPropertyT.Laplacian, Nat.card_eq_fintype_card, Fintype.card_coe, U,
    nsmul_eq_mul]
  noncomm_ring

private theorem word_square_bound (S : Finset G) (hS : (S : Set G)⁻¹ = S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ r : ℝ, 0 ≤ r ∧ r • OnPropertyT.Laplacian S - q g ∈ cone G := by
  classical
  have hg : g ∈ Subgroup.closure (S : Set G) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨2, by norm_num, ?_⟩
    rw [double_laplacian S hS, ← Finset.sum_erase_add _ q (show x ∈ S from hx),
      add_sub_cancel_right]
    exact (cone G).sum_mem fun i _ => sq_mem (d i)
  | one =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [q, d, U, map_one, sub_self, star_zero, zero_mul, zero_smul]
    exact (cone G).zero_mem
  | inv x _ hx => simpa [q_formula, add_comm] using hx
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    refine ⟨2 * (r + s), by positivity, ?_⟩
    convert (cone G).add_mem ((cone G).smul_mem (show (0 : ℝ) ≤ 2 by norm_num)
      ((cone G).add_mem hx hy)) (q_mul_bound x y) using 1
    module

private noncomputable abbrev aug : MonoidAlgebra ℝ G →ₐ[ℝ] ℝ :=
  Bialgebra.counitAlgHom ℝ (MonoidAlgebra ℝ G)

private noncomputable def centered : MonoidAlgebra ℝ G →ₗ[ℝ] MonoidAlgebra ℝ G where
  toFun x := x + star x - aug x • 2
  map_add' x y := by simp only [star_add, map_add, add_smul]; abel
  map_smul' r x := by simp [star_smul, smul_sub, smul_add, smul_smul]

private theorem centered_U (g : G) : centered (U g) = -q g := by
  change U g + star (U g) - aug (U g) • 2 = _
  rw [star_U, q_formula]
  simp [aug, MonoidAlgebra.of_apply, U]

private theorem centered_bound (S : Finset G) (hS : (S : Set G)⁻¹ = S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : MonoidAlgebra ℝ G) :
    ∃ r : ℝ, 0 ≤ r ∧ r • OnPropertyT.Laplacian S + centered x ∈ cone G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add x y hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    refine ⟨r + s, add_nonneg hr hs, ?_⟩
    simpa only [map_add, add_smul, add_add_add_comm] using (cone G).add_mem hx hy
  | single g c =>
    have hsingle : MonoidAlgebra.single g c = c • U g := by
      simp only [U, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, centered.map_smul, centered_U, smul_neg]
    rcases le_total c 0 with hc | hc
    · refine ⟨0, le_rfl, ?_⟩
      simpa only [zero_smul, zero_add, neg_smul, q] using
        (cone G).smul_mem (neg_nonneg.mpr hc) (sq_mem (d g))
    · obtain ⟨r, hr, hg⟩ := word_square_bound S hS hgen g
      refine ⟨c * r, mul_nonneg hc hr, ?_⟩
      rw [← sub_eq_add_neg, ← smul_smul, ← smul_sub]
      exact (cone G).smul_mem hc hg

private theorem laplacian_orderUnit (S : Finset G) (hS : (S : Set G)⁻¹ = S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {x : MonoidAlgebra ℝ G}
    (hx : IsSelfAdjoint x) (haug : aug x = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r • OnPropertyT.Laplacian S + x ∈ cone G := by
  obtain ⟨r, hr, h⟩ := centered_bound S hS hgen x
  have hcenter : centered x = x + x := by
    change x + star x - aug x • 2 = x + x
    rw [hx.star_eq, haug, zero_smul, sub_zero]
  rw [hcenter] at h
  refine ⟨(1 / 2) * r, by positivity, ?_⟩
  convert (cone G).smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) h using 1
  module

private noncomputable def symAug (G : Type*) [Group G] : Submodule ℝ (MonoidAlgebra ℝ G) where
  carrier := {x | IsSelfAdjoint x ∧ aug x = 0}
  zero_mem' := ⟨IsSelfAdjoint.zero _, map_zero _⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  smul_mem' r _ hx := ⟨(IsSelfAdjoint.all r).smul hx.1, by rw [map_smul, hx.2, smul_zero]⟩

private theorem laplacian_mem_symAug (S : Finset G) (hS : (S : Set G)⁻¹ = S) :
    OnPropertyT.Laplacian S ∈ symAug G := by
  constructor
  · rw [isSelfAdjoint_iff]
    have hd := congrArg star (double_laplacian S hS)
    have hs (g : G) : star (q g) = q g := by simp only [q, star_mul, star_star]
    simp only [star_smul, star_trivial, star_sum, hs] at hd
    rw [← double_laplacian S hS] at hd
    exact (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)) hd
  · simp [OnPropertyT.Laplacian, aug, Nat.card_eq_fintype_card]

private noncomputable def augLap (S : Finset G) (hS : (S : Set G)⁻¹ = S) : symAug G :=
  ⟨OnPropertyT.Laplacian S, laplacian_mem_symAug S hS⟩

private noncomputable def augLapSq (S : Finset G) (hS : (S : Set G)⁻¹ = S) : symAug G :=
  ⟨OnPropertyT.Laplacian S ^ 2, (augLap S hS).property.1.pow 2, by
    rw [map_pow, show aug (OnPropertyT.Laplacian S) = 0 from (augLap S hS).property.2]; norm_num⟩

private theorem certificate_of_dual_gap (S : Finset G) (hS : (S : Set G)⁻¹ = S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ φ : symAug G →ₗ[ℝ] ℝ, φ (augLap S hS) = 1 →
      (∀ x : symAug G, (x : MonoidAlgebra ℝ G) ∈ cone G → 0 ≤ φ x) → κ ≤ φ (augLapSq S hS)) :
    ∃ Λ : ℝ, Λ > 0 ∧ ∃ ξ : Finset (MonoidAlgebra ℝ G),
      OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
        ∑ x ∈ ξ, groupRingInvolution x * x := by
  let C := PointedCone.comap (symAug G).subtype (cone G)
  have he : augLap S hS ∈ C := by
    change OnPropertyT.Laplacian S ∈ cone G
    apply ((cone G).smul_mem_iff (show (0 : ℝ) < 2 by norm_num)).mp
    rw [double_laplacian S hS]
    exact (cone G).sum_mem fun i _ => sq_mem (d i)
  have hu (x : symAug G) : ∃ r : ℝ, 0 ≤ r ∧ r • augLap S hS + x ∈ C :=
    laplacian_orderUnit S hS hgen x.property.1 x.property.2
  refine ⟨κ / 2, by positivity, finset_squares_of_cone ?_⟩
  change augLapSq S hS - (κ / 2) • augLap S hS ∈ C
  by_contra hn
  obtain ⟨φ, hφ, hval, hpos⟩ := orderUnit_separate C he hu hn
  rw [map_sub, map_smul, hφ, smul_eq_mul, mul_one] at hval
  linarith [hgap φ hφ hpos]

private theorem aug_star (x : MonoidAlgebra ℝ G) : aug (star x) = aug x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => change aug (star (U g)) = aug (U g); rw [star_U]; simp [aug, U]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]
  | smul r x hx => simp only [star_smul, star_trivial, map_smul, hx]

private noncomputable def functional (φ : symAug G →ₗ[ℝ] ℝ) : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ :=
  φ.comp (centered.codRestrict _ (fun x => by
    change IsSelfAdjoint (x + star x - aug x • 2) ∧ aug (x + star x - aug x • 2) = 0
    constructor
    · simp [isSelfAdjoint_iff, star_smul, add_comm]
    · simp only [map_sub, map_add, map_smul, aug_star, map_ofNat, smul_eq_mul]; ring))

private theorem functional_aug (φ : symAug G →ₗ[ℝ] ℝ) (x : symAug G) :
    functional φ x = 2 * φ x := by
  have h : centered x = x.val + x.val := by
    change x.val + star x.val - aug x.val • 2 = _
    rw [x.property.1.star_eq, x.property.2, zero_smul, sub_zero]
  change φ ⟨_, _⟩ = _
  calc _ = φ (x + x) := congrArg φ (Subtype.ext h)
       _ = _ := by rw [map_add]; ring

private theorem functional_one (φ : symAug G →ₗ[ℝ] ℝ) : functional φ 1 = 0 := by
  change φ ⟨_, _⟩ = 0
  convert φ.map_zero using 2
  apply Subtype.ext
  change 1 + star (1 : MonoidAlgebra ℝ G) - aug 1 • 2 = 0
  simp; norm_num

private theorem functional_star (φ : symAug G →ₗ[ℝ] ℝ) (x : MonoidAlgebra ℝ G) :
    functional φ (star x) = functional φ x := by
  apply congrArg φ
  apply Subtype.ext
  change star x + star (star x) - aug (star x) • 2 = _
  simp only [star_star, aug_star, add_comm (star x) x]; rfl

private theorem gram_psd (φ : symAug G →ₗ[ℝ] ℝ)
    (hφ : ∀ x : symAug G, (x : MonoidAlgebra ℝ G) ∈ cone G → 0 ≤ φ x) :
    (Matrix.of fun i j : G => functional φ (star (d i) * d j)).PosSemidef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← functional_star φ (star (d j) * d i), star_mul, star_star]
  · intro v
    let z := v.sum fun i r => r • d i
    have hz : aug z = 0 := by simp [z, map_finsuppSum, d, aug, U]
    let w : symAug G := ⟨star z * z, ⟨by simp only [isSelfAdjoint_iff, star_mul, star_star],
      by rw [map_mul, hz, mul_zero]⟩⟩
    have hw := hφ w (sq_mem z)
    have hpos : 0 ≤ functional φ (star z * z) :=
      (functional_aug φ w).symm ▸ mul_nonneg (by norm_num) hw
    change 0 ≤ v.sum (fun i a => v.sum (fun j b => star a * functional φ (star (d i) * d j) * b))
    simp only [z, star_finsuppSum, Pi.star_apply, Finsupp.sum_mul, Finsupp.mul_sum,
      map_finsuppSum, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul] at hpos
    rw [Finsupp.sum_comm] at hpos
    simpa only [star_trivial, mul_assoc, mul_left_comm, mul_comm] using hpos

private theorem positive_exponential (φ : symAug G →ₗ[ℝ] ℝ)
    (hφ : ∀ x : symAug G, (x : MonoidAlgebra ℝ G) ∈ cone G → 0 ≤ φ x) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j : G => Real.exp (t * functional φ (U (i⁻¹ * j)))).PosSemidef := by
  let D : Matrix G G ℝ := .of fun i j => -functional φ (U (i⁻¹ * j))
  let a (i : G) := -functional φ (U i)
  have hc : (Matrix.of fun i j => a i + a j - D i j) =
      Matrix.of fun i j : G => functional φ (star (d i) * d j) := by
    ext i j
    simp only [Matrix.of_apply, a, D, d, star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one,
      map_sub, functional_one, ← map_mul (MonoidAlgebra.of ℝ G), star_U]
    have hinv := functional_star φ (U i)
    rw [star_U] at hinv
    simp only [U] at hinv ⊢
    linarith
  have h := schoenberg_kernel D a (hc ▸ gram_psd φ hφ) ht
  simpa only [D, Matrix.of_apply, neg_mul_neg] using h

private noncomputable def coeffEval (f : G → ℝ) : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ f).comp (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem coeffEval_U (f : G → ℝ) (g : G) : coeffEval f (U g) = f g := by
  change (Finsupp.linearCombination ℝ f) (Finsupp.single g 1) = f g
  simp

private theorem coeffEval_one (x : MonoidAlgebra ℝ G) : coeffEval (fun _ => 1) x = aug x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => change coeffEval _ (U g) = _; rw [coeffEval_U]; simp [aug]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

private theorem derivative_at_zero (F : MonoidAlgebra ℝ G →ₗ[ℝ] ℝ) (x : MonoidAlgebra ℝ G) :
    HasDerivAt (fun t : ℝ => coeffEval (fun g => Real.exp (t * F (U g))) x) (F x) 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change HasDerivAt (fun t : ℝ => coeffEval _ (U g)) (F (U g)) 0
    simp only [coeffEval_U]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (F (U g))).exp
  | add x y hx hy => simpa only [map_add] using hx.fun_add hy
  | smul r x hx => simpa only [map_smul, smul_eq_mul] using hx.const_mul r

private theorem coeffEval_matrixCoefficient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (v : E) (f : G → ℝ) (hf : ∀ g, (⟪v, ρ g v⟫_ℂ).re = f g)
    (x : MonoidAlgebra ℝ G) : coeffEval f x = (⟪v, evaluate ρ x v⟫_ℂ).re := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change coeffEval f (U g) = _
    rw [coeffEval_U]
    simpa [evaluate, operators] using (hf g).symm
  | add x y hx hy => simp only [map_add, add_apply, inner_add_right, Complex.add_re, hx, hy]
  | smul r x hx =>
    rw [map_smul, map_smul, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) r (evaluate ρ x v),
      inner_smul_real_right, Complex.smul_re, hx]

private theorem fg_small {G : Type*} [Group G] (hFG : Group.FG G) : Small.{v} G := by
  obtain ⟨α, _, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hFG
  exact small_of_injective (Function.injective_surjInv hp)

private theorem unitary_coefficient_small {G : Type u} [Group G] [Small.{v} G] (f : G → ℝ)
    (hK : (Matrix.of fun i j : G => f (i⁻¹ * j)).PosSemidef) :
    ∃ (E : Type v) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (w : E), ∀ g, (⟪w, ρ g w⟫_ℂ).re = f g := by
  let e : Shrink.{v} G ≃* G := Shrink.mulEquiv
  obtain ⟨E, _, _, _, ρ, w, hw⟩ := unitary_coefficient (fun g => f (e g)) (by
    convert hK.submatrix (e : Shrink.{v} G → G) using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, map_mul, map_inv])
  exact ⟨E, inferInstance, inferInstance, inferInstance, ρ.comp e.symm.toMonoidHom, w, fun g => by
    simpa using hw (e.symm g)⟩

private theorem certificate_of_kazhdan {G : Type u} [Group G] (S : Finset G)
    (hFG : Group.FG G) (hS : (S : Set G)⁻¹ = S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hT : KazhdanPropertyT.{u, v} G) : ∃ Λ : ℝ, Λ > 0 ∧ ∃ ξ : Finset (MonoidAlgebra ℝ G),
      OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
        ∑ x ∈ ξ, groupRingInvolution x * x := by
  have hsmall : Small.{v} G := fg_small hFG
  obtain ⟨κ, hκ, hgap⟩ := uniform_operator_gap S hS hgen hT
  apply certificate_of_dual_gap S hS hgen hκ
  intro φ hn hφ
  let F := functional φ
  let Δ := OnPropertyT.Laplacian S
  let X := Δ ^ 2 - κ • Δ
  let m (t : ℝ) := coeffEval (fun g => Real.exp (t * F (U g))) X
  have h0 : m 0 = 0 := by
    simp only [m, zero_mul, Real.exp_zero, coeffEval_one, X, map_sub, map_pow, map_smul]
    rw [show aug Δ = 0 from (augLap S hS).property.2]; simp
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ m t := by
    let f (g : G) := Real.exp (t * F (U g))
    obtain ⟨E, _, _, _, ρ, v, hρ⟩ :=
      unitary_coefficient_small.{u, v} f (positive_exponential φ hφ ht.le)
    have he := hgap E ρ v
    let T := evaluate ρ Δ
    change κ * RCLike.re ⟪T v, v⟫_ℂ ≤ RCLike.re ⟪T (T v), v⟫_ℂ at he
    rw [inner_re_symm (T v) v, inner_re_symm (T (T v)) v] at he
    change 0 ≤ coeffEval f (Δ ^ 2 - κ • Δ)
    rw [map_sub, map_smul, coeffEval_matrixCoefficient ρ v f hρ,
      coeffEval_matrixCoefficient ρ v f hρ, map_pow, sq, mul_apply_eq_comp, smul_eq_mul, sub_nonneg]
    exact he
  -- On the augmentation ideal m vanishes at zero, so positivity for t > 0 bounds its derivative.
  have hF : 0 ≤ F X := by
    apply ge_of_tendsto (derivative_at_zero F X).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 0 ≤ t⁻¹ • (m (0 + t) - m 0)
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (hp t ht)
  have he := functional_aug φ (augLap S hS)
  have he2 := functional_aug φ (augLapSq S hS)
  change F Δ = 2 * φ (augLap S hS) at he
  change F (Δ ^ 2) = 2 * φ (augLapSq S hS) at he2
  rw [hn, mul_one] at he
  change 0 ≤ F (Δ ^ 2 - κ • Δ) at hF
  rw [map_sub, map_smul, he, he2, smul_eq_mul] at hF
  linarith

end

/--
**Ozawa's sum-of-squares characterization of property (T).** Let $G$ be a finitely generated
group with finite symmetric generating set $S \subseteq G$, and let
$\Delta_S = |S| - \sum_{s \in S} s \in \mathbb{R}[G]$ be its group-ring Laplacian. Then $G$ has
Kazhdan's property (T) — witnessed by a Kazhdan pair, so that every unitary representation of $G$
on a complex Hilbert space with an almost invariant unit vector has a nonzero invariant
vector — if and only if there exist $\lambda > 0$ and
$\xi_1, \dots, \xi_k \in \mathbb{R}[G]$ with
$\Delta_S^2 - \lambda \Delta_S = \sum_i \xi_i^* \xi_i$, where $\xi \mapsto \xi^*$ is the
involution extending inversion on $G$.

Source: Narutaka Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*,
Journal of the Institute of Mathematics of Jussieu 15 (2016), 85–90,
[DOI 10.1017/S1474748014000309](https://doi.org/10.1017/S1474748014000309), Main Theorem.
-/
public theorem ozawa_propertyT_iff_sum_of_squares {G : Type*} [Group G]
    (hFG : Group.FG G) (S : Finset G)
    (hS_symm : (S : Set G)⁻¹ = S)
    (hS_gen : Subgroup.closure (S : Set G) = ⊤) :
    KazhdanPropertyT G ↔ ∃ Λ : ℝ, Λ > 0 ∧
      ∃ ξ : Finset (MonoidAlgebra ℝ G),
        OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
          ∑ ξi ∈ ξ, OnPropertyT.groupRingInvolution ξi * ξi := by
  constructor
  · exact certificate_of_kazhdan S hFG hS_symm hS_gen
  · rintro ⟨Λ, hΛ, ξ, hξ⟩
    exact kazhdan_of_certificate hS_symm hS_gen hΛ hξ

end MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT
