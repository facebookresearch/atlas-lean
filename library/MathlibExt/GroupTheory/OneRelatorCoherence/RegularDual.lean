/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.RegularCriterion

/-!
# The algebraic dual of the regular Hilbert representation
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

open MonoidAlgebra TensorProduct Representation

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module ℂ M]

omit [Group G] in
private theorem tensor_form (x : Sq G ⊗[ℂ] M) :
    ∃ (k : ℕ) (A : (Fin k → ℂ) →ₗ[ℂ] M), Function.Injective A ∧
      ∃ f : Fin k → Sq G, x = ∑ i, f i ⊗ₜ[ℂ] A (Pi.single i 1) := by
  classical
  obtain ⟨U, hU, hu⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {x}
    (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hu (Set.mem_singleton x)
  let k := Module.finrank ℂ U
  let e : U ≃ₗ[ℂ] (Fin k → ℂ) := (Module.finBasis ℂ U).equivFun
  let A := U.subtype.comp e.symm.toLinearMap
  refine ⟨k, A, Subtype.val_injective.comp e.symm.injective, ?_⟩
  clear hu
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by simp only [map_add, hu, hv, Pi.add_apply, add_tmul, Finset.sum_add_distrib]⟩
  | tmul u v =>
    refine ⟨fun i => e v i • u, ?_⟩
    have h : (v : M) = ∑ i, e v i • A (Pi.single i 1) := by
      have h' : e v = ∑ i, e v i • (Pi.single i 1 : Fin k → ℂ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      have he : A (e v) = v := by simp [A]
      conv_lhs => rw [← he, h']
      simp only [map_sum, map_smul]
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, h, tmul_sum, smul_tmul]

private def shiftR (g : G) : Sq G →ₗ[ℂ] Sq G :=
  (sqPerm (Equiv.mulRight g⁻¹)).toLinearEquiv.toLinearMap

private theorem shiftR_apply (g : G) (v : Sq G) (x : G) : shiftR g v x = v (x * g⁻¹) := rfl

private def evalTensor (M : Type) [AddCommGroup M] [Module ℂ M] (x : G) :
    Sq G ⊗[ℂ] M →ₗ[ℂ] M := (TensorProduct.lid ℂ M).toLinearMap.comp
      ((lp.evalₗ (𝕜 := ℂ) (fun _ => ℂ) 2 x).rTensor M)

omit [Group G] in
private theorem evalTensor_tmul (x : G) (v : Sq G) (m : M) :
    evalTensor M x (v ⊗ₜ[ℂ] m) = v x • m := rfl

private def deltaReg (a : MonoidAlgebra ℂ G) (ρ : Representation ℂ G M) :
    Sq G ⊗[ℂ] M →ₗ[ℂ] Sq G ⊗[ℂ] M :=
  ∑ g ∈ a.coeff.support, a.coeff g • TensorProduct.map (shiftR g) (ρ g⁻¹)

private theorem deltaReg_inj (a : MonoidAlgebra ℂ G) (ρ : Representation ℂ G M)
    (ha : NoKernel a.coeff.support) : Function.Injective (deltaReg a ρ) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨k, A, hA, f, rfl⟩ := tensor_form y
  let B : G → (Fin k → ℂ) →ₗ[ℂ] M := fun g => a.coeff g • ((ρ g⁻¹).comp A)
  have hB (g : G) (hg : g ∈ a.coeff.support) : Function.Injective (B g) := by
    intro x y h
    have h' : ρ g⁻¹ (A x) = ρ g⁻¹ (A y) := smul_right_injective M
      (Finsupp.mem_support_iff.mp hg) h
    have hh := congrArg (ρ g) h'
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hh
    exact hA hh
  have hf : f = 0 := by
    apply ha _ _ B hB
    intro x
    have hx := congrArg (evalTensor M x) (LinearMap.mem_ker.mp hy)
    simp only [deltaReg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      TensorProduct.map_tmul, evalTensor_tmul, shiftR_apply, map_zero] at hx
    rw [Finset.sum_comm] at hx
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hx
    have h' : (fun i => f i (x * g⁻¹)) =
        ∑ i, f i (x * g⁻¹) • (Pi.single i 1 : Fin k → ℂ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h']
    simp only [B, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp [hf]

private def regularRep (G : Type) [Group G] : Representation ℂ G (Module.Dual ℂ (Sq G)) where
  toFun g := (shiftR g).dualMap
  map_one' := by
    have h : shiftR (1 : G) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply lp.ext
      funext x
      simp [shiftR_apply]
    rw [h]; rfl
  map_mul' g h := by
    have he : shiftR (g * h) = (shiftR h).comp (shiftR g) := by
      apply LinearMap.ext
      intro v
      apply lp.ext
      funext x
      simp only [LinearMap.comp_apply, shiftR_apply, mul_inv_rev, mul_assoc]
    rw [he]; rfl

private abbrev LV (G : Type) [Group G] := (regularRep G).asModule

private theorem rd_single (g : G) (c : ℂ) (f : LV G) (v : Sq G) :
    (regularRep G).asModuleEquiv (single g c • f) v =
      c * (regularRep G).asModuleEquiv f (shiftR g v) := by
  have he : (single g c : MonoidAlgebra ℂ G) = c • MonoidAlgebra.of ℂ G g := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [he, smul_assoc, map_smul]
  have h := asModuleEquiv_symm_map_rho (regularRep G) g ((regularRep G).asModuleEquiv f)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h, LinearEquiv.apply_symm_apply]
  rfl

private theorem regularDual : RegularDual (G := G) (LV G) := by
  refine ⟨(regularRep G).asModuleEquiv.toAddEquiv, fun r f x y hy => ?_⟩
  have h : y = ∑ g ∈ r.coeff.support, r.coeff g • shiftR g x := by
    apply lp.ext
    funext z
    rw [hy, reg, lp.coeFn_sum, Finset.sum_apply]
    rfl
  change (regularRep G).asModuleEquiv (r • f) x = (regularRep G).asModuleEquiv f y
  conv_lhs => rw [← sum_coeff_single r, Finsupp.sum, Finset.sum_smul]
  rw [h, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [rd_single, map_smul, smul_eq_mul]

private theorem solve (a : MonoidAlgebra ℂ G) (ρ : Representation ℂ G M)
    (ha : NoKernel a.coeff.support) (f : M →ₗ[ℂ] LV G) :
    ∃ u : M →ₗ[ℂ] LV G, ∀ m : M, f m =
      ∑ g ∈ a.coeff.support, single g (a.coeff g) • u (ρ g⁻¹ m) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (deltaReg a ρ)
    (LinearMap.ker_eq_bot.mpr (deltaReg_inj a ρ ha))
  let e := (regularRep G).asModuleEquiv
  let F : Sq G ⊗[ℂ] M →ₗ[ℂ] ℂ := TensorProduct.lift (e.toLinearMap.comp f).flip
  let F' := F.comp L
  let u := e.symm.toLinearMap.comp (TensorProduct.curry F').flip
  have hF' (v : Sq G) (m : M) : F' (v ⊗ₜ[ℂ] m) = e (u m) v := by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl
  refine ⟨u, fun m => e.injective (LinearMap.ext fun v => ?_)⟩
  have hh : e (f m) v = F' (deltaReg a ρ (v ⊗ₜ m)) := by
    change F (v ⊗ₜ m) = F ((L ∘ₗ deltaReg a ρ) (v ⊗ₜ m))
    rw [hL]; rfl
  rw [hh, deltaReg, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, hF', smul_eq_mul]
  exact (rd_single _ _ _ _).symm

private theorem reg_delta (a : MonoidAlgebra ℂ G) (x : G) [DecidableEq G] :
    reg a (lp.single 2 1 1) x = a.coeff x := by
  rw [reg, Finset.sum_eq_single x]
  · simp [lp.single_apply]
  · intro g _ hne
    have h : x * g⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h).symm
    simp [lp.single_apply, h]
  · intro h
    rw [not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h), zero_mul]

private theorem lv_faith (a : MonoidAlgebra ℂ G) (h : ∀ y : LV G, a • y = 0) : a = 0 := by
  classical
  obtain ⟨e, he⟩ := regularDual (G := G)
  apply MonoidAlgebra.coeff_injective
  ext x
  let y := e.symm (lp.evalₗ (𝕜 := ℂ) (fun _ => ℂ) 2 x)
  let v : Sq G := lp.single 2 1 1
  have hh := he a y v (regL a v) (regL_apply _ _)
  rw [h, map_zero, show e y = _ from e.apply_symm_apply _] at hh
  change 0 = regL a v x at hh
  rw [regL_apply, reg_delta] at hh
  exact hh.symm

private theorem reg_cancel (a : MonoidAlgebra ℂ G) (ha : NoKernel a.coeff.support)
    (b : MonoidAlgebra ℂ G) (h : b * a = 0) : b = 0 := by
  apply lv_faith
  intro y
  obtain ⟨u, hu⟩ := solve a (Representation.trivial ℂ G ℂ) ha
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight y)
  have h1 := hu 1
  change (1 : ℂ) • y = ∑ g ∈ a.coeff.support, single g (a.coeff g) • u 1 at h1
  rw [one_smul, ← Finset.sum_smul, ← Finsupp.sum, sum_coeff_single] at h1
  rw [h1, smul_smul, h, zero_smul]

section Pair

private def pair (ρ : Representation ℂ G M) (f : M →ₗ[ℂ] LV G) :
    MonoidAlgebra ℂ G →ₗ[ℂ] M →ₗ[ℂ] LV G :=
  Finsupp.linearCombination ℂ (fun g : G =>
    (rep ℂ G (LV G) g) ∘ₗ f ∘ₗ ρ g⁻¹) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap

private theorem pair_single (ρ : Representation ℂ G M) (f : M →ₗ[ℂ] LV G)
    (g : G) (c : ℂ) (m : M) :
    pair ρ f (single g c) m = single g c • f (ρ g⁻¹ m) := by
  simp only [pair, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    coeffLinearEquiv_apply, coeff_single, Finsupp.linearCombination_single, LinearMap.smul_apply,
    rep_apply, MonoidAlgebra.of_apply]
  rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private theorem pair_mul (ρ : Representation ℂ G M) (f : M →ₗ[ℂ] LV G)
    (g : G) (a : MonoidAlgebra ℂ G) (m : M) :
    pair ρ f (single g 1 * a) (ρ g m) = single g (1 : ℂ) • pair ρ f a m := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, LinearMap.add_apply, ha, hb, map_add,
      LinearMap.add_apply, smul_add]
  | single h c =>
    rw [single_mul_single, one_mul, pair_single, pair_single, smul_smul, single_mul_single,
      one_mul, mul_inv_rev, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

private theorem pair_expand (ρ : Representation ℂ G M) (f : M →ₗ[ℂ] LV G)
    (a : MonoidAlgebra ℂ G) (m : M) :
    pair ρ f a m = ∑ g ∈ a.coeff.support, single g (a.coeff g) • f (ρ g⁻¹ m) := by
  conv_lhs => rw [← sum_coeff_single a, Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun g _ => pair_single ρ f g _ _

end Pair

section Extension

variable {n : ℕ} (u : FreeGroup (Fin n)) (m : ℕ)

private theorem injective_fox (i : Fin n)
    (h : NoKernel
      (fox ℂ (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))) i u).coeff.support) :
    Function.Injective (relD ℂ u m) := by
  intro b c he
  refine Subtype.ext (sub_eq_zero.mp (reg_cancel _ h _ ?_))
  rw [sub_mul, sub_eq_zero]
  exact congrFun he i

private theorem pair_extend (a : MonoidAlgebra ℂ G) (ρ : Representation ℂ G M)
    (f : M →ₗ[ℂ] LV G) (Φ : MonoidAlgebra ℂ G →ₗ[ℂ] M →ₗ[ℂ] LV G)
    (hΦ : ∀ (g : G) (b : MonoidAlgebra ℂ G) (x : M),
      Φ (single g 1 * b) (ρ g x) = single g (1 : ℂ) • Φ b x)
    (h : ∀ x, pair ρ f a x = Φ 1 x) (b : MonoidAlgebra ℂ G) (x : M) :
    pair ρ f (b * a) x = Φ b x := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc =>
    rw [add_mul, map_add, LinearMap.add_apply, hb, hc, map_add, LinearMap.add_apply]
  | single g c =>
    have h1 : single g (1 : ℂ) * 1 = single g 1 := mul_one _
    have he : ρ g (ρ g⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have h2 := hΦ g 1 (ρ g⁻¹ x)
    rw [h1, he] at h2
    have h3 := pair_mul ρ f g a (ρ g⁻¹ x)
    rw [he, h, ← h2] at h3
    have h4 : single g c = c • (single g (1 : ℂ)) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h4, smul_mul_assoc, map_smul, LinearMap.smul_apply, h3, map_smul, LinearMap.smul_apply]

-- Injectivity and extension for the Fox map using one derivative with kernel-free shifts.
theorem regular_extension (hm : 0 < m) (i : Fin n)
    (h : NoKernel
      (fox ℂ (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))) i u).coeff.support) :
    Function.Injective (relD ℂ u m) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (MonoidAlgebra ℂ (OneRel (u ^ m))) V),
      RegularDual (G := OneRel (u ^ m)) V ∧
      ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℂ (OneRel (u ^ m))) M] [Module ℂ M]
        [IsScalarTower ℂ (MonoidAlgebra ℂ (OneRel (u ^ m))) M]
        (φ : ((rep ℂ (OneRel (u ^ m)) (relQ₂ ℂ u m)).tprod
          (rep ℂ (OneRel (u ^ m)) M)).asModule →ₗ[MonoidAlgebra ℂ (OneRel (u ^ m))] V),
        ∃ θ : ((rep ℂ (OneRel (u ^ m)) (Fin n → MonoidAlgebra ℂ (OneRel (u ^ m)))).tprod
          (rep ℂ (OneRel (u ^ m)) M)).asModule →ₗ[MonoidAlgebra ℂ (OneRel (u ^ m))] V,
          θ ∘ₗ toLin ((intw ℂ (OneRel (u ^ m)) (relQ₂ ℂ u m) (relD ℂ u m)).rTensor
            (rep ℂ (OneRel (u ^ m)) M)) = φ := by
  classical
  let G := OneRel (u ^ m)
  let R := MonoidAlgebra ℂ G
  refine ⟨injective_fox u m i h, LV G, inferInstance, inferInstance, regularDual, ?_⟩
  intro M _ _ _ _ φ
  let ρ := rep ℂ G M
  let X := (rep ℂ G (relQ₂ ℂ u m)).tprod ρ
  let a := fox ℂ (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))) i u
  let r : R →ₗ[ℂ] relQ₂ ℂ u m :=
    { toFun := fun b => ⟨b * relE ℂ u m, mul_relE_mem ℂ u m b⟩
      map_add' := fun b c => Subtype.ext (add_mul b c _)
      map_smul' := fun c b => Subtype.ext (smul_mul_assoc c b _) }
  let φ₀ := (φ.restrictScalars ℂ).comp X.asModuleEquiv.symm.toLinearMap
  let Φ := (TensorProduct.curry φ₀).comp r
  have hΦ (g : G) (b : R) (x : M) : Φ (single g 1 * b) (ρ g x) = single g (1 : ℂ) • Φ b x := by
    have h1 : r (single g 1 * b) = rep ℂ G (relQ₂ ℂ u m) g (r b) := by
      rw [rep_apply]; exact Subtype.ext (mul_assoc _ _ _)
    have hx : r (single g 1 * b) ⊗ₜ[ℂ] ρ g x = X g (r b ⊗ₜ[ℂ] x) := by
      rw [h1, Representation.tprod_apply, TensorProduct.map_tmul]
    change φ (X.asModuleEquiv.symm (r (single g 1 * b) ⊗ₜ[ℂ] ρ g x)) =
      single g (1 : ℂ) • φ (X.asModuleEquiv.symm (r b ⊗ₜ[ℂ] x))
    rw [hx, asModuleEquiv_symm_map_rho, map_smul, MonoidAlgebra.of_apply]
  obtain ⟨f, hf⟩ := solve a ρ h (Φ 1)
  have he (b : R) (x : M) : pair ρ f (b * a) x = Φ b x :=
    pair_extend a ρ f Φ hΦ (fun x => (pair_expand _ _ _ _).trans (hf x).symm) b x
  let τ : (Fin n → R) ⊗[ℂ] M →ₗ[ℂ] LV G :=
    TensorProduct.lift ((pair ρ f).comp (LinearMap.proj i))
  have hτ (z : Fin n → R) (x : M) : τ (z ⊗ₜ x) = pair ρ f (z i) x := rfl
  let τ' : ((rep ℂ G (Fin n → R)).tprod ρ).IntertwiningMap (rep ℂ G (LV G)) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ τ (fun g y => by
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul z x =>
        rw [Representation.tprod_apply, TensorProduct.map_tmul, hτ, hτ, rep_apply, rep_apply]
        exact pair_mul ρ f g (z i) x)
  let θ := (eqv ℂ G (LV G)).symm.toLinearMap ∘ₗ toLin τ'
  refine ⟨θ, LinearMap.ext fun y => ?_⟩
  obtain ⟨z, rfl⟩ := X.asModuleEquiv.symm.surjective y
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b x =>
    change τ (relD ℂ u m b ⊗ₜ x) = φ₀ (b ⊗ₜ x)
    rw [hτ]
    change pair ρ f (b.val * a) x = _
    rw [he]
    change φ₀ (r b.val ⊗ₜ x) = _
    rw [show r b.val = b from Subtype.ext (mul_relE_of_mem ℂ u m hm b.val b.property)]

end Extension

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
