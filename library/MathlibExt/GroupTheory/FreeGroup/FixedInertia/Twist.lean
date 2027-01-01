/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Cocycles
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RepresentationTheory.Tannaka

/-!
# Permutation twists of crossed maps

Assuming simultaneous interpolation, a finite family of small defect in a group on a
finite free basis admits a real representation whose twist by a finite transitive
permutation action has defect below the untwisted dimension. We first bound the defect
for the regular action of the finite image, then sum over the fibers of the orbit map.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {G I V W Q T : Type} [Group G] [Finite I]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

private theorem defect_surj (w : I → G) (ρ : Representation ℝ G V)
    (σ : Representation ℝ G W) (f : V →ₗ[ℝ] W) (hf : Function.Surjective f)
    (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    defect σ w ≤ defect ρ w := by
  have h : values ρ w ≤ (values σ w).comap (f.compLeft I) := by
    rintro v ⟨d, hd, hv⟩
    exact ⟨f ∘ d, fun x y => by simp only [Function.comp_apply, hd, map_add, he],
      fun i => congrArg f (hv i)⟩
  refine defect_le_of_surjective (f.compLeft I) ?_ h
  intro v
  choose u hu using fun i => hf (v i)
  exact ⟨u, funext hu⟩

private theorem defect_prod (w : I → G) (ρ : Representation ℝ G V)
    (σ : Representation ℝ G W) :
    defect (ρ.prod σ) w ≤ defect ρ w + defect σ w := by
  let f : (values ρ w × values σ w) →ₗ[ℝ] values (ρ.prod σ) w :=
    { toFun := fun p => ⟨fun i => (p.1.val i, p.2.val i), by
        obtain ⟨d, hd, hv⟩ := p.1.property
        obtain ⟨c, hc, hu⟩ := p.2.property
        exact ⟨fun g => (d g, c g), fun x y => Prod.ext (hd x y) (hc x y),
          fun i => Prod.ext (hv i) (hu i)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro p q h
    have e (i) := congrFun (congrArg Subtype.val h) i
    exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (e i)))
      (Subtype.ext (funext fun i => congrArg Prod.snd (e i)))
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod] at hl
  let := Fintype.ofFinite I
  unfold defect
  simp only [Module.finrank_pi_fintype, Module.finrank_prod, Finset.sum_add_distrib]
  omega

-- The slot maps compose on the right, so pullback is a left action.
private def slots (ρ : Representation ℝ G V) (p : G → T → T) (h1 : ∀ t, p 1 t = t)
    (hm : ∀ g h t, p (g * h) t = p h (p g t)) : Representation ℝ G (T → V) where
  toFun g := LinearMap.pi fun t => (ρ g).comp (LinearMap.proj (p g t))
  map_one' := by
    ext v t
    change ρ 1 (v (p 1 t)) = v t
    rw [_root_.map_one, h1]
    rfl
  map_mul' g h := by
    ext v t
    change ρ (g * h) (v (p (g * h) t)) = ρ g (ρ h (v (p h (p g t))))
    rw [_root_.map_mul, hm]
    rfl

private def copies (ρ : Representation ℝ G V) (T : Type) : Representation ℝ G (T → V) :=
  slots ρ (fun _ t => t) (fun _ => rfl) (fun _ _ _ => rfl)

private theorem defect_copies (w : I → G) (ρ : Representation ℝ G V) (T : Type) [Fintype T] :
    defect (copies ρ T) w ≤ Fintype.card T * defect ρ w := by
  let f : (T → values ρ w) →ₗ[ℝ] values (copies ρ T) w :=
    { toFun := fun v => ⟨fun i t => (v t).val i, by
        choose d hd hv using fun t => (v t).property
        exact ⟨fun g t => d t g, fun x y => funext fun t => hd t x y,
          fun i => funext fun t => hv t i⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro v u h
    exact funext fun t => Subtype.ext (funext fun i => congrFun (congrFun
      (congrArg Subtype.val h) i) t)
  have hl := LinearMap.finrank_le_finrank_of_injective hf
  let := Fintype.ofFinite I
  unfold defect
  rw [Nat.mul_sub]
  apply tsub_le_tsub
  · simp [Module.finrank_pi_fintype, mul_left_comm]
  · simpa [Module.finrank_pi_fintype] using hl

variable [Group Q]

private def regularTwist (ρ : Representation ℝ G V) (q : G →* Q) :
    Representation ℝ G (Q → V) :=
  slots ρ (fun g x => x * q g) (by simp) (by simp [mul_assoc])

private def slotSum (Q : Type) [Fintype Q] : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, f x
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a f := by simp [Finset.mul_sum]

private def augmentation (Q : Type) [Group Q] [Fintype Q] :
    Representation ℝ Q (LinearMap.ker (slotSum Q)) :=
  TannakaDuality.FiniteGroup.rightRegular.subrepresentation _ fun x f hf =>
    (Equiv.sum_comp (Equiv.mulRight x) f).trans (show slotSum Q f = 0 from hf)

-- Split off the constant component of a real function by averaging.
private theorem defect_regular [Fintype Q] (w : I → G) (ρ : Representation ℝ G V) (q : G →* Q) :
    defect (regularTwist ρ q) w ≤ defect ρ w + defect (ρ.tprod ((augmentation Q).comp q)) w := by
  classical
  let L := LinearMap.ker (slotSum Q)
  let θ := (augmentation Q).comp q
  let E := TensorProduct.piScalarRight ℝ ℝ V Q
  let F : TensorProduct ℝ V L →ₗ[ℝ] (Q → V) :=
    E.toLinearMap.comp (TensorProduct.map LinearMap.id L.subtype)
  have hF (v : V) (u : L) (x : Q) : F (v ⊗ₜ[ℝ] u) x = u.val x • v := by
    simp [F, E]
  let B : V × TensorProduct ℝ V L →ₗ[ℝ] (Q → V) :=
    { toFun := fun z x => z.1 + F z.2 x
      map_add' := fun p r => by ext; simp [add_add_add_comm]
      map_smul' := fun s p => by ext; simp [smul_add] }
  refine le_trans (defect_surj w (ρ.prod (ρ.tprod θ)) (regularTwist ρ q) B ?_ ?_)
    (defect_prod w ρ _)
  · intro y
    obtain ⟨z, rfl⟩ := E.surjective y
    change E z ∈ LinearMap.range B
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul v f =>
      let c := (∑ x, f x) / (Fintype.card Q : ℝ)
      have hu : (fun x => f x - c) ∈ L := by
        change ∑ x, (f x - c) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hn : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [mul_div_cancel₀ _ hn, sub_self]
      refine ⟨(c • v, v ⊗ₜ[ℝ] (⟨_, hu⟩ : L)), ?_⟩
      ext x
      change c • v + F (v ⊗ₜ[ℝ] (⟨_, hu⟩ : L)) x = E (v ⊗ₜ[ℝ] f) x
      rw [hF]
      simp [E, sub_smul]
  · have he (g : G) (z : TensorProduct ℝ V L) :
        F (ρ.tprod θ g z) = regularTwist ρ q g (F z) := by
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul v u =>
        rw [Representation.tprod_apply, TensorProduct.map_tmul]
        ext x
        change F _ x = ρ g (F (v ⊗ₜ[ℝ] u) (x * q g))
        rw [hF, hF, map_smul]
        rfl
    intro g z
    ext x
    change ρ g z.1 + F (ρ.tprod θ g z.2) x = ρ g (z.1 + F z.2 (x * q g))
    rw [he, map_add]
    rfl

-- On right-pullback slots the change of coordinates at x acts by θ x.
private theorem defect_absorb [Finite Q] (w : I → G) (ρ : Representation ℝ G V)
    (q : G →* Q) (θ : Representation ℝ Q W) :
    defect ((regularTwist ρ q).tprod (θ.comp q)) w ≤
      Module.finrank ℝ W * defect (regularTwist ρ q) w := by
  classical
  let := Fintype.ofFinite Q
  let n := Module.finrank ℝ W
  let b := (Module.finBasis ℝ W).equivFun
  let A := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ W).toMonoidHom.comp θ.asGroupHom
  let e (x : Q) : TensorProduct ℝ V W ≃ₗ[ℝ] (Fin n → V) :=
    (TensorProduct.congr (LinearEquiv.refl ℝ V) ((A x).trans b)).trans
      (TensorProduct.piScalarRight ℝ ℝ V (Fin n))
  let E : TensorProduct ℝ (Q → V) W ≃ₗ[ℝ] (Q → Fin n → V) :=
    (TensorProduct.piLeft ℝ W (fun _ : Q => V)).trans (LinearEquiv.piCongrRight e)
  have hE (v : Q → V) (u : W) (x : Q) (i : Fin n) :
      E (v ⊗ₜ[ℝ] u) x i = b (θ x u) i • v x := by
    change e x (v x ⊗ₜ[ℝ] u) i = _
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    rfl
  let σ := (regularTwist ρ q).tprod (θ.comp q)
  have he (g : G) (z : TensorProduct ℝ (Q → V) W) (x : Q) (i : Fin n) :
      E (σ g z) x i = ρ g (E z (x * q g) i) := by
    induction z using TensorProduct.inductionOn with
    | add a c ha hc => simp only [map_add, Pi.add_apply, ha, hc]
    | tmul v u =>
      unfold σ
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hE, hE, map_smul,
        _root_.map_mul]
      rfl
  let F : (Fin n → Q → V) →ₗ[ℝ] (Q → Fin n → V) :=
    { toFun := fun v x i => v i x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Surjective F := fun v => ⟨fun i x => v x i, rfl⟩
  have hc := defect_copies w (regularTwist ρ q) (Fin n)
  rw [Fintype.card_fin] at hc
  refine le_trans (defect_surj w _ σ (E.symm.toLinearMap.comp F)
    (E.symm.surjective.comp hF) ?_) hc
  intro g v
  apply E.injective
  ext x i
  rw [he]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

-- Summation along p intertwines right translation with inverse permutation on arguments.
private theorem defect_orbit [Finite Q] [Finite T] (w : I → G) (ρ : Representation ℝ G V)
    (q : G →* Q) (τ : G →* Equiv.Perm T) (p : Q → T) (hp : Function.Surjective p)
    (he : ∀ x g, p (x * q g) = τ g⁻¹ (p x)) :
    ∃ η : Representation ℝ G (T → V), (∀ g v t, η g v t = ρ g (v (τ g⁻¹ t))) ∧
      defect η w ≤ defect (regularTwist ρ q) w := by
  classical
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite T
  let η := slots ρ (fun g t => τ g⁻¹ t) (by simp) (by simp [Equiv.Perm.mul_apply])
  let B : (Q → V) →ₗ[ℝ] (T → V) :=
    LinearMap.lsum ℝ (fun _ => V) ℝ fun x => LinearMap.single ℝ (fun _ => V) (p x)
  have hB (v : Q → V) (t : T) : B v t = ∑ x, if t = p x then v x else 0 := by
    simp [B, LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  refine ⟨η, fun _ _ _ => rfl, defect_surj w _ _ B ?_ ?_⟩
  · intro v
    change v ∈ LinearMap.range B
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun t _ => ?_
    obtain ⟨x, hx⟩ := hp t
    refine ⟨Pi.single x (v t), ?_⟩
    simp only [B, LinearMap.lsum_piSingle, LinearMap.single_apply, hx]
  · intro g v
    ext t
    change B _ t = ρ g (B v (τ g⁻¹ t))
    rw [hB, hB, ← Equiv.sum_comp (Equiv.mulRight (q g)) (fun x => if τ g⁻¹ t = p x
      then v x else 0), map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if t = p x then ρ g (v (x * q g)) else 0) =
      ρ g (if τ g⁻¹ t = p (x * q g) then v (x * q g) else 0)
    rw [he, (τ g⁻¹).injective.eq_iff, apply_ite (ρ g), map_zero]

-- The integer upper bound for 2d times the normalized regular defect drops by one.
private theorem contract_bound {d m D e F F' n : ℕ}
    (hm : m + 1 = d) (he : e * (2 * d) < d * D)
    (hF : D ≤ F) (hF' : F' ≤ e + m * F) (hn : F * (2 * d) ≤ (n + 1) * D) :
    F' * (2 * d) ≤ n * (d * D) := by
  have h : d * D + d * D ≤ F * (2 * d) := by
    rw [mul_comm F, mul_assoc, ← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF)
  apply Nat.le_of_add_le_add_right (b := d * D)
  calc
    F' * (2 * d) + d * D ≤ (e + m * F) * (2 * d) + d * D :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hF') _
    _ ≤ F * (2 * d) + m * (F * (2 * d)) := by
      rw [add_mul, mul_assoc m]
      omega
    _ = d * (F * (2 * d)) := by rw [← hm, add_mul, one_mul, add_comm]
    _ ≤ d * ((n + 1) * D) := Nat.mul_le_mul_left _ hn
    _ = n * (d * D) + d * D := by rw [add_mul, one_mul, mul_add, mul_left_comm d n]

private theorem regular_descent [Fintype Q] (w : I → G) (q : G →* Q)
    (step : ∀ {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (ρ : Representation ℝ G U), ∃ η : Representation ℝ G (Q → U),
        defect η w ≤ Fintype.card Q * defect ρ w ∧
        defect (regularTwist η q) w ≤ defect η w +
          Module.finrank ℝ (LinearMap.ker (slotSum Q)) * defect (regularTwist ρ q) w)
    (n : ℕ) (ρ : Representation ℝ G V)
    (he : defect ρ w * (2 * Fintype.card Q) < Module.finrank ℝ V)
    (hn : defect (regularTwist ρ q) w * (2 * Fintype.card Q) ≤ n * Module.finrank ℝ V) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℝ U) (_ : FiniteDimensional ℝ U)
      (σ : Representation ℝ G U), defect (regularTwist σ q) w < Module.finrank ℝ U := by
  induction n generalizing V with
  | zero =>
    refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, ?_⟩
    rw [zero_mul] at hn
    have h := Nat.le_mul_of_pos_right (defect (regularTwist ρ q) w)
      (Nat.mul_pos (by decide : 0 < 2) (Fintype.card_pos (α := Q)))
    omega
  | succ n ih =>
    rcases lt_or_ge (defect (regularTwist ρ q) w) (Module.finrank ℝ V) with h | h
    · exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, h⟩
    obtain ⟨η, hη, hr⟩ := step ρ
    have hdim : Module.finrank ℝ (Q → V) = Fintype.card Q * Module.finrank ℝ V := by
      simp [Module.finrank_pi_fintype]
    have he' : defect η w * (2 * Fintype.card Q) < Fintype.card Q * Module.finrank ℝ V := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hη) ?_
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left he Fintype.card_pos
    apply ih η
    · rwa [hdim]
    · rw [hdim]
      have hs : slotSum Q ≠ 0 := by
        intro hz
        have h0 : (∑ _ : Q, (1 : ℝ)) = 0 := DFunLike.congr_fun hz (fun _ => 1)
        simp at h0
      have hm := (Module.Dual.finrank_ker_add_one_of_ne_zero hs).trans (Module.finrank_pi ℝ)
      exact contract_bound hm he' h hr hn

/-- Assume simultaneous interpolation of the plain and tensor defects for a group
on a finite free basis. For a finite family of small defect and a finite transitive
permutation action, there is a real representation on a finite coordinate space whose
permutation twist has defect less than the original dimension. The twist acts on
arguments by the inverse permutation. -/
public theorem twist_defect {J : Type} [Finite J] (a : FreeGroupBasis J G)
    (interpolate : ∀ {J I V W : Type} [Finite J] [Finite I]
      [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      FreeGroupBasis J G → ∀ (w : I → G) (ρ σ : Representation ℝ G V)
        (τ : Representation ℝ G W), ∃ η : Representation ℝ G V,
        defect η w ≤ defect ρ w ∧ defect (η.tprod τ) w ≤ defect (σ.tprod τ) w)
    {I T : Type} [Finite I] [Finite T] (w : I → G) (hw : SmallDefect w)
    (τ : G →* Equiv.Perm T) (o : T) (ht : ∀ t, ∃ g, τ g o = t) :
    ∃ (X : Type) (_ : Fintype X) (ρ : Representation ℝ G (X → ℝ))
      (η : Representation ℝ G (T → X → ℝ)),
      (∀ g v t, η g v t = ρ g (v (τ g⁻¹ t))) ∧ defect η w < Fintype.card X := by
  classical
  let Q := τ.range
  let q : G →* Q := τ.rangeRestrict
  let := Fintype.ofFinite Q
  let d := Fintype.card Q
  obtain ⟨X, fint, ρ, hρ⟩ := hw (2 * d)
  rw [← Module.finrank_pi ℝ] at hρ
  let n := defect (regularTwist ρ q) w * (2 * d)
  have hn : n ≤ n * Module.finrank ℝ (X → ℝ) :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hρ)
  have hs {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (σ : Representation ℝ G U) : ∃ η : Representation ℝ G (Q → U),
        defect η w ≤ d * defect σ w ∧
        defect (regularTwist η q) w ≤ defect η w +
          Module.finrank ℝ (LinearMap.ker (slotSum Q)) * defect (regularTwist σ q) w := by
    obtain ⟨η, hη, ht⟩ := interpolate a w (copies σ Q) (regularTwist σ q)
      ((augmentation Q).comp q)
    exact ⟨η, hη.trans (defect_copies w σ Q), (defect_regular w η q).trans
      (Nat.add_le_add_left (ht.trans (defect_absorb w σ q (augmentation Q))) _)⟩
  obtain ⟨U, add, mod, fin, σ, hσ⟩ := regular_descent w q hs n ρ hρ hn
  let p (x : Q) := x.val⁻¹ o
  have hp : Function.Surjective p := by
    intro t
    obtain ⟨g, hg⟩ := ht t
    refine ⟨(q g)⁻¹, ?_⟩
    change (τ g)⁻¹⁻¹ o = t
    rwa [inv_inv]
  have he (x : Q) (g : G) : p (x * q g) = τ g⁻¹ (p x) := by
    change (x.val * τ g)⁻¹ o = τ g⁻¹ (x.val⁻¹ o)
    rw [mul_inv_rev, _root_.map_inv, Equiv.Perm.mul_apply]
  let b := (Module.finBasis ℝ U).equivFun
  let σ' := b.conjRingEquiv.toMonoidHom.comp σ
  let E := LinearEquiv.piCongrRight (fun _ : Q => b)
  have hσ' : defect (regularTwist σ' q) w ≤ defect (regularTwist σ q) w := by
    apply defect_surj w _ _ E.toLinearMap E.surjective
    intro g v
    ext x i
    change b (σ g (v (x * q g))) i = b (σ g (b.symm (b (v (x * q g))))) i
    rw [b.symm_apply_apply]
  obtain ⟨η, hη, h⟩ := defect_orbit w σ' q τ p hp he
  refine ⟨Fin (Module.finrank ℝ U), inferInstance, σ', η, hη, ?_⟩
  rw [Fintype.card_fin]
  exact (h.trans hσ').trans_lt hσ

end FreeGroup.FixedInertia
