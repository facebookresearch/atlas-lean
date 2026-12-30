/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.KMS
public import MathlibExt.GroupTheory.OneRelatorCoherence.LiftKernel

/-!
# Kernels in the Magnus hierarchy
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.Internal.Freiheitssatz
open MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
open GroupCoherence

variable {X : Type} {G Q : Type} [Group G] [Group Q]

-- The group with generators X and defining word r.
abbrev OR (r : FreeGroup X) := PresentedGroup ({r} : Set (FreeGroup X))

-- Quotient map from the free group to the group defined by r.
abbrev proj (r : FreeGroup X) : FreeGroup X →* OR r := PresentedGroup.mk _

-- The word is not a k-th power for any natural number k greater than one.
def Rooted (r : FreeGroup X) : Prop := ∀ v : FreeGroup X, ∀ k : ℕ, v ^ k = r → k ≤ 1

-- Every homomorphism from the power presentation giving r order m and with kernel contained in
-- the normal closure of r has free kernel.
def KernelProp (r : FreeGroup X) (m : ℕ) : Prop :=
  ∀ (Q : Type) [Group Q] (p : OR (r ^ m) →* Q),
    orderOf (p (proj (r ^ m) r)) = m →
    (∀ v : FreeGroup X, p (proj (r ^ m) v) = 1 → proj r v = 1) → IsFreeGroup p.ker

private theorem free_ker_incl {G' Q' : Type} [Group G'] [Group Q'] (p : G →* Q) (p' : G' →* Q')
    (i : G →* G') (hi : Function.Injective i) (h : ∀ g, p g = 1 → p' (i g) = 1)
    (hf : IsFreeGroup p'.ker) : IsFreeGroup p.ker := by
  let j : p.ker →* p'.ker := (i.comp p.ker.subtype).codRestrict p'.ker (fun g => h _ g.2)
  exact free_of_inj j fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

-- A homomorphism killing the defining word factors through the presented group.
theorem base_quot {r : FreeGroup X} (f : FreeGroup X →* G) (h : f r = 1) :
    ∃ j : OR r →* G, ∀ w, j (proj r w) = f w := by
  let j : OR r →* G := QuotientGroup.lift _ f (by
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr h))
  exact ⟨j, fun _ => rfl⟩

-- The natural quotient from the power presentation to the root presentation.
theorem power_to_root (r : FreeGroup X) (m : ℕ) :
    ∃ π : OR (r ^ m) →* OR r, ∀ v, π (proj (r ^ m) v) = proj r v := by
  apply base_quot
  rw [map_pow, show proj r r = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _), one_pow]

private theorem ker_conj (r c : FreeGroup X) (m : ℕ) (h : KernelProp (c * r * c⁻¹) m) :
    KernelProp r m := by
  intro Q _ p hp hr
  obtain ⟨e, hej⟩ : ∃ e : OR (r ^ m) ≃* OR ((c * r * c⁻¹) ^ m),
      ∀ v, e (proj (r ^ m) v) = proj ((c * r * c⁻¹) ^ m) v := by
    rw [conj_pow]
    exact ⟨conjEquiv _ _, fun _ => rfl⟩
  refine free_ker_incl p (p.comp e.symm.toMonoidHom) e.toMonoidHom e.injective
    (fun g hg => by simp [hg]) (h Q _ ?_ ?_)
  · rw [← hej, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply,
      map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    exact (orderOf_injective (MulAut.conj (p (proj (r ^ m) c))).toMonoidHom
      (MulAut.conj _).injective (p (proj (r ^ m) r))).trans hp
  · intro v hv
    rw [← hej, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at hv
    exact (congrArg (conjEquiv r c) (hr v hv)).trans (map_one _)

-- Adjoining an identity coordinate preserves the order of an element.
theorem order_pair (g : G) : orderOf ((1 : Q), g) = orderOf g :=
  orderOf_injective (MonoidHom.inr Q G) (fun _ _ he => congrArg Prod.snd he) g

private theorem psi_comp [DecidableEq X] (x y : X) (α β : ℤ) (r v : FreeGroup X) :
    caseBRho x y α β r (proj r v) = proj (psi x y α β r) (psi x y α β v) := by
  have he : (caseBRho x y α β r).comp (proj r) =
      (proj (psi x y α β r)).comp (psi x y α β) := by
    apply FreeGroup.ext_hom
    intro i
    change caseBRho x y α β r (PresentedGroup.of i) = proj (psi x y α β r)
      (psi x y α β (FreeGroup.of i))
    rw [caseBRho, PresentedGroup.toGroup.of]
    simp only [psi, FreeGroup.lift_apply_of, proj]
  exact DFunLike.congr_fun he v

private theorem psi_embed [DecidableEq X] (x y : X) (α β : ℤ) (hβ : β ≠ 0)
    (r : FreeGroup X) (m : ℕ) :
    ∃ i : OR (r ^ m) →* OR (psi x y α β r ^ m), Function.Injective i ∧
      ∀ v, i (proj (r ^ m) v) = proj (psi x y α β r ^ m) (psi x y α β v) := by
  rw [← map_pow]
  exact ⟨caseBRho x y α β _, caseBRho_injective _ _ _ _ hβ _, psi_comp _ _ _ _ _⟩

private theorem extend_psi [DecidableEq X] (x y : X) (α β : ℤ) (hβ : β ≠ 0)
    (p : FreeGroup X →* Q) :
    ∃ (j : Q →* Equiv.Perm (Q × Fin β.natAbs)) (f : FreeGroup (Option X) →*
      Equiv.Perm (Q × Fin β.natAbs)), Function.Injective j ∧ ∀ v, f (psi x y α β v) = j (p v) := by
  obtain ⟨j, z, hj, hz⟩ := exists_root_ext (p (FreeGroup.of x)) β hβ
  let f : Option X → Equiv.Perm (Q × Fin β.natAbs) := fun o => o.elim z fun w =>
    if w = y then j (p (FreeGroup.of y)) * z ^ α else j (p (FreeGroup.of w))
  refine ⟨j, FreeGroup.lift f, hj, ?_⟩
  have hf : (FreeGroup.lift f).comp (psi x y α β) = j.comp p := by
    apply FreeGroup.ext_hom
    intro w
    simp only [MonoidHom.comp_apply, psi, FreeGroup.lift_apply_of, psiGen]
    by_cases hwx : w = x
    · subst hwx
      simp only [ite_true, map_zpow, FreeGroup.lift_apply_of]
      exact hz
    · by_cases hwy : w = y
      · subst hwy
        simp only [hwx, ite_false, ite_true, map_mul, map_zpow, FreeGroup.lift_apply_of, f,
          Option.elim_some, Option.elim_none]
        rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      · simp only [hwx, hwy, ite_false, FreeGroup.lift_apply_of, f, Option.elim_some]
  exact DFunLike.congr_fun hf

private theorem ker_psi [DecidableEq X] (x y : X) (α β : ℤ) (hβ : β ≠ 0) (r : FreeGroup X) (m : ℕ)
    (h : KernelProp (psi x y α β r) m) : KernelProp r m := by
  intro Q _ p hp hr
  let z := psi x y α β r
  obtain ⟨i, hi, hι⟩ := psi_embed x y α β hβ r m
  obtain ⟨j, f, hj, he⟩ := extend_psi x y α β hβ (p.comp (proj (r ^ m)))
  have hf : f (z ^ m) = 1 := by
    unfold z
    rw [map_pow, he, MonoidHom.comp_apply, ← map_pow, ← map_pow, ← map_pow,
      show proj (r ^ m) (r ^ m) = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _),
      map_one, map_one]
  obtain ⟨k, hk⟩ := base_quot f hf
  obtain ⟨π, hπ⟩ := power_to_root z m
  let p' := π.prod k
  have hp' (w : FreeGroup (Option X)) : p' (proj (z ^ m) w) = (proj z w, f w) :=
    Prod.ext (hπ _) (hk _)
  refine free_ker_incl p p' i hi ?_ (h _ p' ?_ ?_)
  · intro g hg
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ g
    change p' (i (proj (r ^ m) v)) = 1
    rw [hι, hp', he, ← psi_comp, hr v hg, map_one, MonoidHom.comp_apply]
    change p (proj (r ^ m) v) = 1 at hg
    rw [hg, map_one]; rfl
  · rw [hp', show proj z z = 1 from PresentedGroup.one_of_mem (Set.mem_singleton _), order_pair,
      he r, orderOf_injective j hj]
    exact hp
  · intro v hv
    rw [hp'] at hv
    exact congrArg Prod.fst hv

private theorem kernel_cyclic (y : X) (k : ℤ) (m : ℕ)
    (p : OR ((FreeGroup.of y ^ k) ^ m) →* Q)
    (hi : Function.Injective (p.comp (Subgroup.zpowers (PresentedGroup.of y)).subtype)) :
    IsFreeGroup p.ker := by
  classical
  let r := (FreeGroup.of y ^ k) ^ m
  let a : X → OR r := PresentedGroup.of
  let C := Subgroup.zpowers (a y)
  obtain ⟨c, d, _, _, hd⟩ := coset_coord (p.comp C.subtype)
  let σ : Q → OR r := fun x => (d x).val
  have hσ (x : Q) : σ (x * p (a y)) = σ x * a y := by
    let g : C := ⟨a y, Subgroup.mem_zpowers _⟩
    exact congrArg Subtype.val (hd hi x g)
  let D : X → Lifted p := fun i => if i = y then SemidirectProduct.inr (a y) else
    ⟨fun x => FreeGroup.of (σ x * a i * (σ (x * p (a i)))⁻¹), a i⟩
  have hy : D y = SemidirectProduct.inr (a y) := by simp [D]
  have hl (i : X) : lifts p σ (D i) := by
    intro x
    by_cases hi : i = y
    · subst i
      rw [hy, SemidirectProduct.left_inr, SemidirectProduct.right_inr, hσ]
      simp
    simp [D, hi]
  have hr (i : X) : (D i).right = a i := by by_cases hi : i = y <;> simp [D, hi]
  have h0 : FreeGroup.lift D r = 1 := by
    have h1 : (a y ^ k) ^ m = 1 := by
      have h2 : proj r r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
      change proj r ((FreeGroup.of y ^ k) ^ m) = 1 at h2
      rw [map_pow, map_zpow] at h2
      exact h2
    unfold r
    rw [map_pow, map_zpow, FreeGroup.lift_apply_of, hy, ← map_zpow, ← map_pow, h1, map_one]
  obtain ⟨F, hF⟩ := base_quot _ h0
  have hFr : SemidirectProduct.rightHom.comp (FreeGroup.lift D) = proj r := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact hr i
  apply free_of_lifts p σ F
  · intro g
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ g
    rw [hF]
    exact DFunLike.congr_fun hFr v
  · intro g
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ g
    rw [hF]
    induction v using FreeGroup.induction_on with
    | one => rw [map_one]; intro x; simp
    | of i => rw [FreeGroup.lift_apply_of]; exact hl i
    | inv_of i hh => rw [map_inv]; exact lifts_inv _ hh
    | mul a b ha hb => rw [map_mul]; exact lifts_mul _ _ ha hb

private theorem ker_single (y : X) (k : ℤ) (hk : k = 1 ∨ k = -1) (m : ℕ) :
    KernelProp (FreeGroup.of y ^ k) m := by
  intro Q _ p hp _
  let r := (FreeGroup.of y ^ k) ^ m
  let g := proj r (FreeGroup.of y)
  have hmg : g ^ m = 1 := by
    have h : proj r ((FreeGroup.of y ^ k) ^ m) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [map_pow, map_zpow] at h
    change (g ^ k) ^ m = 1 at h
    rcases hk with hk | hk
    · rwa [hk, zpow_one] at h
    · rwa [hk, zpow_neg_one, inv_pow, inv_eq_one] at h
  have ho : orderOf (p g) = m := by
    rw [map_zpow, map_zpow] at hp
    change orderOf (p g ^ k) = m at hp
    have h1 : ∀ a : Q, orderOf (a ^ k) = orderOf a := by
      intro a
      rcases hk with hk | hk
      · rw [hk, zpow_one]
      · rw [hk, zpow_neg_one, orderOf_inv]
    rwa [h1] at hp
  apply kernel_cyclic y k m p
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨j, hj⟩ := (Subgroup.mem_zpowers_iff.mp x.property)
  change g ^ j = x.val at hj
  change p x.val = 1 at hx
  rw [← hj, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ho] at hx
  apply Subtype.ext
  rw [← hj]
  obtain ⟨l, hl⟩ := hx
  rw [hl, zpow_mul, zpow_natCast, hmg, one_zpow]; rfl

private theorem kernel_from_hnn {W : Type} (r : FreeGroup X) (s : FreeGroup W) (m : ℕ)
    {A B : Subgroup (OR (s ^ m))} (φ : A ≃* B)
    (e : OR (r ^ m) ≃* HNNExtension (OR (s ^ m)) A B φ)
    (v : FreeGroup W →* FreeGroup X) (hv : v s = r)
    (i : OR s →* OR r) (hi : Function.Injective i)
    (hi' : ∀ w, i (proj s w) = proj r (v w))
    (he : ∀ w, e.symm (HNNExtension.of (proj (s ^ m) w)) = proj (r ^ m) (v w))
    (P : W → Prop) (hP : Function.Injective (subMap s P)) (hB : B = (subMap (s ^ m) P).range)
    (ih : KernelProp s m) : KernelProp r m := by
  intro Q _ p hp hk
  let q := p.comp e.symm.toMonoidHom
  let f := q.comp HNNExtension.of
  have hf (w : FreeGroup W) : f (proj (s ^ m) w) = p (proj (r ^ m) (v w)) :=
    congrArg p (he w)
  have hn (w : FreeGroup W) (hw : f (proj (s ^ m) w) = 1) : proj s w = 1 := by
    rw [hf] at hw
    apply hi
    rw [hi', hk _ hw, map_one]
  have ho : orderOf (f (proj (s ^ m) s)) = m := by rw [hf]; simpa only [hv] using hp
  have hbase : IsFreeGroup (q.comp HNNExtension.of).ker := ih Q f ho hn
  have hedge : Function.Injective (fun b : B => q (HNNExtension.of b.val)) := by
    change Function.Injective (f.comp B.subtype)
    rw [injective_iff_map_eq_one]
    intro b hb
    have hbr : b.val ∈ (subMap (s ^ m) P).range := hB ▸ b.property
    obtain ⟨w, hw⟩ := hbr
    change f b.val = 1 at hb
    rw [← hw] at hb
    have h0 : w = 1 := hP ((hn (FreeGroup.map Subtype.val w) hb).trans (map_one _).symm)
    apply Subtype.ext
    rw [← hw, h0, map_one]; rfl
  exact free_ker_incl p q e.toMonoidHom e.injective (fun g hg => by simp [q, hg])
    (kernel_hnn φ q hedge)

private theorem fs_power (s : FreeGroup X) (m : ℕ) (z : X) (h : FS s z) : FS (s ^ m) z := by
  obtain ⟨π, hπ⟩ := power_to_root s m
  intro a b hab
  apply h
  exact (hπ (FreeGroup.map Subtype.val a)).symm.trans
    ((congrArg π hab).trans (hπ (FreeGroup.map Subtype.val b)))

private theorem split_compat [DecidableEq X] {t : X} {μ ν : Other t → ℤ}
    (r : FreeGroup X) (s : FreeGroup (Win t μ ν)) (hσ : (toSplit t r).right = 1)
    (hs : FreeGroup.map Subtype.val s = (toSplit t r).left) (w : FreeGroup (Win t μ ν)) :
    baseToPresented s r hσ hs (proj s w) =
      proj r (ofSplit t (SemidirectProduct.inl (FreeGroup.map Subtype.val w))) := by
  have he : (baseToPresented s r hσ hs).comp (proj s) = (proj r).comp
      (((ofSplit t).comp SemidirectProduct.inl).comp (FreeGroup.map Subtype.val)) := by
    apply FreeGroup.ext_hom
    intro z
    change baseToPresented s r hσ hs (PresentedGroup.of z) =
      proj r (ofSplit t (SemidirectProduct.inl (FreeGroup.map Subtype.val (FreeGroup.of z))))
    rw [FreeGroup.map.of, baseToPresented, PresentedGroup.toGroup.of]
  exact DFunLike.congr_fun he w

private theorem ker_head [DecidableEq X] [Finite X] (r : FreeGroup X)
    (hr : FreeGroup.IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hx : ∃ q ∈ r.toWord.head?, q.1 ≠ t) (hroot : Rooted r) (m : ℕ)
    (ih : ∀ (W : Type) [DecidableEq W] [Finite W] (s : FreeGroup W),
      FreeGroup.IsCyclicallyReduced s.toWord →
      s.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) →
      Rooted s → KernelProp s m) : KernelProp r m := by
  classical
  obtain ⟨a, b, s, zt, zb, h0, h1, hs, hlen, hsI, hfT, hfB, ht, hb⟩ :=
    magnus_window_data r hr t hσ hx
  let W := Win t (fun _ => a) (fun _ => b)
  have : Finite W := finite_Win t a b
  have hih : KernelProp s m := by
    apply ih W s hs (by rw [hlen, length_rewriteAux_eq_countP])
    intro u k hu
    obtain ⟨w, hw⟩ := eq_pow_of_rewrite t r hσ Subtype.val s hsI u k hu.symm
    exact hroot w k hw.symm
  let v : FreeGroup W →* FreeGroup X :=
    ((ofSplit t).comp SemidirectProduct.inl).comp (FreeGroup.map Subtype.val)
  have hv : v s = r := by
    rw [show v s = ofSplit t (SemidirectProduct.inl (FreeGroup.map Subtype.val s)) from rfl,
      hsI, ← toSplit_rel t r hσ, ofSplit_toSplit_apply]
  have hσm : (toSplit t (r ^ m)).right = 1 := by
    rw [map_pow, toSplit_rel t r hσ, ← map_pow]; rfl
  have hsIm : FreeGroup.map Subtype.val (s ^ m) = (toSplit t (r ^ m)).left := by
    rw [map_pow, map_pow, hsI, toSplit_rel t r hσ, ← map_pow]; rfl
  let φ := shiftPhi s zt zb hfT hfB ht hb
  let E := magnusHNNEquiv s φ (shiftPhi_of s zt zb hfT hfB ht hb)
    (fun _ => 0) (fun _ => h0) (fun _ => h1) r hσ hsI
  have hft := fs_power s m zt hfT
  have hfb := fs_power s m zb hfB
  let ψ := shiftPhi (s ^ m) zt zb hft hfb ht hb
  let F := magnusHNNEquiv (s ^ m) ψ (shiftPhi_of (s ^ m) zt zb hft hfb ht hb)
    (fun _ => 0) (fun _ => h0) (fun _ => h1) (r ^ m) hσm hsIm
  let P : W → Prop := fun p => a < p.1.2
  refine kernel_from_hnn r s m ψ F v hv (baseToPresented s r hσ hsI) ?_
    (split_compat r s hσ hsI) ?_ P (subMap_injective s P zb hfB hb)
    (range_subMap (s ^ m) P).symm hih
  · have hh (g : OR s) : E.symm (HNNExtension.of g) = baseToPresented s r hσ hsI g := by
      change hnnToPresented s φ (shiftPhi_of s zt zb hfT hfB ht hb) r hσ hsI (HNNExtension.of g) = _
      rw [hnnToPresented, HNNExtension.lift_of]
    intro x y h
    rw [← hh, ← hh] at h
    exact HNNExtension.of_injective φ (E.symm.injective h)
  · intro w
    change hnnToPresented (s ^ m) ψ (shiftPhi_of (s ^ m) zt zb hft hfb ht hb)
      (r ^ m) hσm hsIm (HNNExtension.of (proj (s ^ m) w)) = _
    rw [hnnToPresented, HNNExtension.lift_of, split_compat]
    rfl

private theorem ker_step [DecidableEq X] [Finite X] (r : FreeGroup X)
    (hr : FreeGroup.IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hx : ∃ q ∈ r.toWord, q.1 ≠ t) (hroot : Rooted r) (m : ℕ)
    (ih : ∀ (W : Type) [DecidableEq W] [Finite W] (s : FreeGroup W),
      FreeGroup.IsCyclicallyReduced s.toWord →
      s.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) →
      Rooted s → KernelProp s m) : KernelProp r m := by
  obtain ⟨p, hp, hpt⟩ := hx
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  obtain ⟨hcr, g, hg⟩ := rotate_props r.toWord hr k
  have hconj : g * r * g⁻¹ = FreeGroup.mk (r.toWord.rotate k) := by
    rw [hg, FreeGroup.mk_toWord]
  have hw : (g * r * g⁻¹).toWord = r.toWord.rotate k := by
    rw [hconj, FreeGroup.toWord_mk, hcr.isReduced.reduce_eq]
  refine ker_conj r g m (ker_head _ (hw ▸ hcr) t (toSplit_conj_right t g r hσ)
    ⟨p, by rw [hw, List.head?_rotate hk, List.getElem?_eq_getElem hk, hkp]; rfl, hpt⟩ ?_ m ?_)
  · intro w l h
    apply hroot (g⁻¹ * w * g) l
    have he : (g⁻¹ * w * g) ^ l = g⁻¹ * w ^ l * g := by
      simpa using conj_pow (a := g⁻¹) (b := w) (i := l)
    rw [he, h]; group
  · intro W _ _ u hu hlen hroot'
    rw [hw, (List.rotate_perm r.toWord k).countP_eq] at hlen
    exact ih W u hu hlen hroot'

open FreeGroup in
private theorem kernel_cr (m n : ℕ) :
    ∀ (X : Type) [DecidableEq X] [Finite X] (r : FreeGroup X), IsCyclicallyReduced r.toWord →
      r.toWord.length = n → Rooted r → KernelProp r m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ r hr hn hroot
    rcases hw : r.toWord with _ | ⟨p₀, w⟩
    · have hr1 : r = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
      have := hroot 1 2 (by rw [hr1, one_pow])
      omega
    · have hp₀ : p₀ ∈ r.toWord := by rw [hw]; exact List.mem_cons_self
      set y := p₀.1 with hy
      have hyocc : Occurs r y := ⟨p₀.2, hp₀⟩
      by_cases honly : ∀ p ∈ r.toWord, p.1 = y
      · obtain ⟨k, rfl⟩ := exists_zpow_of_only r y honly
        have hk : k = 1 ∨ k = -1 := by
          have hk0 : k ≠ 0 := by
            rintro rfl
            rw [zpow_zero, FreeGroup.toWord_one] at hw
            exact absurd hw (by simp)
          have h1 := hroot ((FreeGroup.of y) ^ (Int.sign k)) k.natAbs (by
            rw [← zpow_natCast, ← zpow_mul]
            congr 1
            rcases lt_trichotomy k 0 with h | h | h
            · rw [Int.sign_eq_neg_one_of_neg h]; omega
            · exact absurd h hk0
            · rw [Int.sign_eq_one_of_pos h]; omega)
          have h2 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
          omega
        exact ker_single y k hk m
      · push Not at honly
        obtain ⟨p, hp, hpy⟩ := honly
        by_cases hzero : ∃ t, Occurs r t ∧ (toSplit t r).right = 1
        · obtain ⟨t, ⟨c, hc⟩, hσ⟩ := hzero
          have hx : ∃ q ∈ r.toWord, q.1 ≠ t := by
            by_cases ht : t = y
            · exact ⟨p, hp, by rw [ht]; exact hpy⟩
            · exact ⟨p₀, hp₀, fun h => ht (h.symm.trans hy.symm)⟩
          refine ker_step r hr t hσ hx hroot m fun W _ _ s hs hlen hsroot => ?_
          exact ih s.toWord.length (by
            rw [hlen, ← hn]
            exact countP_ne_lt t _ ⟨c, hc⟩) W s hs rfl hsroot
        · push Not at hzero
          have hxocc : Occurs r p.1 := ⟨p.2, hp⟩
          set x := p.1 with hx
          set α := Multiplicative.toAdd (expSumHom x r) with hαdef
          set β := Multiplicative.toAdd (expSumHom y r) with hβdef
          have hβ : β ≠ 0 := by
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq]
            have : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [this, h]
            rfl
          obtain ⟨v, c, hvcr, hvc, hvsub⟩ := exists_cyclicallyReduced_conj (psi x y α β r)
          have hσv : (toSplit none v).right = 1 := by
            rw [toSplit_right_eq, ← expSumHom_conj none c v, ← hvc,
              expSumHom_none_psi x y α β hpy]
            have h1 : expSumHom x r = Multiplicative.ofAdd α := rfl
            have h2 : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [h1, h2, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
            simp only [smul_eq_mul]
            rw [show β * α + -α * β = 0 by ring]
            rfl
          have hyv : Occurs v (some y) := by
            apply occurs_of_expSumHom_ne
            rw [← expSumHom_conj (some y) c v, ← hvc, expSumHom_some_psi x y α β hpy]
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq, h]
          have hlt := shorter_rewriting x y α β r v hxocc hvsub n hn
          rw [length_rewriteAux_eq_countP] at hlt
          have hvroot : ∀ (w : FreeGroup (Option X)) (k : ℕ), w ^ k = v → k ≤ 1 := by
            intro w k hwk
            refine KMS.psi_not_pow x y hpy α β hβ r hr hroot ⟨p₀, hp₀, fun h => hpy (h ▸ hy)⟩
              (c * w * c⁻¹) k ?_
            rw [conj_pow, hwk, hvc]
          have htfv : KernelProp v m := by
            obtain ⟨d, hd⟩ := hyv
            refine ker_step v hvcr none hσv ⟨_, hd, Option.some_ne_none y⟩ hvroot m
              fun W _ _ s hs hlen hsroot => ?_
            exact ih s.toWord.length (by rw [hlen]; exact hlt) W s hs rfl hsroot
          apply ker_psi x y α β hβ r m
          rw [hvc]
          apply ker_conj _ c⁻¹
          rw [inv_inv, show c⁻¹ * (c * v * c⁻¹) * c = v by group]
          exact htfv

-- The kernel condition for a finite alphabet when r is not a proper power.
theorem kernel_power [Finite X] (r : FreeGroup X) (m : ℕ) (hroot : Rooted r) : KernelProp r m := by
  classical
  obtain ⟨v, c, hvcr, hvc, -⟩ := exists_cyclicallyReduced_conj r
  have hvroot : Rooted v := by
    intro w k hwk
    refine hroot (c * w * c⁻¹) k ?_
    rw [conj_pow, hwk, hvc]
  apply ker_conj r c⁻¹
  rw [hvc, inv_inv, show c⁻¹ * (c * v * c⁻¹) * c = v by group]
  exact kernel_cr m _ X v hvcr rfl hvroot

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
