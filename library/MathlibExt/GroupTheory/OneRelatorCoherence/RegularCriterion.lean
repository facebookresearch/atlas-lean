/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.SliceWindow
public import MathlibExt.GroupTheory.OneRelatorCoherence.Criterion

/-!
# Tests for left coherence using the regular representation
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MonoidAlgebra

variable {G : Type} [Group G]

-- Every subset with at least two elements can be separated by a height after translation.
def Cuts (s : Finset G) : Prop :=
  ∀ t : Finset G, t ⊆ s → 1 < t.card →
    ∃ (H : Subgroup G) (w : H →* Multiplicative ℤ) (b : G) (d : G → H),
      (∃ v, ht w v = 1) ∧ (∀ g ∈ t, (d g).val = g * b⁻¹) ∧
      ∃ g ∈ t, ∃ k ∈ t, ht w (d g) ≠ ht w (d k)

-- A subgroup of finite index on which every finite support has the cuts property.
def VirtualCuts (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ s : Finset G, (∀ g ∈ s, g ∈ H) → Cuts s

-- Right convolution on square-summable functions.
def reg (r : MonoidAlgebra ℂ G) (v : Sq G) (x : G) : ℂ :=
  ∑ g ∈ r.coeff.support, r.coeff g * v (x * g⁻¹)

-- For each n, every system of n equations in sufficiently many unknowns has a square-summable
-- solution not killed by a given triangular matrix with nonzero diagonal.
def RankBound (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ k : ℕ, N < k → ∀ A : Fin k → Fin n → MonoidAlgebra ℂ G,
    ∀ B : Fin k → Fin k → MonoidAlgebra ℂ G,
    (∀ i j, i < j → B i j = 0) → (∀ i, B i i ≠ 0) →
    ∃ v : Fin k → Sq G, (∀ j x, ∑ i, reg (A i j) (v i) x = 0) ∧
      ∃ j x, ∑ i, reg (B i j) (v i) x ≠ 0

-- A shift equation on s with injective linear coefficients on a finite-dimensional space has
-- only the zero square-summable solution.
def NoKernel (s : Finset G) : Prop :=
  ∀ (I : Type) [Fintype I] (Z : Type) [AddCommGroup Z] [Module ℂ Z]
    (A : G → (I → ℂ) →ₗ[ℂ] Z), (∀ g ∈ s, Function.Injective (A g)) →
    ∀ f : I → Sq G, (∀ x : G, ∑ g ∈ s, A g (fun i => f i (x * g⁻¹)) = 0) → f = 0

section Restriction

variable {I Z : Type} [Finite I] [AddCommGroup Z] [Module ℂ Z] (s : Finset G)
  (A : G → (I → ℂ) →ₗ[ℂ] Z) (H : Subgroup G) (b : G) (r : G → H)
  (hr : ∀ g ∈ s, (r g).val = g * b⁻¹)

include hr in
private theorem restrict_inj (h : NoKernel s) (ha : ∀ g ∈ s, Function.Injective (A g)) :
    onlyZero s r A := by
  intro v hv
  let _ := Fintype.ofFinite I
  let e : H → G := Subtype.val
  let f : I → Sq G := fun i =>
    ContinuousLinearMap.adjoint (sqSel e Subtype.val_injective) (coord i v)
  have hf (i : I) (k : H) : f i k.val = v (i, k) := sqPush_apply _ _ _ _
  have hf0 : f = 0 := by
    apply h I Z A ha
    intro x
    by_cases hx : x * b⁻¹ ∈ H
    · let y : H := ⟨x * b⁻¹, hx⟩
      refine Eq.trans ?_ (hv y)
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      funext i
      have he : (y * (r g)⁻¹).val = x * g⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, hr _ hg]
        change x * b⁻¹ * (g * b⁻¹)⁻¹ = _
        group
      rw [← he, hf]
    · refine Finset.sum_eq_zero fun g hg => ?_
      have hxe : x * g⁻¹ ∉ Set.range e := by
        rintro ⟨y, hy⟩
        apply hx
        have he : (y * r g).val = x * b⁻¹ := by
          rw [Subgroup.coe_mul, hr _ hg, show y.val = x * g⁻¹ from hy]; group
        exact he ▸ (y * r g).property
      have ho : (fun i => f i (x * g⁻¹)) = 0 := funext fun i =>
        sqPush_zero e Subtype.val_injective (coord i v) _ hxe
      rw [ho, map_zero]
  apply lp.ext
  funext p
  rw [← hf p.1 p.2, hf0]
  rfl

include hr in
private theorem induce_inj (h : onlyZero s r A) (f : I → Sq G)
    (hf : ∀ x, ∑ g ∈ s, A g (fun i => f i (x * g⁻¹)) = 0) : f = 0 := by
  let _ := Fintype.ofFinite I
  funext i
  apply lp.ext
  funext x
  let e : H → G := fun y => x * y.val
  have he : Function.Injective e := fun _ _ hh => Subtype.ext (mul_left_cancel hh)
  let v := rows (fun j => sqSel e he (f j))
  have hv : v = 0 := by
    apply h
    intro y
    refine Eq.trans ?_ (hf (x * y.val * b))
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1
    funext j
    rw [show v = rows _ from rfl, rows_apply, sqSel_apply]
    simp only [e, Subgroup.coe_mul, Subgroup.coe_inv, hr g hg, mul_inv_rev, inv_inv, mul_assoc]
  have hz := congrArg (fun z : Sq (I × H) => z (i, 1)) hv
  simpa [v, rows_apply, sqSel_apply, e] using hz

end Restriction

-- Injectivity for nonempty supports with the height separation property.
-- The induction follows Lemma 5.1 of Jaikin-Zapirain and Linton (2023), as read.
theorem noKernel_of_cuts (s : Finset G) (hne : s.Nonempty) (hc : Cuts s) : NoKernel s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro I _ Z _ _ A ha f hf
    by_cases hs : 1 < s.card
    · obtain ⟨H, w, b, d, ⟨v, hv⟩, hd, g, hg, k, hk, hne'⟩ := hc s (Finset.Subset.refl _) hs
      obtain ⟨m, hm, hmin⟩ := s.exists_min_image (fun i => ht w (d i)) hne
      let r : G → H := fun i => d i * (d m)⁻¹
      have hr (i : G) (hi : i ∈ s) : (r i).val = i * m⁻¹ := by
        simp only [r, Subgroup.coe_mul, Subgroup.coe_inv, hd i hi, hd m hm]; group
      have he (i : G) : ht w (r i) = ht w (d i) - ht w (d m) := by
        rw [show r i = _ from rfl, ht_mul, ht_inv, sub_eq_add_neg]
      let t := s.filter (fun i => ht w (r i) = 0)
      have htm : m ∈ t := Finset.mem_filter.mpr ⟨hm, by rw [he, sub_self]⟩
      have ht' : t ⊂ s := by
        refine ⟨Finset.filter_subset _ _, fun hl => ?_⟩
        have h1 := (Finset.mem_filter.mp (hl hg)).2
        have h2 := (Finset.mem_filter.mp (hl hk)).2
        rw [he] at h1 h2
        exact hne' ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm)
      have hit := ih t ht' ⟨m, htm⟩ (fun u hu => hc u (hu.trans ht'.1))
      obtain ⟨a, _, hmax⟩ := s.exists_max_image (fun i => ht w (r i)) hne
      refine induce_inj s A H m r hr (onlyZero_of_cut s r A w (ht w (r a)).toNat v hv
        (fun i hi => by rw [he]; exact sub_nonneg.mpr (hmin i hi))
        (fun i hi => (hmax i hi).trans (Int.self_le_toNat _)) ?_) f hf
      exact restrict_inj t A H m r (fun i hi => hr i (ht'.1 hi)) hit
        (fun i hi => ha i (ht'.1 hi))
    · have hcard : s.card = 1 := le_antisymm (not_lt.mp hs) (Finset.card_pos.mpr hne)
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard
      funext i
      apply lp.ext
      funext x
      have h := hf (x * g)
      simp only [Finset.sum_singleton, mul_inv_cancel_right] at h
      have hh := ha g (Finset.mem_singleton_self _) (h.trans (map_zero (A g)).symm)
      exact congrFun hh i

open ContinuousLinearMap

-- Right convolution as a continuous linear operator.
def regL (a : MonoidAlgebra ℂ G) : Sq G →L[ℂ] Sq G :=
  ∑ g ∈ a.coeff.support, a.coeff g •
    (sqPerm (Equiv.mulRight g⁻¹)).toLinearIsometry.toContinuousLinearMap

-- The convolution operator evaluated at one coordinate.
theorem regL_apply (a : MonoidAlgebra ℂ G) (v : Sq G) (x : G) : regL a v x = reg a v x := by
  rw [regL, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, reg]
  rfl

private def subSq (H : Subgroup G) : Sq H →L[ℂ] Sq G :=
  adjoint (sqSel (Subtype.val : H → G) Subtype.val_injective)

private theorem subSq_apply (H : Subgroup G) (v : Sq H) (x : H) : subSq H v x.val = v x :=
  sqPush_apply _ _ _ _

private theorem subSq_zero (H : Subgroup G) (v : Sq H) (x : G) (hx : x ∉ H) : subSq H v x = 0 :=
  sqPush_zero _ _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.2)

private theorem subSq_perm (H : Subgroup G) (v u : Sq H) (h : H)
    (he : ∀ y, u y = v (h * y)) (x : G) : subSq H u x = subSq H v (h.val * x) := by
  by_cases hx : x ∈ H
  · let y : H := ⟨x, hx⟩
    change subSq H u y.val = subSq H v (h * y).val
    rw [subSq_apply, subSq_apply, he]
  · rw [subSq_zero _ _ _ hx, subSq_zero _ _ _ (fun h' => hx (by
      simpa using H.mul_mem (H.inv_mem h.2) h'))]

private theorem reg_subSq_inj (H : Subgroup G)
    (hc : ∀ s : Finset G, (∀ g ∈ s, g ∈ H) → Cuts s)
    (a : MonoidAlgebra ℂ G) (ha : a ≠ 0) (v : Sq H)
    (hv : ∀ x, reg a (subSq H v) x = 0) : v = 0 := by
  classical
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr (show a.coeff ≠ 0 from
    fun h => ha (MonoidAlgebra.coeff_injective (h.trans coeff_zero.symm)))
  let t := a.coeff.support.filter fun g => g * b⁻¹ ∈ H
  let e := Equiv.mulRight b⁻¹
  let u := t.image e
  have hne : u.Nonempty := ⟨e b, Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨hb, by simp⟩)⟩
  have hu : ∀ g ∈ u, g ∈ H := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
    exact (Finset.mem_filter.mp hy).2
  let A : G → (Unit → ℂ) →ₗ[ℂ] ℂ := fun g => a.coeff (g * b) • LinearMap.proj ()
  have hA : ∀ g ∈ u, Function.Injective (A g) := by
    intro g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
    have hy0 : a.coeff (e y * b) ≠ 0 := by
      simpa [e] using Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hy).1
    exact fun x z h => funext fun _ => mul_left_cancel₀ hy0 h
  have hz : (fun _ : Unit => subSq H v) = 0 := by
    apply noKernel_of_cuts u hne (hc u hu) Unit ℂ A hA
    intro x
    by_cases hx : x ∈ H
    · refine Eq.trans ?_ (hv (x * b))
      unfold u
      rw [Finset.sum_image e.injective.injOn, reg]
      have hh : ∀ g ∈ a.coeff.support, g ∉ t → a.coeff g * subSq H v (x * b * g⁻¹) = 0 := by
        intro g hg hgt
        rw [subSq_zero, mul_zero]
        intro hh
        apply hgt
        refine Finset.mem_filter.mpr ⟨hg, ?_⟩
        simpa [mul_assoc] using H.inv_mem (H.mul_mem (H.inv_mem hx) hh)
      refine Eq.trans ?_ (Finset.sum_subset (Finset.filter_subset _ _) hh)
      refine Finset.sum_congr rfl fun g _ => ?_
      change a.coeff (g * b⁻¹ * b) * subSq H v (x * (g * b⁻¹)⁻¹) = _
      rw [inv_mul_cancel_right, mul_inv_rev, inv_inv, mul_assoc]
    · refine Finset.sum_eq_zero fun g hg => ?_
      have hne' : x * g⁻¹ ∉ H := fun h => hx (by simpa using H.mul_mem h (hu g hg))
      rw [subSq_zero _ _ _ hne']
      exact map_zero _
  apply lp.ext
  funext x
  rw [← subSq_apply H v x, show subSq H v = 0 from congrFun hz ()]
  rfl

private theorem regZero (v : Sq G) (x : G) : reg 0 v x = 0 := by simp [reg]

private theorem triangular (H : Subgroup G)
    (hc : ∀ s : Finset G, (∀ g ∈ s, g ∈ H) → Cuts s)
    {k : ℕ} (B : Fin k → Fin k → MonoidAlgebra ℂ G)
    (ht : ∀ i j, i < j → B i j = 0) (hd : ∀ i, B i i ≠ 0)
    (f : Sq (Fin k × H)) (hf : f ≠ 0) :
    ∃ j x, ∑ i, reg (B i j) (subSq H (coord i f)) x ≠ 0 := by
  classical
  let t := Finset.univ.filter fun i => coord i f ≠ 0
  have ht' : t.Nonempty := by
    by_contra h
    apply hf
    apply lp.ext
    funext p
    obtain ⟨i, x⟩ := p
    have hi : coord i f = 0 := by
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact congrArg (fun v : Sq H => v x) hi
  let j := t.max' ht'
  have hj : coord j f ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem t ht')).2
  by_contra h
  push Not at h
  apply hj
  apply reg_subSq_inj H hc _ (hd j)
  intro x
  have he := h j x
  rw [Finset.sum_eq_single j] at he
  · exact he
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hi | hi
    · rw [ht i j hi, regZero]
    · have hi' : coord i f = 0 := by
        by_contra hne
        exact hi.not_ge (Finset.le_max' t i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      rw [hi', map_zero, ← regL_apply, map_zero]; rfl
  · simp

variable {k n : ℕ}

private def mat (H : Subgroup G) (A : Fin k → Fin n → MonoidAlgebra ℂ G) :
    Sq (Fin k × H) →L[ℂ] Sq (Fin n × G) :=
  ∑ j, (injectRow j).comp (∑ i, (regL (A i j)).comp ((subSq H).comp (coord i)))

private theorem mat_apply (H : Subgroup G) (A : Fin k → Fin n → MonoidAlgebra ℂ G)
    (v : Sq (Fin k × H)) (j : Fin n) (x : G) :
    mat H A v (j, x) = ∑ i, reg (A i j) (subSq H (coord i v)) x := by
  simp only [mat, _root_.sum_apply, comp_apply, lp.coeFn_sum, Finset.sum_apply, injectRow_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, regL_apply]

private theorem mat_perm (H : Subgroup G) (A : Fin k → Fin n → MonoidAlgebra ℂ G)
    (v : Sq (Fin k × H)) (h : H) (j : Fin n) (x : G) :
    mat H A (sqPerm (leftPerm (Fin k) h) v) (j, h.val⁻¹ * x) = mat H A v (j, x) := by
  rw [mat_apply, mat_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  rw [subSq_perm H (coord i v) _ h (fun _ => rfl), mul_assoc, mul_inv_cancel_left]

private theorem rightCosets (H : Subgroup G) : Function.Bijective
    (fun z : (Fin n × (G ⧸ H)) × H => leftPerm (Fin n) z.2.val⁻¹ (z.1.1, z.1.2.out⁻¹)) := by
  have h : Function.Bijective (fun z : (G ⧸ H) × H => z.1.out * z.2.val) := by
    constructor
    · rintro ⟨a, g⟩ ⟨b, h⟩ he
      change a.out * g.val = b.out * h.val at he
      have hq : a = b := by
        have e : (a.out : G ⧸ H) = (b.out : G ⧸ H) := by
          rw [QuotientGroup.eq]
          have h₁ : a.out⁻¹ * b.out = g.val * h.val⁻¹ := by
            calc a.out⁻¹ * b.out = a.out⁻¹ * (b.out * h.val) * h.val⁻¹ := by group
                 _ = _ := by rw [← he]; group
          rw [h₁]; exact H.mul_mem g.2 (H.inv_mem h.2)
        simpa using e
      subst b
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
    · intro x
      let a : G ⧸ H := x
      have h : a.out⁻¹ * x ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' a)
      exact ⟨(a, ⟨_, h⟩), mul_inv_cancel_left _ _⟩
  let e := (Equiv.prodAssoc (Fin n) (G ⧸ H) H).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.ofBijective _ h).trans (Equiv.inv _)))
  have he : (fun z : (Fin n × (G ⧸ H)) × H =>
      leftPerm (Fin n) z.2.val⁻¹ (z.1.1, z.1.2.out⁻¹)) = e := by
    funext z
    change (z.1.1, z.2.val⁻¹ * z.1.2.out⁻¹) = (z.1.1, (z.1.2.out * z.2.val)⁻¹)
    rw [mul_inv_rev]
  rw [he]
  exact e.bijective

private theorem mat_inj_le (H : Subgroup G) [H.FiniteIndex]
    (A : Fin k → Fin n → MonoidAlgebra ℂ G) (hi : Function.Injective (mat H A)) :
    k ≤ Nat.card (Fin n × (G ⧸ H)) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let W := (⊤ : Submodule ℂ (Sq (Fin k × H)))
  have : CompleteSpace W :=
    (isClosed_univ : IsClosed (Set.univ : Set (Sq (Fin k × H)))).completeSpace_coe
  let p : H → Equiv.Perm (Fin k × H) := leftPerm (Fin k)
  let q : H → Equiv.Perm (Fin n × G) := fun h => leftPerm (Fin n) h.val⁻¹
  let a : Fin k → Fin k × H := fun i => (i, 1)
  let b : Fin n × (G ⧸ H) → Fin n × G := fun j => (j.1, j.2.out⁻¹)
  have ha : Function.Injective (fun z : Fin k × H => p z.2 (a z.1)) := by
    intro x y he
    simpa [p, a, leftPerm_apply] using he
  let T := (mat H A).comp W.subtypeL
  have hinter : ∀ h : H, ∃ U : W ≃ₗᵢ[ℂ] W, ∀ v : W,
      (∀ x, (U v).val x = v.val (p h x)) ∧ (∀ y, T (U v) (q h y) = T v y) := by
    intro h
    obtain ⟨U, hu⟩ := sqPerm_sub (p h) W (fun _ _ => trivial) (fun _ _ => trivial)
    refine ⟨U, fun v => ⟨fun y => by rw [hu]; rfl, ?_⟩⟩
    rintro ⟨j, x⟩
    change mat H A (U v).val (j, h.val⁻¹ * x) = mat H A v.val (j, x)
    rw [hu]; exact mat_perm H A v.val h j x
  let z : Fin k → W := fun i => ⟨lp.single 2 (a i) 1, trivial⟩
  have hz (i : Fin k) : ‖z i‖ ≤ 1 := by
    change ‖(lp.single 2 (a i) 1 : Sq (Fin k × H))‖ ≤ 1
    rw [lp.norm_single (by norm_num), norm_one]
  have h := orbit_bound p q a b ha (rightCosets H) W T (hi.comp Subtype.val_injective)
    hinter z 1 hz
  rw [Nat.card_eq_fintype_card]
  have h' : (k : ℝ) ≤ (Fintype.card (Fin n × (G ⧸ H)) : ℝ) := by
    simpa [z, lp.single_apply] using h
  exact_mod_cast h'

-- The finite-index cuts property implies the triangular rank bound.
theorem rankBound_of_virtualCuts (hc : VirtualCuts G) : RankBound G := by
  obtain ⟨H, _, hH⟩ := hc
  intro n
  refine ⟨Nat.card (Fin n × (G ⧸ H)), fun k hk A B ht hd => ?_⟩
  have h : ¬ Function.Injective (mat H A) := fun hi => hk.not_ge (mat_inj_le H A hi)
  rw [show Function.Injective (mat H A) ↔ _ from
    (LinearMap.ker_eq_bot (f := (mat H A).toLinearMap)).symm] at h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨fun i => subSq H (coord i v), fun j x => ?_, triangular H hH B ht hd v hv0⟩
  rw [← mat_apply, show mat H A v = 0 from hv]; rfl

-- Algebraic dual with the action transposed from right convolution.
def RegularDual (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] : Prop :=
  ∃ e : V ≃+ Module.Dual ℂ (Sq G), ∀ r : MonoidAlgebra ℂ G, ∀ v : V, ∀ x y : Sq G,
    (∀ g, y g = reg r x g) → e (r • v) x = e v y

private theorem dual_sum_zero {V : Type} [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V]
    (e : V ≃+ Module.Dual ℂ (Sq G)) (he : ∀ r : MonoidAlgebra ℂ G, ∀ v : V, ∀ x y : Sq G,
      (∀ g, y g = reg r x g) → e (r • v) x = e v y)
    (p : Fin k → Fin n → MonoidAlgebra ℂ G) (v : Fin k → Sq G)
    (hp : ∀ j x, ∑ i, reg (p i j) (v i) x = 0)
    (θ : (Fin n → MonoidAlgebra ℂ G) →ₗ[MonoidAlgebra ℂ G] V) :
    ∑ i, e (θ (p i)) (v i) = 0 := by
  let t : Fin n → V := fun j => θ (Pi.single j 1)
  have hθ (i : Fin k) : θ (p i) = ∑ j, p i j • t j := by
    have h : p i = ∑ j, p i j • (Pi.single j 1 : Fin n → MonoidAlgebra ℂ G) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    simp only [map_sum, map_smul, t]
  have h (r : MonoidAlgebra ℂ G) (y : V) (x : Sq G) :
      e (r • y) x = e y (regL r x) := he r y x _ (regL_apply r x)
  simp only [hθ, map_sum, LinearMap.sum_apply, h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : ∑ i, regL (p i j) (v i) = 0 := by
    apply lp.ext
    funext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [regL_apply]
    exact hp j x
  rw [← map_sum, h0, map_zero]

-- Under the rank bound, a countably generated projective submodule of a finite free module is
-- finitely generated if maps from it to the regular dual extend.
theorem fg_of_rankBound (hr : RankBound G) {V : Type} [AddCommGroup V]
    [Module (MonoidAlgebra ℂ G) V] (hv : RegularDual (G := G) V) {n : ℕ}
    (P : Submodule (MonoidAlgebra ℂ G) (Fin n → MonoidAlgebra ℂ G))
    [Module.Projective (MonoidAlgebra ℂ G) P]
    (hcount : ∃ s : Set P, s.Countable ∧ Submodule.span (MonoidAlgebra ℂ G) s = ⊤)
    (hext : ∀ ψ : P →ₗ[MonoidAlgebra ℂ G] V,
      ∃ θ : (Fin n → MonoidAlgebra ℂ G) →ₗ[MonoidAlgebra ℂ G] V, θ ∘ₗ P.subtype = ψ) :
    P.FG := by
  classical
  obtain ⟨e, he⟩ := hv
  obtain ⟨N, hN⟩ := hr n
  let R := MonoidAlgebra ℂ G
  obtain ⟨s, hsc, hss⟩ := hcount
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [← Submodule.fg_top, ← hss, Submodule.span_empty]
    exact Submodule.fg_bot
  obtain ⟨b, hb⟩ := hsc.exists_eq_range hne
  let π : (ℕ →₀ R) →ₗ[R] P := Finsupp.linearCombination R b
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, show π = Finsupp.linearCombination R b from rfl,
      Finsupp.range_linearCombination, ← hb, hss]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let S : Set ℕ := {j | ∃ z : P, σ z j ≠ 0 ∧ ∀ l, j < l → σ z l = 0}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨J, hJ, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    let a := J.orderEmbOfFin hcard
    have ha (i : Fin (N + 1)) : ∃ z : P, σ z (a i) ≠ 0 ∧ ∀ l, a i < l → σ z l = 0 :=
      hJ (J.orderEmbOfFin_mem hcard i)
    choose p hp hp' using ha
    let B : Fin (N + 1) → Fin (N + 1) → R := fun i j => σ (p i) (a j)
    obtain ⟨v, hv, j, x, hx⟩ := hN (N + 1) (Nat.lt_succ_self N) (fun i => (p i).val) B
      (fun i j hij => hp' i _ (a.strictMono hij)) hp
    let y := e.symm (lp.evalₗ (𝕜 := ℂ) (fun _ => ℂ) 2 x)
    let ψ : P →ₗ[R] V := LinearMap.toSpanSingleton R V y ∘ₗ (Finsupp.lapply (a j) ∘ₗ σ)
    obtain ⟨θ, hθ⟩ := hext ψ
    have hh := dual_sum_zero e he (fun i => (p i).val) v hv θ
    apply hx
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hh
    change _ = e ((θ ∘ₗ P.subtype) (p i)) (v i)
    rw [hθ]
    change _ = e (B i j • y) (v i)
    rw [he _ _ _ _ (regL_apply _ _), show e y = _ from e.apply_symm_apply _]
    exact (regL_apply _ _ _).symm
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hsupp (p : P) (i : ℕ) (hi : M < i) : σ p i = 0 := by
    by_contra hne
    have hsn : (σ p).support.Nonempty := ⟨i, Finsupp.mem_support_iff.mpr hne⟩
    let j := (σ p).support.max' hsn
    have hj : j ∈ S := ⟨p, Finsupp.mem_support_iff.mp (Finset.max'_mem _ _), fun k hk => by
      by_contra hk'
      exact hk.not_ge (Finset.le_max' _ k (Finsupp.mem_support_iff.mpr hk'))⟩
    exact hi.not_ge ((Finset.le_max' _ i (Finsupp.mem_support_iff.mpr hne)).trans (hM hj))
  rw [← Submodule.fg_top]
  refine ⟨(Finset.range (M + 1)).image b, ?_⟩
  refine eq_top_iff.mpr fun p _ => ?_
  have hp : p = π (σ p) := (LinearMap.congr_fun hσ p).symm
  rw [hp, show π = Finsupp.linearCombination R b from rfl, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hiM : i ≤ M := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hi (hsupp p i h)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hiM), rfl⟩

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
