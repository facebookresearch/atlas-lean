/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.SqMaps

/-!
# Finite intervals in an infinite cyclic quotient
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

variable {G I Z α : Type} [Group G] [AddCommGroup Z] [Module ℂ Z]

open Multiplicative

-- Write the cyclic quotient additively.
def ht (w : G →* Multiplicative ℤ) (g : G) : ℤ := toAdd (w g)

-- The height of a product is the sum of the heights.
theorem ht_mul (w : G →* Multiplicative ℤ) (x y : G) : ht w (x * y) = ht w x + ht w y := by
  rw [ht, map_mul]; rfl

-- Inversion negates the height.
theorem ht_inv (w : G →* Multiplicative ℤ) (x : G) : ht w x⁻¹ = -ht w x := by
  rw [ht, map_inv]; rfl

private theorem ht_pow (w : G →* Multiplicative ℤ) (t : G) (ht' : ht w t = 1) (j : ℕ) :
    ht w (t ^ j) = j := by simp [ht, map_pow, toAdd_pow, show toAdd (w t) = 1 from ht']

private theorem ht_ker (w : G →* Multiplicative ℤ) (h : w.ker) : ht w h.val = 0 := by
  rw [ht, MonoidHom.mem_ker.mp h.property]; rfl

variable (s : Finset α) (r : α → G) (A : α → (I → ℂ) →ₗ[ℂ] Z)
  (w : G →* Multiplicative ℤ) (D N : ℕ)

-- The system evaluated at one coordinate with the specified shifts and linear maps.
def sliceEq (x : G) (v : Sq (I × G)) : Z :=
  ∑ g ∈ s, A g (fun i => v (i, x * (r g)⁻¹))

private def window : Submodule ℂ (Sq (I × G)) where
  carrier := {v | (∀ i x, ht w x < 0 ∨ N ≤ ht w x → v (i, x) = 0) ∧
    ∀ x, D ≤ ht w x → ht w x < N → sliceEq s r A x v = 0}
  zero_mem' := by simp [sliceEq, show (fun _ : I => (0 : ℂ)) = 0 from rfl]
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i x hx => by simp [ha.1 i x hx, hb.1 i x hx], fun x hx hn => ?_⟩
    have h : sliceEq s r A x (a + b) = sliceEq s r A x a + sliceEq s r A x b := by
      rw [sliceEq, sliceEq, sliceEq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => map_add (A g) (fun i => a (i, x * (r g)⁻¹))
        (fun i => b (i, x * (r g)⁻¹))
    rw [h, ha.2 x hx hn, hb.2 x hx hn, add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i x hx => by simp [ha.1 i x hx], fun x hx hn => ?_⟩
    have h : sliceEq s r A x (c • a) = c • sliceEq s r A x a := by
      rw [sliceEq, sliceEq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ => map_smul (A g) c (fun i => a (i, x * (r g)⁻¹))
    rw [h, ha.2 x hx hn, smul_zero]

omit [Group G] in
private theorem sq_eval_cont (x : G) (i : I) : Continuous (fun v : Sq (I × G) => v (i, x)) :=
  (lp.evalCLM (𝕜 := ℂ) (fun _ => ℂ) 2 (i, x)).continuous

private theorem closed_slice [Finite I] (x : G) :
    IsClosed {v : Sq (I × G) | sliceEq s r A x v = 0} := by
  have he : {v : Sq (I × G) | sliceEq s r A x v = 0} =
      ⋂ l : Module.Dual ℂ Z, {v | l (sliceEq s r A x v) = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h l => by rw [h, map_zero], fun h => (Module.forall_dual_apply_eq_zero_iff ℂ _).mp h⟩
  rw [he]
  refine isClosed_iInter fun l => isClosed_eq ?_ continuous_const
  simp only [sliceEq, map_sum]
  let _ := Fintype.ofFinite I
  exact continuous_finsetSum s fun g _ => (l.comp (A g)).continuous_of_finiteDimensional.comp
    (continuous_pi fun i => sq_eval_cont _ i)

private theorem closed_window [Finite I] : IsClosed (window s r A w D N : Set (Sq (I × G))) := by
  change IsClosed {v : Sq (I × G) | (∀ i x, ht w x < 0 ∨ N ≤ ht w x → v (i, x) = 0) ∧
    ∀ x, D ≤ ht w x → ht w x < N → sliceEq s r A x v = 0}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (sq_eval_cont x i) continuous_const) (isClosed_iInter fun x =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => closed_slice s r A x)

private theorem window_perm (h : w.ker) (v : Sq (I × G)) (hv : v ∈ window s r A w D N) :
    sqPerm (leftPerm I h.val) v ∈ window s r A w D N := by
  have he : ∀ x, ht w (h.val * x) = ht w x := fun x => by rw [ht_mul, ht_ker, zero_add]
  refine ⟨fun i x hx => hv.1 i (h.val * x) (by rw [he]; exact hx), fun x hx hn => ?_⟩
  have h0 := hv.2 (h.val * x) (by rwa [he]) (by rwa [he])
  simpa only [sliceEq, sqPerm_apply, leftPerm_apply, mul_assoc] using h0

private def initialMap (w : G →* Multiplicative ℤ) (t : G) (D : ℕ) (I : Type) :
    (I × Fin D) × w.ker → I × G := fun p => (p.1.1, p.2.val * t ^ p.1.2.val)

private theorem initialMap_inj (t : G) (ht' : ht w t = 1) :
    Function.Injective (initialMap w t D I) := by
  rintro ⟨⟨i, d⟩, h⟩ ⟨⟨j, e⟩, k⟩ h₀
  obtain ⟨rfl, h₁⟩ := Prod.mk.inj (show (i, h.val * t ^ d.val) = (j, k.val * t ^ e.val) from h₀)
  have h₂ := congrArg (ht w) h₁
  rw [ht_mul, ht_mul, ht_ker, ht_ker, ht_pow w t ht', ht_pow w t ht'] at h₂
  have : d = e := Fin.ext (by omega)
  subst e
  have : h = k := Subtype.ext (mul_right_cancel h₁)
  subst k
  rfl

private theorem initial_zero (t : G) (ht' : ht w t = 1) (v : Sq (I × G))
    (hz : ∀ p, v (initialMap w t D I p) = 0) (x : G) (hx : 0 ≤ ht w x) (hd : ht w x < D)
    (i : I) : v (i, x) = 0 := by
  let d : Fin D := ⟨(ht w x).toNat, by omega⟩
  have h : x * (t ^ d.val)⁻¹ ∈ w.ker := by
    rw [MonoidHom.mem_ker]
    apply toAdd.injective
    change ht w _ = 0
    rw [ht_mul, ht_inv, ht_pow w t ht']
    dsimp only [d]
    omega
  simpa only [initialMap, inv_mul_cancel_right] using hz ((i, d), ⟨_, h⟩)

-- The system of shift equations has trivial kernel.
def onlyZero : Prop := ∀ v : Sq (I × G), (∀ x, sliceEq s r A x v = 0) → v = 0

private theorem slice_follows (hn : ∀ g ∈ s, 0 ≤ ht w (r g))
    (h₀ : onlyZero (s.filter fun g => ht w (r g) = 0) r A)
    (v : Sq (I × G)) (k : ℤ) (hprev : ∀ x, ht w x < k → ∀ i, v (i, x) = 0)
    (heq : ∀ x, ht w x = k → sliceEq s r A x v = 0) :
    ∀ x, ht w x = k → ∀ i, v (i, x) = 0 := by
  let z := mask {p : I × G | ht w p.2 = k} v
  have hz : z = 0 := by
    apply h₀
    intro y
    by_cases hy : ht w y = k
    · refine Eq.trans ?_ (heq y hy)
      rw [sliceEq, Finset.sum_filter, sliceEq]
      refine Finset.sum_congr rfl fun g hg => ?_
      have he : ht w (y * (r g)⁻¹) = k - ht w (r g) := by rw [ht_mul, ht_inv, hy, sub_eq_add_neg]
      split_ifs with h
      · congr 1
        funext i
        exact Set.indicator_of_mem (show ht w (y * (r g)⁻¹) = k by omega) _
      · have := hn g hg
        rw [show (fun i => v (i, y * (r g)⁻¹)) = 0 from funext (hprev _ (by omega)), map_zero]
    · refine Finset.sum_eq_zero fun g hg => ?_
      have he := (Finset.mem_filter.mp hg).2
      have h : (fun i => z (i, y * (r g)⁻¹)) = 0 := by
        funext i
        change z (i, y * (r g)⁻¹) = 0
        refine Set.indicator_of_notMem ?_ _
        change ht w (y * (r g)⁻¹) ≠ k
        rwa [ht_mul, ht_inv, he, neg_zero, add_zero]
      rw [h, map_zero]
  intro x hx i
  have h : z (i, x) = v (i, x) := Set.indicator_of_mem hx _
  rw [← h, hz]; rfl

private theorem window_unique (t : G) (ht' : ht w t = 1) (hn : ∀ g ∈ s, 0 ≤ ht w (r g))
    (h₀ : onlyZero (s.filter fun g => ht w (r g) = 0) r A)
    (v : Sq (I × G)) (hv : v ∈ window s r A w D N)
    (hz : ∀ p, v (initialMap w t D I p) = 0) : v = 0 := by
  have h : ∀ n : ℕ, ∀ x, ht w x < n → ∀ i, v (i, x) = 0 := by
    intro n
    induction n with
    | zero => exact fun x hx i => hv.1 i x (.inl (by omega))
    | succ n ih =>
      intro x hx
      by_cases hlt : ht w x < n
      · exact ih x hlt
      have he : ht w x = n := by omega
      by_cases hd : ht w x < D
      · exact initial_zero w D t ht' v hz x (by omega) hd
      by_cases hN : N ≤ ht w x
      · exact fun i => hv.1 i x (.inr hN)
      exact slice_follows s r A w hn h₀ v n ih (fun y hy => hv.2 _ (by omega) (by omega)) x he
  apply lp.ext
  funext p
  exact h ((ht w p.2).toNat + 1) p.2 (by omega) p.1

private theorem cut_solution (hn : ∀ g ∈ s, 0 ≤ ht w (r g))
    (hb : ∀ g ∈ s, ht w (r g) ≤ D) (v : Sq (I × G)) (hv : ∀ x, sliceEq s r A x v = 0)
    (a : G) : mask {p : I × G | 0 ≤ ht w p.2 ∧ ht w p.2 < N}
      (sqPerm (leftPerm I a) v) ∈ window s r A w D N := by
  constructor
  · intro i x hx
    rw [mask_apply, Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq]; omega
  · intro x hx hy
    rw [sliceEq, ← hv (a * x), sliceEq]
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1
    funext i
    rw [mask_apply, Set.indicator_of_mem, sqPerm_apply, leftPerm_apply, mul_assoc]
    simp only [Set.mem_ofPred_eq, ht_mul, ht_inv]
    have := hn g hg
    have := hb g hg
    omega

private theorem slice_estimate [Fintype I] (t : G) (ht' : ht w t = 1)
    (hn : ∀ g ∈ s, 0 ≤ ht w (r g)) (hb : ∀ g ∈ s, ht w (r g) ≤ D)
    (h₀ : onlyZero (s.filter fun g => ht w (r g) = 0) r A)
    (v : Sq (I × G)) (hv : ∀ x, sliceEq s r A x v = 0) (i : I) (x : G) :
    (N : ℝ) * ‖v (i, x)‖ ^ 2 ≤ ‖v‖ ^ 2 * Fintype.card (I × Fin D) := by
  let W := window s r A w D N
  have hW : CompleteSpace W := (closed_window s r A w D N).completeSpace_coe
  let p : w.ker → Equiv.Perm (I × G) := fun h => leftPerm I h.val
  let q : w.ker → Equiv.Perm ((I × Fin D) × w.ker) := fun h => leftPerm (I × Fin D) h⁻¹
  let a : Fin N → I × G := fun j => (i, t ^ j.val)
  let b : I × Fin D → (I × Fin D) × w.ker := fun j => (j, 1)
  let T := (sqSel (initialMap w t D I) (initialMap_inj w D t ht')).comp W.subtypeL
  have hi : Function.Injective T := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    let z := u₁ - u₂
    have hz : T z = 0 := by rw [show z = u₁ - u₂ from rfl, map_sub, hu, sub_self]
    apply Subtype.ext
    exact window_unique s r A w D N t ht' hn h₀ z.val z.2 (fun y =>
      congrArg (fun u : Sq ((I × Fin D) × w.ker) => u y) hz)
  let c : Fin N → W := fun j => ⟨_, cut_solution s r A w D N hn hb v hv (x * (t ^ j.val)⁻¹)⟩
  have hc (j : Fin N) : (c j).val (a j) = v (i, x) := by
    dsimp only [a, c]
    rw [mask_apply, Set.indicator_of_mem, sqPerm_apply, leftPerm_apply, inv_mul_cancel_right]
    simp only [Set.mem_ofPred_eq, ht_pow w t ht']
    omega
  have hc' (j : Fin N) : ‖c j‖ ≤ ‖v‖ :=
    (mask_norm _ _).trans_eq ((sqPerm _).norm_map v)
  have ha : Function.Injective (fun z : Fin N × w.ker => p z.2 (a z.1)) := by
    rintro ⟨j, h⟩ ⟨k, l⟩ e
    have e' : h.val * t ^ j.val = l.val * t ^ k.val := congrArg Prod.snd e
    have h₂ := congrArg (ht w) e'
    rw [ht_mul, ht_mul, ht_ker, ht_ker, ht_pow w t ht', ht_pow w t ht'] at h₂
    have : j = k := Fin.ext (by omega)
    subst k
    have : h = l := Subtype.ext (mul_right_cancel e')
    subst l
    rfl
  have hbij : Function.Bijective (fun z : (I × Fin D) × w.ker => q z.2 (b z.1)) := by
    have he : (fun z : (I × Fin D) × w.ker => q z.2 (b z.1)) =
        (Equiv.prodCongr (Equiv.refl (I × Fin D)) (Equiv.inv w.ker)) := by
      funext z
      simp [q, b, leftPerm_apply, Prod.map]
    rw [he]
    exact Equiv.bijective _
  have hinter : ∀ h : w.ker, ∃ U : W ≃ₗᵢ[ℂ] W, ∀ z : W,
      (∀ y, (U z).val y = z.val (p h y)) ∧ (∀ y, T (U z) (q h y) = T z y) := by
    intro h
    obtain ⟨U, hu⟩ := sqPerm_sub (p h) W (window_perm s r A w D N h) (by
      rw [show (p h).symm = p h⁻¹ from leftPerm_symm I h.val]
      exact window_perm s r A w D N h⁻¹)
    refine ⟨U, fun z => ⟨fun y => by rw [hu]; rfl, ?_⟩⟩
    rintro ⟨⟨l, d⟩, k⟩
    change (U z).val (initialMap w t D I (q h ((l, d), k))) =
      z.val (initialMap w t D I ((l, d), k))
    simp only [hu, sqPerm_apply, p, q, leftPerm_apply, initialMap, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]
  have hh := orbit_bound p q a b ha hbij W T hi hinter c ‖v‖ hc'
  simpa only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh

-- For finite I and nonnegative heights with a height-one element, uniqueness of the zero
-- solution at height zero implies it for the full system.
theorem onlyZero_of_cut [Finite I] (t : G) (ht' : ht w t = 1)
    (hn : ∀ g ∈ s, 0 ≤ ht w (r g)) (hb : ∀ g ∈ s, ht w (r g) ≤ D)
    (h₀ : onlyZero (s.filter fun g => ht w (r g) = 0) r A) : onlyZero s r A := by
  let _ := Fintype.ofFinite I
  intro v hv
  apply lp.ext
  funext p
  obtain ⟨i, x⟩ := p
  change v (i, x) = 0
  by_contra he
  have hpos : 0 < ‖v (i, x)‖ ^ 2 := pow_pos (norm_pos_iff.mpr he) 2
  obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ ^ 2 * Fintype.card (I × Fin D) / ‖v (i, x)‖ ^ 2)
  exact (not_lt_of_ge (slice_estimate s r A w D N t ht' hn hb h₀ v hv i x))
    ((div_lt_iff₀ hpos).mp hN)

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
