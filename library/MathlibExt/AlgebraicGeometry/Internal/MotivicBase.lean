/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicOnModel

/-!
# The rational base of the two surface fields

Assume `a ≠ 0`, `model a` elliptic, characteristic other than five and four distinct branch values.
We test constancy of a weighted parameter of exponent coprime to five by embedding into a cubic
function field over algebraically closed constants.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open IntermediateField Elliptic

variable {k K H : Type} [Field k] [Field K] [Field H] [Algebra k K] {a : k} {r : Fin 4 → k}
  {m : ℕ} {t u x y : K}

/-- An affine solution of the twist equation with distinguished parameter `t`. -/
def Weighted (a : k) (r : Fin 4 → k) (m : ℕ) (x y t u : K) : Prop :=
  let b := algebraMap k K a
  OnModel b x y ∧ four r t ≠ 0 ∧ u ≠ 0 ∧ weight b x y = b * four r t ^ m * u ^ 5

/-- Read a weighted point from a field embedding. -/
theorem weighted_image [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (i : CubicField a →ₐ[k] K) (hm : 0 < m) (he : i (w a) = four r t ^ m * u ^ 5) :
    Weighted a r m (i (Xf (model a))) (i (Yf (model a))) t u := by
  have hn : i (w a) ≠ 0 := (_root_.map_ne_zero _).mpr
    (fun h => w_not_fifth ha hΔ 0 (by simp [h]))
  rw [he] at hn
  refine ⟨image_model i, ?_, ?_, ?_⟩
  · exact fun h => hn (by rw [h, zero_pow hm.ne', zero_mul])
  · exact fun h => hn (by simp [h])
  · rw [image_weight, div_eq_iff ((_root_.map_ne_zero _).mpr ha)] at he
    rw [he]; ring

/-- For `a ≠ 0`, elliptic `model a`, characteristic other than five, injective `r` and `m` coprime
to five, any embedding compatible with `k → H` into the cubic field over algebraically closed `H`
sends the parameter of `Weighted a r m x y t u` to a scalar. -/
theorem Weighted.constant_image [IsAlgClosed H] (h : Weighted a r m x y t u) (ha : a ≠ 0)
    (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0) (hr : Function.Injective r)
    (hm : Nat.Coprime 5 m) (i : k →+* H) (f : K →+* CubicField (i a))
    (hf : ∀ c, f (algebraMap k K c) = algebraMap H _ (i c)) :
    ∃ c : H, f t = algebraMap H _ c := by
  obtain ⟨he, ht, hu, hw⟩ := h
  have hA := he.map f
  rw [hf] at hA
  have h₅' : (5 : H) ≠ 0 := by simpa only [map_ofNat, map_zero] using i.injective.ne h₅
  have heq : f (four r t) = four (i ∘ r) (f t) := by
    simp only [four, map_prod, map_sub, hf, Function.comp_apply]
  apply constant_of_weight ((_root_.map_ne_zero _).mpr ha) (elliptic_map_model i hΔ) h₅'
    (i.injective.comp hr) hm (by rw [← heq]; exact (_root_.map_ne_zero _).mpr ht)
    ((_root_.map_ne_zero f).mpr hu) (x := f x) (y := f y) hA
  have h' := congrArg f hw
  rw [weight_map, map_mul, map_mul, map_pow, map_pow, hf, heq] at h'
  exact h'

/-- The generic fibre viewed over the distinguished rational field, before stabilisation. -/
private theorem Surface.geometric {i : CubicField a →ₐ[k] K} (hs : Surface i t u)
    (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0)
    (hx : Transcendental k⟮t⟯ (i (Xf (model a)))) {c : K} (hc : c ∈ k⟮t⟯) (hn : c ≠ 0)
    (he : i (w a) = c * u ^ 5) (H : Type) [Field H] [Algebra k⟮t⟯ H] [IsAlgClosed H] :
    let l := (algebraMap k⟮t⟯ H).comp (algebraMap k k⟮t⟯)
    ∃ f : K →+* CubicField (l a), (∀ b, f (algebraMap k K b) = algebraMap H _ (l b)) ∧
      ∀ z d, f z = algebraMap H _ d → z ∈ k⟮t⟯ := by
  intro l
  let A := k⟮t⟯
  let b := algebraMap k A a
  let x := i (Xf (model a))
  let y := i (Yf (model a))
  have hxy : OnModel (algebraMap A K b) x y := image_model i
  obtain ⟨j, hjx, hjy⟩ := map_of_model hxy hx
  have hw : j (w b) = algebraMap A K (⟨c, hc⟩ : A) * u ^ 5 := by
    rw [image_weight, hjx, hjy]
    rw [image_weight] at he
    exact he
  have hg (L : IntermediateField A K) (hj : ∀ z, j z ∈ L) (hu : u ∈ L) : L = ⊤ := by
    have hx' : x ∈ L := hjx ▸ hj _
    have hy' : y ∈ L := hjy ▸ hj _
    have hh := hs.generate (L.restrictScalars k) (contains_model _ i hx' hy')
      (L.algebraMap_mem (AdjoinSimple.gen k t)) hu
    exact top_unique (fun z _ => show z ∈ L.restrictScalars k from hh.symm ▸ mem_top)
  have hb : b ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have h₅' : (5 : A) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap k A).injective.ne h₅
  have hn' : (⟨c, hc⟩ : A) ≠ 0 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨f, hf, hsc⟩ := fibre_embedding (H := H) hb (elliptic_map_model _ hΔ) h₅' j hn' hw hg
  refine ⟨f, fun d => hf (algebraMap k A d), ?_⟩
  intro z d hz
  obtain ⟨b, rfl⟩ := hsc z d hz
  exact b.property

/-- For `a ≠ 0`, elliptic `model a`, characteristic other than five and injective `r`, let
`Surface i t u` satisfy `i (w a) = four r t ^ n * u ^ 5`, with `four r t ≠ 0` and first cubic
coordinate transcendental over `k⟮t⟯`. If `m` is coprime to five, the parameter `T` of any
`Weighted a r m x y T U` belongs to `k⟮t⟯`. -/
private theorem Surface.parameter_mem {i : CubicField a →ₐ[k] K} (hs : Surface i t u)
    (ha : a ≠ 0) (hΔ : (model a).IsElliptic) (h₅ : (5 : k) ≠ 0)
    (hx : Transcendental k⟮t⟯ (i (Xf (model a)))) (hr : Function.Injective r)
    {n : ℕ} (ht : four r t ≠ 0) (he : i (w a) = four r t ^ n * u ^ 5)
    {T U : K} (hm : Nat.Coprime 5 m) (hw : Weighted a r m x y T U) : T ∈ k⟮t⟯ := by
  have hmem : four r t ∈ k⟮t⟯ := by
    unfold four
    exact prod_mem (fun l _ => k⟮t⟯.sub_mem (mem_adjoin_simple_self _ _) (k⟮t⟯.algebraMap_mem _))
  obtain ⟨f, hf, hsc⟩ := hs.geometric ha hΔ h₅ hx (pow_mem hmem n) (pow_ne_zero _ ht) he
    (AlgebraicClosure k⟮t⟯)
  obtain ⟨c, hc⟩ := hw.constant_image ha hΔ h₅ hr hm _ f hf
  exact hsc T c hc

/-- Over algebraically closed `k` of characteristic other than five, take `a ≠ 0` with elliptic
`model a` and nonzero `c₄,c₆`, and four distinct values `r` starting at zero. Suppose
`Surface i t u` and `Surface j T U` are presentations of the same field, each first cubic
coordinate transcendental over its parameter field. Then `i (w a) = four r t * u ^ 5`
and `j (w a) = four r T ^ 2 * U ^ 5` cannot both hold. -/
theorem no_tame_surface [IsAlgClosed k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) (h₅ : (5 : k) ≠ 0)
    (hr : Function.Injective r) (hr₀ : r 0 = 0) {T U : K} {i j : CubicField a →ₐ[k] K}
    (h₁ : Surface i t u) (h₂ : Surface j T U)
    (hti : Transcendental k⟮t⟯ (i (Xf (model a))))
    (hTj : Transcendental k⟮T⟯ (j (Xf (model a))))
    (hx : i (w a) = four r t * u ^ 5) (hy : j (w a) = four r T ^ 2 * U ^ 5) : False := by
  have hx' : i (w a) = four r t ^ 1 * u ^ 5 := by rw [pow_one]; exact hx
  have hP := weighted_image ha hΔ i (by decide : 0 < 1) hx'
  have hQ := weighted_image ha hΔ j (by decide : 0 < 2) hy
  apply no_same_base ha hΔ h₄ h₆ hr hr₀ h₁ h₂ hx hy
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact h₁.parameter_mem ha hΔ h₅ hti hr hP.2.1 hx' (by decide) hQ
  · exact h₂.parameter_mem ha hΔ h₅ hTj hr hQ.2.1 hy (by decide) hP

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
