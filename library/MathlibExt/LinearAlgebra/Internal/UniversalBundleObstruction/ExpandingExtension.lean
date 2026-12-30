/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.ExpandingSpaces
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Extensions of expanding spaces at adjacent slopes
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module

universe u

private theorem adj_left {a b c d r w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hadj : a * d = b * c + 1) (h : a * w < c * r) :
    (a + b) * w + 1 < (c + d) * r := by
  apply lt_of_mul_lt_mul_left (a := a)
  · nlinarith only [Nat.mul_le_mul_left (a + b) (show a * w + 1 ≤ c * r from h),
      congrArg (· * r) hadj, Nat.zero_le r, ha, hb]
  · exact ha.le

private theorem adj_right {a b c d r w : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hadj : a * d = b * c + 1) (h : b * w < d * r) (hr : r ≤ b) :
    (a + b) * w < (c + d) * r := by
  apply lt_of_mul_lt_mul_left (a := b)
  · nlinarith only [Nat.mul_le_mul_left (a + b) (show b * w + 1 ≤ d * r from h),
      congrArg (· * r) hadj, hr, ha, hb]
  · exact hb.le

private theorem adj_num {a b c d r s w z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hadj : a * d = b * c + 1) (hs : s ≤ b)
    (hl : a * w < c * r ∨ (w = 0 ∧ r = 0) ∨ (w = c ∧ r = a))
    (hr : b * z < d * s ∨ (z = 0 ∧ s = 0) ∨ (z = d ∧ s = b))
    (hp : 0 < w + z) (hlt : w + z < c + d) (hns : z = d → 0 < r) :
    (a + b) * (w + z) < (c + d) * (r + s) := by
  rw [mul_add, mul_add]
  have he₁ : (a + b) * c + 1 = (c + d) * a := by nlinarith
  have he₂ : (a + b) * d = (c + d) * b + 1 := by nlinarith
  rcases hl with hl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hh := adj_left ha hb hadj hl
    rcases hr with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.add_lt_add (Nat.lt_of_succ_lt hh) (adj_right ha hb hadj hr hs)
    · simp only [mul_zero, add_zero]; omega
    · omega
  · rcases hr with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [mul_zero, zero_add] using adj_right ha hb hadj hr hs
    · omega
    · exact False.elim (lt_irrefl _ (hns rfl))
  · rcases hr with hr | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.add_lt_add (by omega) (adj_right ha hb hadj hr hs)
    · simp only [mul_zero, add_zero]; omega
    · omega

variable {k K A B E : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup B] [Module k B] [Module K B] [IsScalarTower k K B]
  [AddCommGroup E] [Module k E] [Module K E] [IsScalarTower k K E]

-- `K`-linear maps `i : A → E` and `p : E → B` with `i` injective and `range i = ker p`, and
-- `k`-subspaces `P`, `T`, `Q` of `A`, `E`, `B` with `i⁻¹ T = P` and `p T = Q`.
structure Extension (P : Submodule k A) (Q : Submodule k B) (T : Submodule k E)
    (i : A →ₗ[K] E) (p : E →ₗ[K] B) : Prop where
  injective : Function.Injective i
  exact : LinearMap.range i = LinearMap.ker p
  preimage : T.comap (i.restrictScalars k) = P
  image : T.map (p.restrictScalars k) = Q

variable {P : Submodule k A} {Q : Submodule k B} {T : Submodule k E}
  {i : A →ₗ[K] E} {p : E →ₗ[K] B}

private theorem comap_dim {F X Y : Type u} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (i : X →ₗ[F] Y) (U : Submodule F Y)
    (hi : Function.Injective i) :
    finrank F (U.comap i) = finrank F (U ⊓ LinearMap.range i : Submodule F Y) := by
  let j := i.comp (U.comap i).subtype
  have hj : Function.Injective j := hi.comp (U.comap i).subtype_injective
  have hr : LinearMap.range j = U ⊓ LinearMap.range i := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.property, ⟨v.val, rfl⟩⟩
    · rintro ⟨hx, ⟨v, rfl⟩⟩
      exact ⟨⟨v, hx⟩, rfl⟩
  rw [← hr, LinearMap.finrank_range_of_inj hj]

-- Dimension of a finite-dimensional subspace, split into its two pieces.
theorem Extension.dim (H : Extension P Q T i p) (W : Submodule k E) [FiniteDimensional k W] :
    finrank k W = finrank k (W.comap (i.restrictScalars k)) + finrank k (W.map
      (p.restrictScalars k)) := by
  rw [comap_dim (i.restrictScalars k) W H.injective, LinearMap.range_restrictScalars, H.exact,
    ← LinearMap.ker_restrictScalars, add_comm, map_inf_ker_dim]

-- Rank of a finite-dimensional subspace over the larger field, split into its two pieces.
private theorem Extension.rank (H : Extension P Q T i p)
    (W : Submodule K E) [FiniteDimensional K W] :
    finrank K W = finrank K (W.comap i) + finrank K (W.map p) := by
  rw [comap_dim _ _ H.injective, H.exact, add_comm, map_inf_ker_dim]

variable [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K E]
  [FiniteDimensional k P] [FiniteDimensional k Q]

omit [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K E] in
-- Finiteness of the middle section space in an extension.
theorem Extension.finite (H : Extension P Q T i p) : FiniteDimensional k T := by
  let f : T →ₗ[k] Q := ((p.restrictScalars k).domRestrict T).codRestrict Q
    (fun t ↦ H.image ▸ (show p t.val ∈ T.map (p.restrictScalars k) from ⟨t.val, t.property, rfl⟩))
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← H.image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let g := i.restrictScalars k
  have ht : T ≤ (P.map g) ⊔ LinearMap.range (T.subtype.comp s) := by
    intro x hx
    let z : T := ⟨x, hx⟩
    let y := s (f z)
    have hpy : p y.val = p x := congrArg (fun t : Q ↦ t.val) (LinearMap.congr_fun hs (f z))
    have hker : x - y.val ∈ LinearMap.range i := by
      rw [H.exact, LinearMap.mem_ker, map_sub, hpy, sub_self]
    obtain ⟨v, hv⟩ := hker
    have hP : v ∈ P := by
      rw [← H.preimage]
      change i v ∈ T
      rw [hv]
      exact T.sub_mem hx y.property
    exact Submodule.mem_sup.mpr ⟨x - y.val, ⟨v, hP, hv⟩, y.val, ⟨f z, rfl⟩, sub_add_cancel _ _⟩
  exact Submodule.finiteDimensional_of_le ht

omit [Algebra k K] [IsScalarTower k K A] in
private theorem trichotomy (h : Expands K P) {W : Submodule k A} {R : Submodule K A}
    (hw : W ≤ P) (hi : ∀ v ∈ W, v ∈ R) :
    finrank K A * finrank k W < finrank k P * finrank K R ∨
    (finrank k W = 0 ∧ finrank K R = 0) ∨ (finrank k W = finrank k P ∧ finrank K R =
      finrank K A) := by
  by_cases he : finrank K A * finrank k W < finrank k P * finrank K R
  · exact .inl he
  rcases (h.bound hw hi).2 (not_lt.mp he) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp

omit [FiniteDimensional K B] [FiniteDimensional K E] [FiniteDimensional k Q] in
private theorem image_full (hq : Expands K Q) {W : Submodule k E} {R : Submodule K E}
    (he : W.map (p.restrictScalars k) = Q) (hr : ∀ v ∈ W, v ∈ R) : R.map p = ⊤ := by
  apply top_unique
  rw [← hq.full, ← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, hr v hv, rfl⟩

omit [FiniteDimensional k P] [FiniteDimensional K B] in
private theorem Extension.nonsplit_aux (H : Extension P Q T i p) (hq : Expands K Q)
    (hns : ∀ s : B →ₗ[K] E, p.comp s = LinearMap.id → (∀ v ∈ Q, s v ∈ T) → False)
    (W : Submodule k E) (hw : W ≤ T) (R : Submodule K E) (hr : ∀ v ∈ W, v ∈ R)
    (he : finrank k (W.map (p.restrictScalars k)) = finrank k Q) : 0 < finrank K (R.comap i) := by
  have hm := Submodule.eq_of_le_of_finrank_le ((Submodule.map_mono hw).trans_eq H.image) he.ge
  by_contra! hn
  have h0 := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  let f := p.domRestrict R
  have hf : Function.Bijective f := by
    refine ⟨?_, LinearMap.range_eq_top.mp ((LinearMap.range_domRestrict _ _).trans
      (image_full hq hm hr))⟩
    intro x y hxy
    have hk : x.val - y.val ∈ LinearMap.range i := by
      rw [H.exact, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨a, ha⟩ := hk
    have ha' : a ∈ R.comap i := by
      change i a ∈ R
      rw [ha]
      exact R.sub_mem x.property y.property
    rw [h0, Submodule.mem_bot] at ha'
    rw [ha', map_zero] at ha
    exact Subtype.ext (sub_eq_zero.mp ha.symm)
  let e := LinearEquiv.ofBijective f hf
  apply hns (R.subtype.comp e.symm.toLinearMap)
  · exact LinearMap.ext (fun v ↦ e.apply_symm_apply v)
  · intro v hv
    rw [← hm] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    change (e.symm (e ⟨x, hr x hx⟩)).val ∈ T
    rw [e.symm_apply_apply]
    exact hw hx

-- Let `T` be an extension of `Q ⊆ B` by `P ⊆ A`, with `A`, `B`, `E` finite-dimensional over `K`,
-- `A` and `B` nonzero, and `P`, `Q` finite-dimensional over `k` and expanding. If
-- `dim_K A · dim_k Q = dim_K B · dim_k P + 1` and no `K`-linear section of `p` maps `Q` into `T`,
-- then `T` is expanding.
theorem Extension.expands (H : Extension P Q T i p) (hp : Expands K P) (hq : Expands K Q)
    (ha : 0 < finrank K A) (hb : 0 < finrank K B)
    (hadj : finrank K A * finrank k Q = finrank K B * finrank k P + 1)
    (hns : ∀ s : B →ₗ[K] E, p.comp s = LinearMap.id → (∀ v ∈ Q, s v ∈ T) → False) :
    Expands K T := by
  have := H.finite
  have hT : finrank k T = finrank k P + finrank k Q := by
    rw [H.dim T, H.preimage, H.image]
  let R := Submodule.span K (T : Set E)
  have hR : R.comap i = ⊤ := by
    apply top_unique
    rw [← hp.full]
    refine Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span ?_
    exact (show x ∈ T.comap (i.restrictScalars k) by rw [H.preimage]; exact hx)
  have hQ : R.map p = ⊤ := image_full hq H.image (fun _ hx ↦ Submodule.subset_span hx)
  have hE : finrank K E = finrank K A + finrank K B := by
    have hdim := H.rank (⊤ : Submodule K E)
    have htop : (⊤ : Submodule K E).map p = ⊤ :=
      top_unique (hQ.ge.trans (Submodule.map_mono le_top))
    rwa [Submodule.comap_top, htop, finrank_top, finrank_top, finrank_top] at hdim
  refine ⟨by rw [hT]; exact Nat.add_pos_left hp.pos _, ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_le le_top
    change finrank K (⊤ : Submodule K E) ≤ finrank K R
    rw [H.rank R, hQ, hR, finrank_top, finrank_top, finrank_top, hE]
  intro W hw hn hne
  have : FiniteDimensional k W := Submodule.finiteDimensional_of_le hw
  let S := Submodule.span K (W : Set E)
  have h1 := trichotomy hp (W := W.comap (i.restrictScalars k)) (R := S.comap i)
    ((Submodule.comap_mono hw).trans_eq H.preimage) (fun _ hx ↦ Submodule.subset_span hx)
  have h2 := trichotomy hq (W := W.map (p.restrictScalars k)) (R := S.map p)
    ((Submodule.map_mono hw).trans_eq H.image) (by
      rintro _ ⟨v, hv, rfl⟩; exact ⟨v, Submodule.subset_span hv, rfl⟩)
  have hl := lt_of_le_of_ne (Submodule.finrank_mono hw)
    (fun he ↦ hne (Submodule.eq_of_le_of_finrank_le hw he.ge))
  have hpos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn)
  change _ < _ * finrank K S
  rw [hE, hT, H.dim W, H.rank S]
  exact adj_num ha hb hp.pos hq.pos hadj (Submodule.finrank_le _) h1 h2
    (by rwa [← H.dim W]) (by rwa [← H.dim W, ← hT])
    (H.nonsplit_aux hq hns W hw S fun _ hx ↦ Submodule.subset_span hx)

end MathlibExt.LinearAlgebra.SectionPencil.Internal
