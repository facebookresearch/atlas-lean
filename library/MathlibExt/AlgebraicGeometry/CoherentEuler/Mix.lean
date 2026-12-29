/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Compare
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Finiteness
public import MathlibExt.Topology.KrullDimension

/-!
# Mixed differences of Euler characteristics

For sheaves of modules `L₁, …, L_d` and `F` on a scheme over a field, `mix f d L F` is the iterated
difference of the Euler characteristic of `F` twisted by the `L_i`.

* `mix_add`: for line bundles on a proper scheme, it is additive in short exact sequences of
  coherent sheaves.
* `mix_eq_zero`: for line bundles on a proper scheme, it is zero on coherent sheaves supported in a
  closed subset of dimension less than `d`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian CategoryTheory.MonoidalCategory

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn)

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

/-- **Mixed difference of Euler characteristics.** Let `f : X ⟶ Spec K` be a morphism of schemes
with `K` a field, and `L₁, …, L_d` and `F` sheaves of modules on `X`. The mixed difference
`D(L₁, …, L_d; F)` is the integer defined by induction on `d`: for `d = 0` it is the Euler
characteristic of `F` (`chi`), and `D(L₁, …, L_{d+1}; F)` is
`D(L₁, …, L_d; L_{d+1} ⊗ F) - D(L₁, …, L_d; F)`. -/
def mix : (d : ℕ) → (Fin d → X.Modules) → X.Modules → ℤ
  | 0, _, F => chi f F
  | d + 1, L, F => mix d (Fin.init L) (L (Fin.last d) ⊗ F) - mix d (Fin.init L) F

theorem mix_zero (L : Fin 0 → X.Modules) (F : X.Modules) : mix f 0 L F = chi f F := rfl

theorem mix_succ (d : ℕ) (L : Fin (d + 1) → X.Modules) (F : X.Modules) : mix f (d + 1) L F =
    mix f d (Fin.init L) (L (Fin.last d) ⊗ F) - mix f d (Fin.init L) F := rfl

theorem mix_congr (d : ℕ) (L : Fin d → X.Modules) {F G : X.Modules} (e : F ≅ G) :
    mix f d L F = mix f d L G := by
  induction d generalizing F G with
  | zero => exact chi_congr e
  | succ d ih => rw [mix_succ, mix_succ, ih _ e, ih _ (whiskerLeftIso _ e)]

/-- **Additivity of the mixed difference.** Let `f : X ⟶ Spec K` be a proper morphism of schemes
with `K` a field, `L₁, …, L_d` line bundles on `X`, and `0 → F₁ → F₂ → F₃ → 0` a short exact
sequence of coherent sheaves of modules on `X` (`IsCoh`). Then the mixed difference (`mix`) of `F₂`
in `L₁, …, L_d` is the sum of those of `F₁` and `F₃`. -/
theorem mix_add [IsProper f] (d : ℕ) (L : Fin d → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : IsCoh S.X₁) (h₂ : IsCoh S.X₂)
    (h₃ : IsCoh S.X₃) : mix f d L S.X₂ = mix f d L S.X₁ + mix f d L S.X₃ := by
  induction d generalizing S with
  | zero =>
    exact chi_add hS (finCoh_of_isProper f h₁) (finCoh_of_isProper f h₂)
      (finCoh_of_isProper f h₃)
  | succ d ih =>
    have hL' (i) : IsLineBundle (Fin.init L i) := hL _
    have e₁ := ih _ hL' S hS h₁ h₂ h₃
    have e₂ := ih _ hL' _ (shortExact_twist (hL (Fin.last d)) hS) (h₁.twist (hL _))
      (h₂.twist (hL _)) (h₃.twist (hL _))
    have e₂' : mix f d (Fin.init L) (L (Fin.last d) ⊗ S.X₂) =
      mix f d (Fin.init L) (L (Fin.last d) ⊗ S.X₁) +
        mix f d (Fin.init L) (L (Fin.last d) ⊗ S.X₃) := e₂
    rw [mix_succ, mix_succ, mix_succ, e₁, e₂']
    ring

theorem mix_of_isZero (d : ℕ) (L : Fin d → X.Modules) {F : X.Modules} (hF : IsZero F) :
    mix f d L F = 0 := by
  induction d generalizing F with
  | zero =>
    rw [mix_zero, chi_eq_sum (N := 0) fun n _ ↦ H.subsingleton_of_isZero hF n, Finset.range_zero,
      Finset.sum_empty]
  | succ d ih =>
    have h : IsZero (L (Fin.last d) ⊗ F) := (tensorLeft (L (Fin.last d))).map_isZero hF
    rw [mix_succ, ih _ hF, ih _ h, sub_zero]

private theorem isZero_of_suppIn_empty {F : X.Modules} (h : SuppIn F ∅) : IsZero F :=
  isZero_of_affine fun U _ ↦ h U (Set.disjoint_empty _)

/-- **The mixed difference vanishes on small supports.** Let `f : X ⟶ Spec K` be a proper morphism
of schemes with `K` a field, `L₁, …, L_d` line bundles on `X`, and `F` a coherent sheaf of modules
on `X` (`IsCoh`). Let `T` be a closed subset of `X` of Krull dimension less than `d` such that the
sections of `F` over the open subsets disjoint from `T` are zero. Then the mixed difference (`mix`)
of `F` in `L₁, …, L_d` is zero. -/
theorem mix_eq_zero [IsProper f] (d : ℕ) (L : Fin d → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    {F : X.Modules} (hF : IsCoh F) {T : Set X} (hT : IsClosed T) (hFT : SuppIn F T)
    (hdim : topologicalKrullDim T < d) : mix f d L F = 0 := by
  have := isSeparated_of_isProper f
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  have hX : AffInf X := affInf_of_isSeparated
  induction d generalizing F T with
  | zero =>
    refine mix_of_isZero f 0 L (isZero_of_suppIn_empty (hFT.mono ?_))
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun h ↦ hne h.le
    have : Nonempty (IrreducibleCloseds T) := ⟨⟨closure {⟨x, hx⟩},
      isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact absurd hdim (not_lt.2 (Order.krullDim_nonneg (α := IrreducibleCloseds T)))
  | succ d ih =>
    have hL' (i) : IsLineBundle (Fin.init L i) := hL _
    let L₀ := L (Fin.last d)
    have hL₀ : IsLineBundle L₀ := hL _
    let φ := mix f d (Fin.init L)
    have add := mix_add f d (Fin.init L) hL'
    have add' (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : IsCoh S.X₁) (h₂ : IsCoh S.X₂)
        (h₃ : IsCoh S.X₃) : φ (L₀ ⊗ S.X₂) = φ (L₀ ⊗ S.X₁) + φ (L₀ ⊗ S.X₃) :=
      add _ (shortExact_twist hL₀ hS) (h₁.twist hL₀) (h₂.twist hL₀) (h₃.twist hL₀)
    rw [mix_succ, sub_eq_zero]
    refine coherent_devissage hX T (fun F ↦ φ (L₀ ⊗ F) = φ F)
      (fun {F G} e h ↦ ?_) (fun S hS h₁ h₂ h₃ _ e₁ e₃ ↦ ?_) (fun S hS h₁ h₂ h₃ _ e₂ e₃ ↦ ?_)
      (fun Z i _ _ hi _ ↦ ?_) (fun F hF ↦ ?_) hT hF hFT
    · have h₁ : φ F = φ G := mix_congr f d _ e
      have h₂ : φ (L₀ ⊗ F) = φ (L₀ ⊗ G) := mix_congr f d _ (whiskerLeftIso L₀ e)
      rw [← h₁, ← h₂, h]
    · rw [add' S hS h₁ h₂ h₃, e₁, e₃]
      exact (add S hS h₁ h₂ h₃).symm
    · have h₄ := add' S hS h₁ h₂ h₃
      have h₅ : φ S.X₂ = φ S.X₁ + φ S.X₃ := add S hS h₁ h₂ h₃
      rw [e₂, e₃, h₅] at h₄
      exact (add_right_cancel h₄).symm
    · let G := (Scheme.Modules.pushforward i).obj (structureModule Z)
      have hG : IsCoh G := isCoh_structureModule.pushforward i
      have hR : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
      have hGR : SuppIn G (Set.range i) := suppIn_pushforward_structureModule i
      have hRi : IsIrreducible (Set.range i) := isIrreducible_range i
      -- an affine open neighbourhood of the generic point on which the line bundle is trivial
      obtain ⟨U, s, hηU, hs⟩ := exists_frame hL₀ (i (genericPoint Z))
      obtain ⟨_, ⟨V, hV, rfl⟩, hηV, hVU⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (a := i (genericPoint Z)) hηU U.isOpen
      have hVU' : V ≤ U := hVU
      have hs' : IsFrameOn (rs L₀ hVU' s) V := (hs.map (homOfLE hVU')).mono hVU'
      refine (eq_twist hX hL₀ hV hs' hR hG hGR φ add fun M hM hMT ↦ ?_).symm
      refine ih _ hL' hM (hR.sdiff V.isOpen) hMT ?_
      have h₁ := hRi.topologicalKrullDim_add_one_le_of_isClosed_of_ne (hR.sdiff V.isOpen)
        Set.sdiff_subset fun h ↦ (h.ge ⟨genericPoint Z, rfl⟩).2 hηV
      have h₂ : topologicalKrullDim (Set.range i) ≤ topologicalKrullDim T :=
        (Topology.IsEmbedding.inclusion hi).isInducing.topologicalKrullDim_le
      have h₃ := (h₁.trans h₂).trans_lt hdim
      push_cast at h₃
      exact lt_of_add_lt_add_right h₃
    · have h₁ : φ F = 0 := mix_of_isZero f d _ hF
      have h₂ : φ (L₀ ⊗ F) = 0 := mix_of_isZero f d _ ((tensorLeft L₀).map_isZero hF)
      rw [h₁, h₂]

end MathlibExt.AlgebraicGeometry.ModulesCohomology
