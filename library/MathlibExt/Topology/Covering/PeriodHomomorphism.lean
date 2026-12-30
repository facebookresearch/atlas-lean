/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Connected.LocallyPathConnected

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Periods of a family of functions with locally constant differences

Let `U i` be an open cover of a space `X` and let `v i` be functions on `X` with values in an
abelian group `A` whose differences are locally constant on the overlaps `U i ∩ U j`, such as local
primitives of a closed differential form, or local harmonic conjugates of a harmonic function. Such
a family is a multivalued function. Continuing it along a loop changes its value by an element of
`A`, the period of the loop, which depends only on the homotopy class. The periods form a
homomorphism from the fundamental group to `A`, and they vanish exactly when the family comes from
one function on `X` (`FundamentalGroup.exists_periodHom`).

The continuation along a path, or along a homotopy, is a section of the covering space with fibre
`A` glued from the products `U i × A` by the differences `v i - v j`.
-/

open Set Filter Topology unitInterval

/-- A family of functions, one on each member of an open cover, whose differences are locally
constant on the overlaps. -/
private structure LocallyConstantCocycle (ι X A : Type*) [TopologicalSpace X] [AddCommGroup A] where
  U : ι → Set X
  isOpen_U : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  v : ι → X → A
  sub_eq : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, v i y - v j y = v i x - v j x

namespace LocallyConstantCocycle

variable {ι X Y Z A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup A] {c : LocallyConstantCocycle ι X A}

variable (c) in
/-- The function `w` is a branch, along the map `g`, of the multivalued function given by `c`. -/
private def IsBranch (g : Y → X) (w : Y → A) : Prop :=
  ∀ i, ∀ y, g y ∈ c.U i → ∀ᶠ y' in 𝓝 y, w y' - c.v i (g y') = w y - c.v i (g y)

private lemma IsBranch.comp {g : Y → X} {w : Y → A} (h : c.IsBranch g w) {f : Z → Y}
    (hf : Continuous f) : c.IsBranch (g ∘ f) (w ∘ f) := fun i z hz ↦
  hf.continuousAt.eventually (h i (f z) hz)

/-- Two branches along the same map differ by a constant. -/
private lemma IsBranch.sub_eq_sub {g : Y → X} {w w' : Y → A} (h : c.IsBranch g w)
    (h' : c.IsBranch g w') [PreconnectedSpace Y] (y y' : Y) : w y - w y' = w' y - w' y' := by
  have hlc : IsLocallyConstant (fun y ↦ w y - w' y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨i, hi⟩ := c.cover (g y)
    filter_upwards [h i y hi, h' i y hi] with z h1 h2
    simpa using congrArg₂ (· - ·) h1 h2
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ y')

/-- Branches along a constant map are constant. -/
private lemma IsBranch.eq_of_const {x : X} {w : Y → A} (h : c.IsBranch (fun _ ↦ x) w)
    [PreconnectedSpace Y] (y y' : Y) : w y = w y' := by
  have h0 : c.IsBranch (fun _ : Y ↦ x) (fun _ ↦ (0 : A)) := fun i y _ ↦ by simp
  simpa [sub_eq_zero] using h.sub_eq_sub h0 y y'

variable (c) in
/-- Branches exist along maps from simply connected and locally path-connected spaces. -/
private lemma exists_isBranch [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] {g : Y → X}
    (hg : Continuous g) : ∃ w, c.IsBranch g w := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  choose idx hidx using fun y ↦ c.cover (g y)
  -- the covering space glued from the products `g ⁻¹' U i × A` by the differences `v i - v j`
  let Z : FiberBundleCore ι Y A :=
    { baseSet := fun i ↦ g ⁻¹' c.U i
      isOpen_baseSet := fun i ↦ (c.isOpen_U i).preimage hg
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j y a ↦ a + (c.v i (g y) - c.v j (g y))
      coordChange_self := fun i y _ a ↦ by simp
      continuousOn_coordChange := fun i j ↦ by
        rintro ⟨y, a⟩ ⟨⟨hi, hj⟩, -⟩
        have h1 : ∀ᶠ p : Y × A in 𝓝 (y, a), a + (c.v i (g y) - c.v j (g y)) =
            p.2 + (c.v i (g p.1) - c.v j (g p.1)) := by
          rw [nhds_prod_eq, nhds_discrete A]
          filter_upwards [(hg.continuousAt.eventually (c.sub_eq i j (g y) ⟨hi, hj⟩)).prod_inl
            (pure a), (eventually_pure.mpr rfl : ∀ᶠ b in pure a, b = a).prod_inr (𝓝 y)] with p h3 h4
          rw [h3, h4]
        exact (continuousAt_const.congr h1).continuousWithinAt
      coordChange_comp := fun i j k y _ a ↦ by abel }
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace A Z.Fiber → Y) :=
    FiberBundle.isCoveringMap (F := A) (E := Z.Fiber)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Y) y₀
    (⟨y₀, (0 : A)⟩ : Bundle.TotalSpace A Z.Fiber) rfl
  have hproj : ∀ y, (s y).1 = y := fun y ↦ congrFun hs y
  refine ⟨fun y ↦ (show A from (s y).2) + c.v (idx (s y).1) (g (s y).1), fun i y hi ↦ ?_⟩
  have hmem : s y ∈ (Z.localTriv i).source := by
    rw [Z.mem_localTriv_source, ← Z.baseSet_at]
    change g (s y).1 ∈ c.U i
    rwa [hproj]
  have hcont : ContinuousAt (fun y ↦ ((Z.localTriv i) (s y)).2) y :=
    continuousAt_snd.comp (((Z.localTriv i).continuousAt hmem).comp s.continuous.continuousAt)
  have hev : ∀ᶠ y' in 𝓝 y, ((Z.localTriv i) (s y')).2 = ((Z.localTriv i) (s y)).2 :=
    hcont.eventually (show ∀ᶠ b in 𝓝 ((Z.localTriv i) (s y)).2, b = ((Z.localTriv i) (s y)).2 by
      rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  have hval : ∀ y', ((Z.localTriv i) (s y')).2 = (show A from (s y').2) +
      (c.v (idx (s y').1) (g (s y').1) - c.v i (g (s y').1)) := fun _ ↦ rfl
  filter_upwards [hev] with y' hy'
  rw [hval, hval, hproj, hproj, ← add_sub_assoc, ← add_sub_assoc] at hy'
  simpa only [hproj] using hy'

private instance instLocallyPathConnectedSpaceUnitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

private instance instContractibleSpaceUnitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

variable (c) in
/-- The change of a branch along a path. -/
private noncomputable def variation {x y : X} (γ : Path x y) : A :=
  (c.exists_isBranch γ.continuous).choose 1 - (c.exists_isBranch γ.continuous).choose 0

private lemma variation_eq {x y : X} {γ : Path x y} {w : I → A} (h : c.IsBranch γ w) :
    c.variation γ = w 1 - w 0 :=
  (c.exists_isBranch γ.continuous).choose_spec.sub_eq_sub h 1 0

private lemma variation_eq_of_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    c.variation γ = c.variation γ' := by
  obtain ⟨H⟩ := h
  obtain ⟨W, hW⟩ := c.exists_isBranch (g := H) H.continuous
  -- the restriction of a branch along the homotopy to one side of the square
  have key : ∀ (f : I → I × I) (g : I → X), Continuous f → (∀ t, H (f t) = g t) →
      c.IsBranch g (W ∘ f) := fun f g hf hg ↦ funext hg ▸ hW.comp hf
  have h0 := key (fun t ↦ (0, t)) γ (by fun_prop) (by simp)
  have h1 := key (fun t ↦ (1, t)) γ' (by fun_prop) (by simp)
  have h2 := (key (fun s ↦ (s, 0)) (fun _ ↦ x) (by fun_prop) (by simp)).eq_of_const 0 1
  have h3 := (key (fun s ↦ (s, 1)) (fun _ ↦ y) (by fun_prop) (by simp)).eq_of_const 0 1
  simp only [Function.comp_apply] at h2 h3
  simp only [variation_eq h0, variation_eq h1, Function.comp_apply, h2, h3]

private lemma variation_trans {x y z : X} (γ : Path x y) (δ : Path y z) :
    c.variation (γ.trans δ) = c.variation γ + c.variation δ := by
  obtain ⟨w, hw⟩ := c.exists_isBranch (γ.trans δ).continuous
  have hm1 : ∀ t : I, (t : ℝ) / 2 ∈ I := fun t ↦
    ⟨by have := t.2.1; positivity, by have := t.2.2; linarith⟩
  have hm2 : ∀ t : I, ((t : ℝ) + 1) / 2 ∈ I := fun t ↦
    ⟨by have := t.2.1; positivity, by have := t.2.2; linarith⟩
  have h1 : c.IsBranch γ (fun t ↦ w ⟨(t : ℝ) / 2, hm1 t⟩) := by
    have h := hw.comp (f := fun t : I ↦ (⟨(t : ℝ) / 2, hm1 t⟩ : I)) (by fun_prop)
    have e : (γ.trans δ ∘ fun t : I ↦ (⟨(t : ℝ) / 2, hm1 t⟩ : I)) = γ := by
      ext t
      have : (t : ℝ) / 2 ≤ 1 / 2 := by have := t.2.2; linarith
      simp only [Function.comp_apply, Path.trans_apply, this, ↓reduceDIte]
      congr 1
      exact Subtype.ext (by simp; ring)
    rwa [e] at h
  have h2 : c.IsBranch δ (fun t ↦ w ⟨((t : ℝ) + 1) / 2, hm2 t⟩) := by
    have h := hw.comp (f := fun t : I ↦ (⟨((t : ℝ) + 1) / 2, hm2 t⟩ : I)) (by fun_prop)
    have e : (γ.trans δ ∘ fun t : I ↦ (⟨((t : ℝ) + 1) / 2, hm2 t⟩ : I)) = δ := by
      ext t
      simp only [Function.comp_apply, Path.trans_apply]
      by_cases ht : ((t : ℝ) + 1) / 2 ≤ 1 / 2
      · obtain rfl : t = 0 := Subtype.ext (le_antisymm (by simp; linarith) t.2.1)
        simp
      · simp only [ht, ↓reduceDIte]
        congr 1
        exact Subtype.ext (by simp; ring)
    rwa [e] at h
  have a1 : (⟨((0 : I) : ℝ) / 2, hm1 0⟩ : I) = 0 := Subtype.ext (by simp)
  have a2 : (⟨((1 : I) : ℝ) / 2, hm1 1⟩ : I) = ⟨(((0 : I) : ℝ) + 1) / 2, hm2 0⟩ :=
    Subtype.ext (by simp)
  have a3 : (⟨(((1 : I) : ℝ) + 1) / 2, hm2 1⟩ : I) = 1 := Subtype.ext (by simp)
  rw [variation_eq hw, variation_eq h1, variation_eq h2, a1, a2, a3]
  abel

private lemma variation_symm {x y : X} (γ : Path x y) : c.variation γ.symm = -c.variation γ := by
  obtain ⟨w, hw⟩ := c.exists_isBranch γ.continuous
  have h1 : c.IsBranch γ.symm (w ∘ σ) := hw.comp continuous_symm
  rw [variation_eq hw, variation_eq h1]
  simp

variable (c) in
/-- The periods of a cocycle, as a homomorphism on the fundamental group. -/
private noncomputable def periodHom (x₀ : X) : FundamentalGroup X x₀ →* Multiplicative A :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd
    (Quotient.lift (s := Path.Homotopic.setoid x₀ x₀) (fun γ : Path x₀ x₀ ↦ c.variation γ)
      (fun _ _ h ↦ variation_eq_of_homotopic h) (FundamentalGroup.toPath g))) (by
    rintro ⟨q⟩ ⟨q'⟩
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q' using Path.Homotopic.Quotient.ind with | mk γ' =>
    change Multiplicative.ofAdd (c.variation (γ'.trans γ)) =
      Multiplicative.ofAdd (c.variation γ) * Multiplicative.ofAdd (c.variation γ')
    rw [variation_trans, ← ofAdd_add, add_comm])

private lemma periodHom_mk {x₀ : X} (γ : Path x₀ x₀) :
    (c.periodHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd =
      c.variation γ := rfl

private lemma forall_periodHom_eq_zero_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {B : Type*} [AddCommGroup B] (x₀ : X) (l : A →+ B) :
    (∀ g, l (c.periodHom x₀ g).toAdd = 0) ↔ ∃ V : X → B, ∀ i, ∀ x ∈ c.U i, ∀ᶠ y in 𝓝 x,
      V y - l (c.v i y) = V x - l (c.v i x) := by
  constructor
  · -- integrate along any path from the base point
    intro hl
    let γ : ∀ y, Path x₀ y := fun y ↦ PathConnectedSpace.somePath x₀ y
    refine ⟨fun y ↦ l (c.variation (γ y)), fun i x hx ↦ ?_⟩
    obtain ⟨N, ⟨hN, hNp⟩, hNU⟩ :=
      (path_connected_basis x).mem_iff.mp ((c.isOpen_U i).mem_nhds hx)
    filter_upwards [hN] with y hy
    obtain ⟨δ, hδ⟩ := hNp.joinedIn x (mem_of_mem_nhds hN) y hy
    have hb : c.IsBranch δ (fun t ↦ c.v i (δ t)) := fun j t ht ↦
      δ.continuous.continuousAt.eventually (c.sub_eq i j (δ t) ⟨hNU (hδ t), ht⟩)
    have h1 : c.variation δ = c.v i y - c.v i x := by simpa using variation_eq hb
    have h2 := hl (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((γ x).trans δ).trans (γ y).symm)))
    rw [periodHom_mk, variation_trans, variation_trans, variation_symm, h1, map_add, map_add,
      map_neg, map_sub, ← sub_eq_add_neg, sub_eq_zero] at h2
    rw [← h2]
    abel
  · -- the global function is the image of a branch along each loop, up to a constant
    rintro ⟨V, hV⟩ ⟨q⟩
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    obtain ⟨w, hw⟩ := c.exists_isBranch γ.continuous
    have hlc : IsLocallyConstant (fun t ↦ l (w t) - V (γ t)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨i, hi⟩ := c.cover (γ t)
      filter_upwards [hw i t hi, γ.continuous.continuousAt.eventually (hV i _ hi)] with t' h1 h2
      have h1' := congrArg l h1
      rw [map_sub, map_sub] at h1'
      simpa using congrArg₂ (· - ·) h1' h2
    have h := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ 1) (mem_univ 0)
    rw [γ.source, γ.target, sub_left_inj] at h
    change l (c.variation γ) = 0
    rw [variation_eq hw, map_sub, h, sub_self]

end LocallyConstantCocycle

/-- **The period homomorphism.** Let `X` be a path-connected and locally path-connected space with a
cover by open sets `U i`, let `A` be an abelian group and let `v i : X → A` be functions such that,
for all `i` and `j`, the difference `v i - v j` is locally constant on `U i ∩ U j`. Then for every
base point `x₀` there is a homomorphism `P` from the fundamental group of `X` at `x₀` to `A` with
the following property: for every homomorphism `l` from `A` to an abelian group `B`, the composition
of `P` and `l` is trivial if and only if there is a function `V : X → B` such that, for every `i`,
the difference `V - l ∘ v i` is locally constant on `U i`. -/
public theorem FundamentalGroup.exists_periodHom {ι X A : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [AddCommGroup A] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {v : ι → X → A}
    (hv : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, v i y - v j y = v i x - v j x) (x₀ : X) :
    ∃ P : FundamentalGroup X x₀ →* Multiplicative A,
      ∀ {B : Type*} [AddCommGroup B] (l : A →+ B), (∀ g, l (P g).toAdd = 0) ↔
        ∃ V : X → B, ∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, V y - l (v i y) = V x - l (v i x) :=
  let c : LocallyConstantCocycle ι X A := ⟨U, hU, hcov, v, hv⟩
  ⟨c.periodHom x₀, fun l ↦ c.forall_periodHom_eq_zero_iff x₀ l⟩
