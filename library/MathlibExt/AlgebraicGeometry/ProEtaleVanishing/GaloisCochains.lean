/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.GaloisCech

/-!
# Classes on the Čech nerve of a separable closure as cochains

The classes on `A ⊗_K K^sep` form a smooth module over the Galois group, and the classes on the
Čech terms are the locally constant homogeneous cochains with values in it.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian Simplicial
open TopologicalSpace Topology
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra K A] {S : Scheme.{u}}
  {V : S.ProEt} {iso : (toScheme S).obj V ≅ Spec (.of A)} {n : ℕ}

section Action

variable (K iso) (F : Sheaf (ProEt.topology S) Ab.{u + 1}) (q : ℕ)

-- Classes on the object of `A ⊗_K K^sep`.
abbrev SepClass : Type (u + 1) :=
  Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (sepObj K iso)) F q

-- The operators of the Galois action.
noncomputable def sepOp (g : GalSep K) : SepClass K iso F q →+ SepClass K iso F q :=
  (pull ((freeSheaf.{u + 1} (ProEt.topology S)).map (sepAct K iso g)) :
    Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (sepObj K iso)) F q →+
      Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (sepObj K iso)) F q)

theorem sepOp_one (x : SepClass K iso F q) : sepOp K iso F q 1 x = x := by
  have h := res_id.{u + 1} (ProEt.topology S) F (U := sepObj K iso) (q := q) x
  rw [← sepAct_one] at h
  exact h

theorem sepOp_mul (g h : GalSep K) (x : SepClass K iso F q) :
    sepOp K iso F q (g * h) x = sepOp K iso F q g (sepOp K iso F q h x) := by
  have h1 := res_comp.{u + 1} (ProEt.topology S) F (sepAct K iso g) (sepAct K iso h) (q := q) x
  rw [sepAct_comp] at h1
  exact h1

noncomputable scoped instance instDistribMulActionSepClass :
    DistribMulAction (GalSep K) (SepClass K iso F q) where
  smul g x := sepOp K iso F q g x
  one_smul x := sepOp_one K iso F q x
  mul_smul g h x := sepOp_mul K iso F q g h x
  smul_zero g := (sepOp K iso F q g).map_zero
  smul_add g x y := (sepOp K iso F q g).map_add x y

variable {K iso F q}

theorem sepClass_smul (g : GalSep K) (x : SepClass K iso F q) :
    g • x = (res.{u + 1} _ F (sepAct K iso g) x : Ext.{u + 1} _ F q) := rfl

-- There are no classes when the ring is trivial.
theorem sepClass_eq_zero (h : (0 : TensorSep K A) = 1) (x : SepClass K iso F q) : x = 0 := by
  have h1 : IsEmpty ((toScheme S).obj (sepObj K iso)) := by
    have : Subsingleton (TensorSep K A) := subsingleton_of_zero_eq_one h
    exact inferInstanceAs (IsEmpty (PrimeSpectrum (TensorSep K A)))
  have h2 := res_eq_zero_of_isEmpty'.{u} (𝟙 (sepObj K iso)) h1 F (q := q) x
  rwa [res_id] at h2

variable (K iso n F q) in
-- Classes on a Čech term.
abbrev CechClass : Type (u + 1) :=
  Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (cech (sepι K iso) _⦋n⦌)) F q

-- Restriction to a graph.
noncomputable def graphHom (g : Fin (n + 1) → GalSep K) : CechClass K iso n F q →+ SepClass K iso
    F q :=
  (pull ((freeSheaf.{u + 1} (ProEt.topology S)).map (graph K iso n g)) : CechClass K iso n F q →+
    Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (sepObj K iso)) F q)

-- Pullback along a projection.
noncomputable def projHom (k : Fin (n + 1)) : SepClass K iso F q →+ CechClass K iso n F q :=
  (pull ((freeSheaf.{u + 1} (ProEt.topology S)).map (cechπ (sepι K iso) n k)) :
    Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj (sepObj K iso)) F q →+
      CechClass K iso n F q)

-- The cochain of a class on a Čech term.
noncomputable def cochain (y : CechClass K iso n F q) (g : Fin (n + 1) → GalSep K) :
    SepClass K iso F q := graphHom g y

theorem cochain_smul (y : CechClass K iso n F q) (h : GalSep K) (g : Fin (n + 1) → GalSep K) :
    cochain y (h • g) = h • cochain y g := by
  have h1 := res_comp.{u + 1} (ProEt.topology S) F (sepAct K iso h) (graph K iso n g) y
  rw [← graph_smul] at h1
  exact h1

theorem cochain_sub (y y' : CechClass K iso n F q) (g : Fin (n + 1) → GalSep K) :
    cochain (y - y') g = cochain y g - cochain y' g := (graphHom g).map_sub y y'

theorem cochain_zero (g : Fin (n + 1) → GalSep K) : cochain (0 : CechClass K iso n F q) g = 0 :=
  (graphHom g).map_zero

theorem cochain_π (x : SepClass K iso F q) (k : Fin (n + 1)) (g : Fin (n + 1) → GalSep K) :
    cochain (projHom k x) g = g k • x := by
  have h1 := res_comp.{u + 1} (ProEt.topology S) F (graph K iso n g) (cechπ (sepι K iso) n k)
    (q := q) x
  rw [graph_π] at h1
  exact h1.symm

theorem cochain_eq_of_locus {c : funs (cech (sepι K iso) _⦋n⦌)} {g : Fin (n + 1) → GalSep K}
    (hc : ev K iso n g c = 1)
    {y y' : CechClass K iso n F q}
    (h : res.{u + 1} _ F (restrictι _ (locus _ c)) y =
      res.{u + 1} _ F (restrictι _ (locus _ c)) y') : cochain y g = cochain y' g :=
  res_eq_of_locus _ ((ev_eq_one_iff K iso n g c).1 hc) h

-- If a cochain vanishes at `g`, it vanishes near `g`.
theorem eventually_cochain_eq_zero (hF : ∀ q, AffineInj F q)
    {y : CechClass K iso n F q}
    {g : Fin (n + 1) → GalSep K} (hy : cochain y g = 0) : ∀ᶠ g' in 𝓝 g, cochain y g' = 0 := by
  obtain ⟨c, -, hc1, hcy⟩ := exists_locus_of_graph hF g y hy
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_ev c) g] with g' hg'
  have h1 : cochain y g' = cochain (0 : CechClass K iso n F q) g' :=
    cochain_eq_of_locus (hg'.trans hc1) (hcy.trans (map_zero _).symm)
  exact h1.trans (cochain_zero g')

-- **The classes form a smooth module.**
theorem isSmooth_sepClass (hF : ∀ q, AffineInj F q) : IsSmooth (GalSep K) (SepClass K iso F q) := by
  intro x
  let y : CechClass K iso 1 F q := projHom 1 x - projHom 0 x
  have hy : ∀ g, cochain y g = g 1 • x - g 0 • x := fun g ↦ by
    rw [cochain_sub, cochain_π, cochain_π]
  have h1 := eventually_cochain_eq_zero hF (y := y) (g := 1) (by rw [hy]; exact sub_self _)
  have hc : Continuous fun g : GalSep K ↦ (![1, g] : Fin 2 → GalSep K) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have h2 : ∀ᶠ g in 𝓝 (1 : GalSep K), cochain y ![1, g] = 0 := by
    have h3 : Filter.Tendsto (fun g : GalSep K ↦ (![1, g] : Fin 2 → GalSep K)) (𝓝 1)
      (𝓝 ![1, 1]) := hc.tendsto 1
    have h4 : (![1, 1] : Fin 2 → GalSep K) = 1 := by
      ext i
      fin_cases i <;> rfl
    rw [h4] at h3
    exact h3.eventually h1
  refine ⟨MulAction.stabilizer _ x, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_,
    fun u hu ↦ MulAction.mem_stabilizer_iff.1 hu⟩
  filter_upwards [h2] with g hg
  rw [hy] at hg
  have h3 : g • x - (1 : GalSep K) • x = 0 := hg
  rw [one_smul, sub_eq_zero] at h3
  exact MulAction.mem_stabilizer_iff.2 h3

theorem eventually_cochain_eq (hF : ∀ q, AffineInj F q)
    (y : CechClass K iso n F q)
    (g : Fin (n + 1) → GalSep K) : ∀ᶠ g' in 𝓝 g, cochain y g' = cochain y g := by
  let m := cochain y g
  let y₁ := y - projHom 0 ((g 0)⁻¹ • m)
  have h0 : ∀ g', cochain y₁ g' = cochain y g' - g' 0 • (g 0)⁻¹ • m := fun g' ↦ by
    rw [cochain_sub, cochain_π]
  have h1 := eventually_cochain_eq_zero hF (y := y₁) (g := g) (by
    rw [h0, smul_inv_smul]
    exact sub_self _)
  have h2 : IsLocallyConstant fun g' : Fin (n + 1) → GalSep K ↦ g' 0 • (g 0)⁻¹ • m :=
    isLocallyConstant_smul (Γ := GalSep K) (M := SepClass K iso F q)
      (X := Fin (n + 1) → GalSep K) (ρ := fun g' ↦ g' 0) (m := fun _ ↦ (g 0)⁻¹ • m)
      (isSmooth_sepClass hF) (continuous_apply (0 : Fin (n + 1))) (IsLocallyConstant.const _)
  filter_upwards [h1, (IsLocallyConstant.iff_eventually_eq _).1 h2 g] with g' hg hg'
  rw [h0, sub_eq_zero] at hg
  rw [hg, hg', smul_inv_smul]

-- **Classes give locally constant equivariant cochains.**
theorem isCochain_cochain (hF : ∀ q, AffineInj F q)
    (y : CechClass K iso n F q) :
    IsCochain (⊤ : Subgroup (GalSep K)) (cochain y) := by
  have hsm : ∀ (h : GalSep K) (g : Fin (n + 1) → GalSep K), cochain y (h • g) = h • cochain y g :=
    fun h g ↦ cochain_smul y h g
  have hlc : IsLocallyConstant (cochain y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun g ↦ eventually_cochain_eq hF y g
  exact ⟨hlc, fun h _ g ↦ hsm h g⟩

-- The normalized tuple.
noncomputable def normalize (g : Fin (n + 1) → GalSep K) : Fin (n + 1) → GalSep K :=
  fun k ↦ (g 0)⁻¹ * g k

theorem smul_normalize (g : Fin (n + 1) → GalSep K) : g 0 • normalize g = g :=
  funext fun k ↦ mul_inv_cancel_left (g 0) (g k)

variable (K iso) in
-- **Idempotents cutting out small neighbourhoods of a graph.**
theorem exists_idempotent_normalize (g : Fin (n + 1) → GalSep K)
    (O : Set (Fin (n + 1) → GalSep K)) (hO : IsOpen O) (hgO : normalize g ∈ O) :
    ∃ e : funs (cech (sepι K iso) _⦋n⦌), IsIdempotentElem e ∧ ev K iso n g e = 1 ∧
      ∀ g', ev K iso n g' e = 0 ∨ (ev K iso n g' e = 1 ∧ normalize g' ∈ O) := by
  classical
  obtain ⟨U, hU, hUO⟩ := isOpen_pi_iff'.1 hO _ hgO
  -- finitely many elements control each component
  have h1 : ∀ k, ∃ s : Finset (SeparableClosure K), ∀ h : GalSep K,
      (∀ c ∈ s, h c = normalize g k c) → h ∈ U k := fun k ↦ by
    have hc : Continuous fun h : GalSep K ↦ normalize g k * h := continuous_const.mul continuous_id
    have h2 : {h : GalSep K | normalize g k * h ∈ U k} ∈ 𝓝 (1 : GalSep K) :=
      ((hU k).1.preimage hc).mem_nhds (by
        change normalize g k * 1 ∈ U k
        rw [mul_one]
        exact (hU k).2)
    obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K (SeparableClosure K) _).1 h2
    have h0 : E.FG := IntermediateField.fg_of_fg_toSubalgebra E
      (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_top _).1 (Module.finite_def.1 hE)))
    obtain ⟨s, hs⟩ := h0
    refine ⟨s, fun h hh ↦ ?_⟩
    have h3 : (normalize g k)⁻¹ * h ∈ E.fixingSubgroup := by
      have h4 : E ≤ IntermediateField.fixedField
          (Subgroup.zpowers ((normalize g k)⁻¹ * h)) := by
        rw [← hs]
        refine IntermediateField.adjoin_le_iff.2 fun c hc ↦ ?_
        rintro ⟨_, m, rfl⟩
        have h5 : (normalize g k)⁻¹ * h ∈ MulAction.stabilizer (GalSep K) c := by
          rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
          exact hh c hc
        exact Subgroup.zpow_mem _ h5 m
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun c hc ↦ ?_
      exact h4 hc ⟨_, Subgroup.mem_zpowers _⟩
    have h4 := hEU h3
    change normalize g k * ((normalize g k)⁻¹ * h) ∈ U k at h4
    rwa [mul_inv_cancel_left] at h4
  choose s hs using h1
  choose e r he he0 her using exists_idempotent_rel K iso n g
  have hval : ∀ k c g', (g' k c = g' 0 (normalize g k c) ∧ ev K iso n g' (e k c) = 1) ∨
      ev K iso n g' (e k c) = 0 := fun k c g' ↦ by
    by_cases h : g' k c = g' 0 (normalize g k c)
    · refine Or.inl ⟨h, ?_⟩
      have h2 := congrArg (ev K iso n g') (her k c)
      have h3 : g' k c - g' 0 (((g 0)⁻¹ * g k) c) = 0 := sub_eq_zero.2 h
      rw [map_mul, ev_rel, h3, map_zero, zero_mul, map_sub, map_one, sub_eq_zero] at h2
      exact h2.symm
    · right
      have h2 := congrArg (ev K iso n g') (he0 k c)
      rw [map_mul, ev_rel, map_zero] at h2
      have h3 : g' k c - g' 0 (((g 0)⁻¹ * g k) c) ≠ 0 := sub_ne_zero.2 h
      exact ((h3.isUnit.map (inclSep A K)).mul_left_eq_zero).1 h2
  let T : Finset (Σ _ : Fin (n + 1), SeparableClosure K) := Finset.univ.sigma s
  let ee := ∏ x ∈ T, e x.1 x.2
  have hidem : ∀ T' : Finset (Σ _ : Fin (n + 1), SeparableClosure K),
      IsIdempotentElem (∏ x ∈ T', e x.1 x.2) := fun T' ↦ by
    induction T' using Finset.induction_on with
    | empty => simp [IsIdempotentElem]
    | insert a T' ha ih => rw [Finset.prod_insert ha]; exact (he _ _).mul ih
  have key : ∀ g', ev K iso n g' ee = 0 ∨ (ev K iso n g' ee = 1 ∧
      ∀ x ∈ T, g' x.1 x.2 = g' 0 (normalize g x.1 x.2)) := fun g' ↦ by
    by_cases h : ∀ x ∈ T, g' x.1 x.2 = g' 0 (normalize g x.1 x.2) ∧ ev K iso n g' (e x.1 x.2) = 1
    · refine Or.inr ⟨?_, fun x hx ↦ (h x hx).1⟩
      rw [map_prod]
      exact Finset.prod_eq_one fun x hx ↦ (h x hx).2
    · push Not at h
      obtain ⟨x, hx, hx'⟩ := h
      left
      rw [map_prod]
      refine Finset.prod_eq_zero hx ((hval x.1 x.2 g').resolve_left fun h2 ↦ hx' h2.1 h2.2)
  refine ⟨ee, hidem T, ?_, fun g' ↦ (key g').imp id fun h ↦
    ⟨h.1, hUO fun k _ ↦ hs k _ fun c hc ↦ ?_⟩⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    have h2 := congrArg (ev K iso n g) (her x.1 x.2)
    have h3 : g x.1 x.2 - g 0 (((g 0)⁻¹ * g x.1) x.2) = 0 := by
      have h4 : g 0 (((g 0)⁻¹ * g x.1) x.2) = (g 0 * ((g 0)⁻¹ * g x.1)) x.2 := rfl
      rw [h4, mul_inv_cancel_left, sub_self]
    rw [map_mul, ev_rel, h3, map_zero, zero_mul, map_sub, map_one, sub_eq_zero] at h2
    exact h2.symm
  · have h2 := h.2 ⟨k, c⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hc⟩)
    change (g' 0)⁻¹ (g' k c) = _
    rw [h2]
    exact (g' 0).symm_apply_apply _

-- **Every cochain comes from a class.**
theorem exists_class_of_cochain (φ : (Fin (n + 1) → GalSep K) → SepClass K iso F q)
    (hφ : IsCochain (⊤ : Subgroup (GalSep K)) φ) :
    ∃ y : CechClass K iso n F q,
      ∀ g, cochain y g = φ g := by
  classical
  by_cases htriv : (0 : TensorSep K A) = 1
  · exact ⟨0, fun g ↦ (sepClass_eq_zero htriv _).trans (sepClass_eq_zero htriv _).symm⟩
  have hφ0 : ∀ g, φ g = g 0 • φ (normalize g) := fun g ↦ by
    rw [← hφ.equiv (g 0) trivial, smul_normalize]
  choose e he he1 he' using fun g ↦ exists_idempotent_normalize K iso g
    {γ | φ γ = φ (normalize g)} (hφ.lc.isOpen_fiber _) rfl
  let y₀ : ∀ g : Fin (n + 1) → GalSep K,
      CechClass K iso n F q :=
    fun g ↦ projHom 0 (φ (normalize g))
  have hy₀ : ∀ g g', normalize g' ∈ {γ | φ γ = φ (normalize g)} → cochain (y₀ g) g' = φ g' :=
    fun g g' h ↦ by
      have h1 : φ (normalize g') = φ (normalize g) := h
      rw [cochain_π, hφ0 g', h1]
  have key : ∀ t : Finset (Fin (n + 1) → GalSep K),
      ∃ y : CechClass K iso n F q,
        ∀ g', (∃ g ∈ t, ev K iso n g' (e g) = 1) → cochain y g' = φ g' := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun g' ⟨g, hg, _⟩ ↦ absurd hg (Finset.notMem_empty g)⟩
    | insert a t ha ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨y', hy₁, hy₂⟩ := exists_glue (he a) (y₀ a) y
      refine ⟨y', fun g' ⟨g, hg, hg1⟩ ↦ ?_⟩
      rcases he' a g' with h | ⟨h, h'⟩
      · have h1 : ev K iso n g' (1 - e a) = 1 := by rw [map_sub, map_one, h, sub_zero]
        have h2 : cochain y' g' = cochain y g' := cochain_eq_of_locus h1 hy₂
        rw [h2]
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact absurd (h.symm.trans hg1) htriv
        · exact hy g' ⟨g, hg, hg1⟩
      · have h2 : cochain y' g' = cochain (y₀ a) g' := cochain_eq_of_locus h hy₁
        rw [h2]
        exact hy₀ a g' h'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g ↦ {g' : Fin (n + 1) → GalSep K | ev K iso n g' (e g) = 1})
    (fun g ↦ (isLocallyConstant_ev (e g)).isOpen_fiber 1)
    (fun g _ ↦ Set.mem_iUnion.2 ⟨g, he1 g⟩)
  obtain ⟨y, hy⟩ := key t
  refine ⟨y, fun g' ↦ hy g' ?_⟩
  obtain ⟨g, hg, hg'⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g'))
  exact ⟨g, hg, hg'⟩

-- The cochain of the pullback along the Čech differential.
theorem cochain_d
    (y : CechClass K iso n F q)
    (g : Fin (n + 2) → GalSep K) :
    cochain (n := n + 1) (pull (((cechAug.{u + 1} (ProEt.topology S)).obj
      (Arrow.mk (sepι K iso))).d (n + 2) (n + 1)) y) g = dFin (cochain y) g := by
  let J := ProEt.topology S
  let P : (((freeSheaf.{u + 1} J).obj (sepObj K iso)) ⟶
      ((freeSheaf.{u + 1} J).obj (cech (sepι K iso) _⦋n⦌))) →+ SepClass K iso F q :=
    { toFun := fun f ↦ pull f y
      map_zero' := pull_zero_map y
      map_add' := fun f f' ↦ MVSquare.pull_add' F f f' y }
  have hd : ((cechAug.{u + 1} J).obj (Arrow.mk (sepι K iso))).d (n + 2) (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (freeSheaf.{u + 1} J).map ((cech (sepι K iso)).δ i) := by
    change ((AlgebraicTopology.alternatingFaceMapComplex _).obj _).d (n + 1) n = _
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    rfl
  change pull ((freeSheaf.{u + 1} J).map (graph K iso (n + 1) g)) (pull _ y) = _
  rw [← pull_comp, hd, Preadditive.comp_sum]
  change P _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.comp_zsmul, map_zsmul, ← Functor.map_comp, graph_δ]
  rfl

end Action

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
