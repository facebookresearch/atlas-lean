/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.KanHomotopyFiber
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FiberwiseEquiv

/-!
# Finite sets of simplices and contractibility of the realization

A simplicial set in which every finite set of simplices lies in a subcomplex with null-homotopic
realized inclusion has contractible realization.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity

namespace SSet

open BasePullback Realization

private lemma isClosed_of_point {K : SSet.{u}} {S : Set (toTop.obj K)}
    (h : ∀ (n : ℕ) (σ : K _⦋n⦌), IsClosed (point σ ⁻¹' S)) : IsClosed S := by
  rw [← isOpen_compl_iff]
  exact isOpen_of_point fun n σ => (h n σ).isOpen_compl

namespace Levelling

variable {B : SSet.{u}} (L : Levelling B)

include L in
private lemma t2Space : T2Space (toTop.obj B) := by
  refine ⟨fun z z' hne => ?_⟩
  by_cases hc : L.coord z = L.coord z'
  swap
  · exact separated_by_continuous L.coord.continuous hc
  obtain ⟨n, σ, a, hσ, ha, rfl⟩ := L.exists_strict_point z
  obtain ⟨n', σ', a', hσ', ha', rfl⟩ := L.exists_strict_point z'
  obtain ⟨ρ, hρ, hl, hz⟩ := L.exists_mem_star hσ (z := point σ' a') fun j => by
    rw [← hc, L.coord_point_lv hσ]; exact ha j
  by_cases e : σ = ρ
  · subst e
    obtain ⟨⟨θ, rfl⟩, -⟩ := (L.point_mem_star hρ).mp hz
    refine absurd ?_ hne
    rw [point_map] at hc ⊢
    congr 1
    refine StdSimplex.ext (Finsupp.ext fun j => ?_)
    rw [← L.coord_point_lv hσ', ← L.coord_point_lv hσ', hc]
  · refine ⟨_, _, L.isOpen_star σ hσ, L.isOpen_star ρ hρ, L.mem_star_self hσ ha, hz, ?_⟩
    rw [Set.disjoint_left]
    exact fun w hw hw' => e (L.eq_of_mem_star hσ hρ hl hw hw')

include L in
/-- **Compact subsets meet finitely many simplices.** -/
private theorem exists_finset_of_isCompact {S : Set (toTop.obj B)} (hS : IsCompact S) :
    ∃ t : Finset (Σ n, B _⦋n⦌), ∀ z ∈ S, ∃ s ∈ t, z ∈ Set.range (point s.2) := by
  classical
  have := L.t2Space
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, -⟩
  · exact ⟨∅, fun z hz => hz.elim⟩
  have : Nonempty (toTop.obj B) := ⟨z₀⟩
  choose n σ a hσ ha hz using L.exists_strict_point
  let c : toTop.obj B → Σ n, B _⦋n⦌ := fun z => ⟨n z, σ z⟩
  choose! p hpS hpc using fun (s : Σ n, B _⦋n⦌) (hs : s ∈ c '' S) => hs
  let T := p '' (c '' S)
  have hcl (T' : Set (toTop.obj B)) (hT' : T' ⊆ T) : IsClosed T' := by
    refine isClosed_of_point fun k τ => ?_
    let faces : Set (Σ n, B _⦋n⦌) :=
      ⋃ (m : Fin (k + 1)), Set.range fun θ : ⦋(m : ℕ)⦌ ⟶ ⦋k⦌ => ⟨m, B.map θ.op τ⟩
    have hfin : faces.Finite := Set.finite_iUnion fun m => Set.finite_range _
    have e : point τ ⁻¹' T' = ⋃ s ∈ faces ∩ {s | p s ∈ T'}, point τ ⁻¹' {p s} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro hb
        obtain ⟨s, hs, hsb⟩ := hT' hb
        refine ⟨s, ⟨?_, ?_⟩, hsb.symm⟩
        · have h1 : c (p s) = s := hpc s hs
          have h2 := hz (p s)
          rw [hsb] at h1 h2
          obtain ⟨θ, hθ⟩ := L.exists_face (hσ _) (ha _) h2
          have hinj : Function.Injective θ := by
            have := hσ (point τ b)
            rw [← hθ] at this
            intro i j hij
            refine this.injective ?_
            rw [L.lv_map, L.lv_map, hij]
          have hle : n (point τ b) ≤ k := by simpa using Fintype.card_le_of_injective _ hinj
          refine Set.mem_iUnion.mpr ⟨⟨n (point τ b), Nat.lt_succ_of_le hle⟩, θ, ?_⟩
          rw [← h1]
          exact congrArg (Sigma.mk (n (point τ b))) hθ
        · change p s ∈ T'
          rw [hsb]; exact hb
      · rintro ⟨s, ⟨-, hs⟩, h⟩
        rw [h]; exact hs
    rw [e]
    exact (hfin.inter_of_left _).isClosed_biUnion fun s _ =>
      isClosed_singleton.preimage (point τ).continuous
  have hTS : T ⊆ S := by rintro _ ⟨s, hs, rfl⟩; exact hpS s hs
  have hTc : IsCompact T := hS.of_isClosed_subset (hcl T subset_rfl) hTS
  have hd : DiscreteTopology T := by
    rw [discreteTopology_iff_forall_isClosed]
    intro U
    have := (hcl (Subtype.val '' U) (by rintro _ ⟨x, -, rfl⟩; exact x.2)).preimage
      (continuous_subtype_val (p := (· ∈ T)))
    rwa [Set.preimage_image_eq _ Subtype.val_injective] at this
  have hTf : T.Finite := hTc.finite ⟨hd⟩
  have hinj : Set.InjOn p (c '' S) := fun s hs s' hs' h => by
    rw [← hpc s hs, ← hpc s' hs', h]
  have hcf : (c '' S).Finite := (Set.finite_image_iff hinj).mp hTf
  exact ⟨hcf.toFinset, fun z hzS => ⟨c z, hcf.mem_toFinset.mpr ⟨z, hzS, rfl⟩, a z, hz z⟩⟩

end Levelling

/-- A null-homotopic map extends along a mono. -/
private lemma exists_extension_of_nullhomotopic {A X : SSet.{u}} (j : A ⟶ X) [Mono j]
    {T : TopCat.{u}}
    (f : toTop.obj A ⟶ T) (hf : f.hom.Nullhomotopic) :
    ∃ g : toTop.obj X ⟶ T, toTop.map j ≫ g = f := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  obtain ⟨G, -, hG⟩ := isHurewiczCofibration_of_mono j T (.const _ y) H.symm.toContinuousMap
    fun a => H.symm.map_zero_left a
  refine ⟨TopCat.ofHom ⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk
    continuous_id)⟩, ?_⟩
  ext a
  exact (hG 1 a).trans (H.symm.map_one_left a)

/-- A space with the extension property for boundaries of simplices has it for all simplicial
subsets. -/
private lemma exists_extension_of_boundary {T : TopCat.{u}}
    (h : ∀ (n : ℕ) (f : toTop.obj (∂Δ[n] : SSet.{u}) ⟶ T),
      ∃ g : toTop.obj Δ[n] ⟶ T, toTop.map ∂Δ[n].ι ≫ g = f)
    {A X : SSet.{u}} (j : A ⟶ X) [Mono j] (f : toTop.obj A ⟶ T) :
    ∃ g : toTop.obj X ⟶ T, toTop.map j ≫ g = f := by
  let t : TopCat.toSSet.obj T ⟶ ⊤_ SSet.{u} := terminal.from _
  have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {f b} _ => ?_⟩
    obtain ⟨g, hg⟩ := h n ((sSetTopAdj.homEquiv _ _).symm f)
    refine ⟨⟨⟨sSetTopAdj.homEquiv _ _ g, ?_, Subsingleton.elim _ _⟩⟩⟩
    rw [← sSetTopAdj.homEquiv_naturality_left, hg, Equiv.apply_symm_apply]
  have := ht j (MorphismProperty.monomorphisms.infer_property j)
  have sq : CommSq (sSetTopAdj.homEquiv _ _ f) j t (terminal.from X) :=
    ⟨Subsingleton.elim _ _⟩
  refine ⟨(sSetTopAdj.homEquiv _ _).symm sq.lift, ?_⟩
  rw [← sSetTopAdj.homEquiv_naturality_left_symm, sq.fac_left, Equiv.symm_apply_apply]

private lemma contractibleSpace_cofree (M : SSet.{u}) : ContractibleSpace
    (toTop.obj (cofree M)) := by
  have h := (realizationEquiv_fst_cofree Δ[0] M).contractibleSpace
  have : IsIso (CartesianMonoidalCategory.snd Δ[0] (cofree M)) :=
    ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      CartesianMonoidalCategory.lift_snd _ _⟩
  exact (RealizationEquiv.of_isIso
    (CartesianMonoidalCategory.snd Δ[0] (cofree M))).contractibleSpace'

/-- **Contractibility from finite pieces.** Let `K` be a simplicial set in which every finite set of
simplices lies in a subcomplex whose inclusion in `K` realizes to a null-homotopic map. Then the
realization of `K` is contractible. -/
theorem contractibleSpace_of_finite (K : SSet.{u})
    (h : ∀ t : Finset (Σ n, K _⦋n⦌), ∃ A : K.Subcomplex, (∀ s ∈ t, s.2 ∈ A.obj _) ∧
      (toTop.map A.ι).hom.Nullhomotopic) : ContractibleSpace (toTop.obj K) := by
  -- Maps from boundaries are null-homotopic.
  have hb (n : ℕ) (f : toTop.obj (∂Δ[n] : SSet.{u}) ⟶ toTop.obj K) :
      ∃ g : toTop.obj Δ[n] ⟶ toTop.obj K, toTop.map ∂Δ[n].ι ≫ g = f := by
    refine exists_extension_of_nullhomotopic _ f ?_
    have hc : CompactSpace (toTop.obj (∂Δ[n] : SSet.{u})) :=
      (isClosedEmbedding_toTop_map_boundary n).compactSpace
    obtain ⟨e, he⟩ : RealizationEquiv (levelledProj K) := by
      have h1 := realizationEquiv_levelledProj (𝟙 K)
      have h2 : pullback.fst (𝟙 K) (levelledProj K) =
          pullback.snd (𝟙 K) (levelledProj K) ≫ levelledProj K := by
        rw [← pullback.condition, Category.comp_id]
      rw [h2] at h1
      exact (RealizationEquiv.of_isIso _).of_comp_left h1
    let f' : C(toTop.obj (∂Δ[n] : SSet.{u}), toTop.obj (levelled K : SSet.{u})) :=
      e.invFun.comp f.hom
    obtain ⟨t, ht⟩ := (levelledLevelling K).exists_finset_of_isCompact
      (isCompact_range f'.continuous)
    classical
    obtain ⟨A, hA, hnull⟩ := h (t.image fun s : Σ n, (levelled K : SSet.{u}) _⦋n⦌ =>
      (⟨s.1, (levelledProj K).app _ s.2⟩ : Σ n, K _⦋n⦌))
    have hemb := (ContinuousMap.IsHurewiczCofibration.iff_range.mp
      (isHurewiczCofibration_of_mono A.ι)).1
    have hmem (x) : ∃ y, toTop.map A.ι y = toTop.map (levelledProj K) (f' x) := by
      obtain ⟨s, hs, b, hb⟩ := ht (f' x) ⟨x, rfl⟩
      refine ⟨point (X := A) (d := ⦋s.1⦌) ⟨_, hA _ (Finset.mem_image_of_mem _ hs)⟩ b, ?_⟩
      rw [map_point, ← hb, map_point]
      rfl
    choose k hk using hmem
    have hkc : Continuous k := by
      rw [hemb.continuous_iff]
      have : (toTop.map A.ι).hom ∘ k = fun x => toTop.map (levelledProj K) (f' x) := funext hk
      rw [this]
      exact (toTop.map (levelledProj K)).hom.continuous.comp f'.continuous
    have h1 : ((toTop.map A.ι).hom.comp ⟨k, hkc⟩).Nullhomotopic := hnull.comp_left _
    have h2 : (toTop.map A.ι).hom.comp ⟨k, hkc⟩ = (e.toFun.comp e.invFun).comp f.hom := by
      ext x
      rw [he]
      exact hk x
    rw [h2] at h1
    obtain ⟨y, hy⟩ := h1
    have h3 : f.hom.Homotopic ((e.toFun.comp e.invFun).comp f.hom) :=
      e.right_inv.symm.comp (.refl f.hom)
    exact ⟨y, h3.trans hy⟩
  -- The identity extends over a contractible simplicial set.
  obtain ⟨g, hg⟩ := exists_extension_of_boundary hb (toCofree K) (𝟙 _)
  have := contractibleSpace_cofree K
  rw [contractible_iff_id_nullhomotopic]
  have h1 : (ContinuousMap.id (toTop.obj (cofree K))).Nullhomotopic :=
    id_nullhomotopic _
  have h2 := (h1.comp_right g.hom).comp_left (toTop.map (toCofree K)).hom
  have h3 : (g.hom.comp (ContinuousMap.id _)).comp (toTop.map (toCofree K)).hom =
      ContinuousMap.id (toTop.obj K) := congrArg TopCat.Hom.hom hg
  rwa [h3] at h2

end SSet
