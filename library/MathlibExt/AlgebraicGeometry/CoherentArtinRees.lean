/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TildeVanishing

/-!
# Artin–Rees for coherent sheaves on a Noetherian scheme

A coherent subsheaf vanishing on an open subset `U` of a coherent sheaf on a Noetherian scheme meets
trivially some coherent subsheaf with the same restriction to `U`.

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for the classical Artin–Rees lemma; this
form for coherent sheaves is formalized here.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

private lemma isQuasicoherent_of_isFGTilde {R : CommRingCat.{u}} {F : (Spec R).Modules}
    (h : IsFGTilde F) : SheafOfModules.IsQuasicoherent.{u} F := by
  obtain ⟨M, -, ⟨e⟩⟩ := h
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

/-- A sheaf of modules which is zero or finitely presented is quasi-coherent. -/
lemma ZeroOrFP.isQuasicoherent {F : X.Modules} (h : ZeroOrFP F) :
    SheafOfModules.IsQuasicoherent.{u} F := by
  refine isQuasicoherent_of_charts _ fun x => ?_
  obtain ⟨W, hW, hF⟩ := h.exists_nhd x
  obtain ⟨R, f, hf, hx, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset hW
  exact ⟨R, f, hf, hx, isQuasicoherent_of_isFGTilde (hF f hle)⟩

/-- Let `f : Spec R ⟶ X` be an open immersion to a locally Noetherian scheme. Then the ring `R` is
Noetherian. This is a corollary of `AlgebraicGeometry.isLocallyNoetherian_of_isOpenImmersion` and
`AlgebraicGeometry.isLocallyNoetherian_Spec`. -/
lemma isNoetherianRing_of_chart [IsLocallyNoetherian X] {R : CommRingCat.{u}} (f : Spec R ⟶ X)
    [IsOpenImmersion f] : IsNoetherianRing R := by
  have : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion f
  exact isLocallyNoetherian_Spec.mp this

/-- **Artin–Rees for coherent sheaves.** Let `U` be an open subset of a Noetherian scheme and
`k : K ⟶ N` a monomorphism between sheaves of modules which are zero or finitely presented, and
suppose that `K` restricts to zero on `U`. There is a monomorphism `j : N' ⟶ N`, with `N'` zero or
finitely presented, whose restriction to `U` is an isomorphism and such that the pullback of `j` and
`k` is zero.

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for the classical Artin–Rees lemma; this
form for coherent sheaves is formalized here. -/
theorem exists_avoiding_subsheaf [IsNoetherian X] (U : X.Opens) {K N : X.Modules} (k : K ⟶ N)
    [Mono k] (hK : ZeroOrFP K) (hN : ZeroOrFP N) (hz : IsZero ((restrictFunctor U.ι).obj K)) :
    ∃ (N' : X.Modules) (j : N' ⟶ N), ZeroOrFP N' ∧ Mono j ∧
      IsIso ((restrictFunctor U.ι).map j) ∧ IsZero (Limits.pullback j k) := by
  have hNq := hN.isQuasicoherent
  choose R f hf hx hKf hNf using fun x : X => hK.exists_chart₂ hN x
  have hcond (x : X) : ∃ (T : (Spec (R x)).Modules) (q : N.restrict (f x) ⟶ T),
      SheafOfModules.IsQuasicoherent.{u} T ∧ IsZero (T.restrict (f x ⁻¹ᵁ U).ι) ∧
        Mono ((restrictFunctor (f x)).map k ≫ q) := by
    have := isNoetherianRing_of_chart (f x)
    refine exists_chart_condition ((restrictFunctor (f x)).map k) (hKf x) (hNf x) (f x ⁻¹ᵁ U) ?_
    refine isZero_of_sections _ fun O => ?_
    refine subsingleton_sections_of_le hz (f x ''ᵁ ((f x ⁻¹ᵁ U).ι ''ᵁ O)) ?_
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact z.2
  choose T q hT hTz hq using hcond
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => ((f x).opensRange : Set X))
    fun x => (f x).opensRange.2.mem_nhds (hx x)
  let c (x : X) : ChartCondition N U := ⟨R x, f x, hf x, T x, hT x, q x, hTz x⟩
  obtain ⟨A, j, hA, hj, hjU, h⟩ := exists_cutOut N U (t.toList.map c)
  refine ⟨A, j, zeroOrFP_of_mono j hN, hj, hjU, ?_⟩
  have hsnd : Limits.pullback.snd j k = 0 := by
    refine eq_zero_of_charts _ fun x => ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (Set.mem_univ x))
    refine ⟨R y, f y, hf y, hxy, ?_⟩
    have := hq y
    rw [← cancel_mono ((restrictFunctor (f y)).map k ≫ q y), zero_comp, ← Category.assoc,
      ← Functor.map_comp, ← Limits.pullback.condition, Functor.map_comp, Category.assoc]
    have hc := h (c y) (List.mem_map.mpr ⟨y, by simpa using hy, rfl⟩)
    change (restrictFunctor (f y)).map j ≫ q y = 0 at hc
    rw [hc, comp_zero]
  have hfst : Limits.pullback.fst j k = 0 := by
    rw [← cancel_mono j, Limits.pullback.condition, hsnd, zero_comp, zero_comp]
  rw [IsZero.iff_id_eq_zero]
  apply Limits.pullback.hom_ext
  · rw [hfst, comp_zero, comp_zero]
  · rw [hsnd, comp_zero, comp_zero]

end AlgebraicGeometry.Scheme.Modules
