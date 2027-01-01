/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentArtinRees

/-!
# Extending coherent sheaves from an open subscheme

Every coherent sheaf on an open subscheme of a Noetherian scheme is isomorphic to the restriction of
a coherent sheaf.

Source: [A. Grothendieck, *Éléments de géométrie algébrique I. Le langage des schémas*, Publications
Mathématiques de l’IHÉS 4 (1960)][grothendieck1960egai], for the classical extension of coherent
sheaves from an open subscheme, formalized here.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

open PushforwardLocalizing

/-- The global sections of the sheaf associated to a finitely generated module are finitely
generated. -/
private lemma IsFGTilde.finite_sections {S : CommRingCat.{u}} {G : (Spec S).Modules}
    (h : IsFGTilde G) : Module.Finite S Γ(G, ⊤) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := h
  let i : N ≅ (modulesSpecToSheaf.obj G).presheaf.obj (op ⊤) :=
    tilde.isoTop N ≪≫ ((TopCat.Sheaf.forget _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op ⊤)).mapIso
      (modulesSpecToSheaf.mapIso e.symm))
  exact Module.Finite.equiv i.toLinearEquiv

/-- **Generators up to powers.** Let `H` be a quasi-coherent sheaf on `Spec R` whose restriction to
a chart with image `D(g)` comes from a finite module, and suppose that finitely many elements of the
ring of the chart have a common denominator `g ^ e`. Then finitely many global sections of `H`
generate every global section up to a power of `g`. -/
private theorem exists_generators_of_chart {R S : CommRingCat.{u}} (H : (Spec R).Modules)
    (hH : IsLocalizing (modulesSpecToSheaf.obj H)) (g : R) (a : R ⟶ S)
    [IsOpenImmersion (Spec.map a)] (hg : (Spec.map a).opensRange = D g)
    (hden : ∀ (m : ℕ) (c : Fin m → S), ∃ (e : ℕ) (r : Fin m → R), ∀ i, a (g ^ e) * c i = a (r i))
    (hG : IsFGTilde (H.restrict (Spec.map a))) :
    ∃ s : Finset Γ(H, ⊤), ∀ x : Γ(H, ⊤), ∃ n : ℕ,
      g ^ n • x ∈ Submodule.span R (s : Set Γ(H, ⊤)) := by
  classical
  have htop : Spec.map a ''ᵁ ⊤ = D g := by rw [Scheme.Hom.image_top_eq_opensRange, hg]
  have hfin : Module.Finite S Γ(H.restrict (Spec.map a), ⊤) := hG.finite_sections
  obtain ⟨m, σ, hσ⟩ := Module.Finite.exists_fin (R := S) (M := Γ(H.restrict (Spec.map a), ⊤))
  obtain ⟨hkill, hext⟩ := res_of_isLocalizing H hH g
  choose k t ht using fun i => hext (res H htop.ge (up a H ⊤ (σ i)))
  refine ⟨Finset.univ.image t, fun x => ?_⟩
  -- Write the restriction of `x` in terms of the generators, and clear denominators.
  let y : Γ(H.restrict (Spec.map a), ⊤) := down a H ⊤ (res H le_top x)
  have hy : y ∈ Submodule.span S (Set.range σ) := hσ ▸ trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hy
  obtain ⟨e, r, hr⟩ := hden m c
  have h1 : a (g ^ e) • y = ∑ i, a (r i) • σ i := by
    rw [← hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, hr]
  have h2 := congrArg (up a H ⊤) h1
  rw [up_smul, up_down, map_sum] at h2
  have h3 := congrArg (res H htop.ge) h2
  rw [res_smul, res_res, map_sum] at h3
  let N := Finset.univ.sup k
  let T : Γ(H, ⊤) := ∑ i, (r i * g ^ (N - k i)) • t i
  have hT : res H (le_top : D g ≤ ⊤) T = g ^ (N + e) • res H le_top x := by
    rw [pow_add, mul_smul, h3, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hki : k i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [res_smul, ht, up_smul, res_smul, smul_smul, smul_smul, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hki, mul_comm]
  obtain ⟨n, hn⟩ := hkill (g ^ (N + e) • x - T) (by rw [map_sub, res_smul, hT, sub_self])
  refine ⟨n + (N + e), ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hn
  rw [hn]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ?_))
  simp

/-- **Generators up to powers for the localization at `g`.** Let `H` be a quasi-coherent sheaf on
`Spec R` whose restriction to the spectrum of the localization of `R` away from `g` is associated to
a finitely generated module. Finitely many global sections of `H` generate every global section up
to a power of `g`. -/
private theorem exists_generators_up_to_power {R : CommRingCat.{u}} (H : (Spec R).Modules)
    (hH : IsLocalizing (modulesSpecToSheaf.obj H)) (g : R)
    (hG : IsFGTilde (H.restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))) :
    ∃ s : Finset Γ(H, ⊤), ∀ x : Γ(H, ⊤), ∃ n : ℕ,
      g ^ n • x ∈ Submodule.span R (s : Set Γ(H, ⊤)) := by
  let a : R ⟶ CommRingCat.of (Localization.Away g) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away g))
  have ha : (Spec.map a).opensRange = D g := by
    rw [← Scheme.Hom.image_top_eq_opensRange]; simp [a]; rfl
  refine exists_generators_of_chart H hH g a ha (fun m c => ?_) hG
  obtain ⟨⟨_, e, rfl⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (g : R)) c
  choose r hr using hb
  refine ⟨e, r, fun i => ?_⟩
  have := hr i
  rw [Algebra.smul_def] at this
  exact this.symm

/-- **The condition on one chart.** Let `H` be a quasi-coherent sheaf on the spectrum of a
Noetherian ring which is associated to finitely generated modules near the points of the open subset
`W`. There is a map from `H` to a quasi-coherent sheaf vanishing on `W` such that every
quasi-coherent subsheaf of its kernel is associated to a finitely generated module. -/
private theorem exists_extension_condition {R : CommRingCat.{u}} [IsNoetherianRing R]
    (H : (Spec R).Modules) [SheafOfModules.IsQuasicoherent.{u} H] (W : (Spec R).Opens)
    (hW : ∀ x ∈ W, ∃ g : R, x ∈ D g ∧ D g ≤ W ∧ IsFGTilde (H.restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))))) :
    ∃ (T : (Spec R).Modules) (q : H ⟶ T), SheafOfModules.IsQuasicoherent.{u} T ∧
      IsZero (T.restrict W.ι) ∧ ∀ {A : (Spec R).Modules} (j : A ⟶ H) [Mono j]
        [SheafOfModules.IsQuasicoherent.{u} A], j ≫ q = 0 → IsFGTilde A := by
  have hH : IsLocalizing (modulesSpecToSheaf.obj H) := by
    rw [← isIso_fromTildeΓ_iff_isLocalizing]; infer_instance
  choose! g hxg hgW hg using hW
  have hWc : IsCompact (W : Set (Spec R)) := NoetherianSpace.isCompact _
  obtain ⟨t, ht⟩ := hWc.elim_finite_subcover (fun x : W => (D (g x.1) : Set (Spec R)))
    (fun x => (D (g x.1)).2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxg x hx⟩)
  obtain ⟨M₀, ⟨b⟩, hM₀⟩ : ∃ M₀ : ModuleCat.{u} R, Nonempty (H ≅ (tilde.functor R).obj M₀) ∧
      ∀ x : W, ∃ σ : Set M₀, σ.Finite ∧ ∀ y : M₀, ∃ n : ℕ, g x.1 ^ n • y ∈ Submodule.span R σ := by
    refine ⟨(modulesSpecToSheaf.obj H).presheaf.obj (op ⊤), ⟨(asIso H.fromTildeΓ).symm⟩,
      fun x => ?_⟩
    obtain ⟨s, hs⟩ := exists_generators_up_to_power H hH (g x.1) (hg x.1 x.2)
    exact ⟨(s : Set Γ(H, ⊤)), s.finite_toSet, hs⟩
  choose σ hσ hs using hM₀
  let M : Submodule R M₀ := ⨆ x : t, Submodule.span R (σ x.1)
  have hMfg : M.FG := Submodule.fg_iSup _ fun x => Submodule.fg_span (hσ x.1)
  have hMk (x : t) (y : M₀) : ∃ n : ℕ, g x.1 ^ n • y ∈ M := by
    obtain ⟨n, hn⟩ := hs x.1 y
    exact ⟨n, le_iSup (fun x : t => Submodule.span R (σ x.1)) x hn⟩
  let Q : ModuleCat.{u} R := ModuleCat.of R (M₀ ⧸ M)
  let π : M₀ ⟶ Q := ModuleCat.ofHom M.mkQ
  refine ⟨(tilde.functor R).obj Q, b.hom ≫ (tilde.functor R).map π, inferInstance, ?_, ?_⟩
  · refine isZero_tilde_restrict Q (fun x : t => g x.1) W ?_ fun x y => ?_
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hzx⟩
    · obtain ⟨y, rfl⟩ := M.mkQ_surjective y
      obtain ⟨n, hn⟩ := hMk x y
      exact ⟨n, by rw [← M.mkQ.map_smul]; exact (Submodule.Quotient.mk_eq_zero M).mpr hn⟩
  · intro A j _ _ hj
    let A₀ : ModuleCat.{u} R := (modulesSpecToSheaf.obj A).presheaf.obj (op ⊤)
    let a : A ≅ (tilde.functor R).obj A₀ := (asIso A.fromTildeΓ).symm
    let i : A₀ ⟶ M₀ := (tilde.functor R).preimage (a.inv ≫ j ≫ b.hom)
    have hi : (tilde.functor R).map i = a.inv ≫ j ≫ b.hom := (tilde.functor R).map_preimage _
    have him : Mono i := (tilde.functor R).mono_of_mono_map (by rw [hi]; infer_instance)
    have hii : Function.Injective i := (ModuleCat.mono_iff_injective i).mp him
    have h0 : i ≫ π = 0 := by
      apply (tilde.functor R).map_injective
      rw [Functor.map_comp, hi, Category.assoc, Category.assoc, hj, comp_zero, Functor.map_zero]
    have hr (y : A₀) : i.hom y ∈ M :=
      (Submodule.Quotient.mk_eq_zero M).mp (congrArg (fun φ : A₀ ⟶ Q => φ.hom y) h0)
    have : Module.Finite R M := Module.Finite.iff_fg.mpr hMfg
    refine ⟨A₀, Module.Finite.of_injective (i.hom.codRestrict M hr) fun y z h => ?_, ⟨a⟩⟩
    exact hii (congrArg Subtype.val h)

variable {X : Scheme.{u}}

/-- **Extension of coherent sheaves.** Let `U` be an open subscheme of a Noetherian scheme `X`.
Every sheaf of modules on `U` which is zero or finitely presented is isomorphic to the restriction
of a sheaf of modules on `X` which is zero or finitely presented.

Source: [A. Grothendieck, *Éléments de géométrie algébrique I. Le langage des schémas*, Publications
Mathématiques de l’IHÉS 4 (1960)][grothendieck1960egai], for the classical extension of coherent
sheaves from an open subscheme, formalized here. -/
theorem exists_extension [IsNoetherian X] (U : X.Opens) (V : (U : Scheme.{u}).Modules)
    (hV : ZeroOrFP V) :
    ∃ A : X.Modules, ZeroOrFP A ∧ Nonempty ((restrictFunctor U.ι).obj A ≅ V) := by
  have hVq := hV.isQuasicoherent
  let F := (pushforward U.ι).obj V
  have hF : SheafOfModules.IsQuasicoherent.{u} F := isQuasicoherent_pushforward_ι U V
  choose R f hf hx _ using fun x : X =>
    Scheme.exists_affine_mem_range_and_range_subset (Opens.mem_top x)
  have hcond (x : X) : ∃ (T : (Spec (R x)).Modules) (q : F.restrict (f x) ⟶ T),
      SheafOfModules.IsQuasicoherent.{u} T ∧ IsZero (T.restrict (f x ⁻¹ᵁ U).ι) ∧
        ∀ {A : (Spec (R x)).Modules} (j : A ⟶ F.restrict (f x)) [Mono j]
          [SheafOfModules.IsQuasicoherent.{u} A], j ≫ q = 0 → IsFGTilde A := by
    have := isNoetherianRing_of_chart (f x)
    refine exists_extension_condition (F.restrict (f x)) (f x ⁻¹ᵁ U) fun z hz => ?_
    let y : U := ⟨f x z, hz⟩
    obtain ⟨O, hyO, hO⟩ := hV.exists_nhd y
    have hzO : z ∈ f x ⁻¹ᵁ (U.ι ''ᵁ O) := ⟨y, hyO, rfl⟩
    obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hzg, hgO⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hzO (f x ⁻¹ᵁ (U.ι ''ᵁ O)).2
    have hgU : D g ≤ f x ⁻¹ᵁ U := by
      intro w hw
      obtain ⟨u, -, hu⟩ := hgO hw
      change f x w ∈ U
      rw [← hu]; exact u.2
    refine ⟨g, hzg, hgU, ?_⟩
    let a : R x ⟶ CommRingCat.of (Localization.Away g) :=
      CommRingCat.ofHom (algebraMap (R x) (Localization.Away g))
    have ha : (Spec.map a).opensRange = D g := by
      rw [← Scheme.Hom.image_top_eq_opensRange]; simp [a]; rfl
    have hmem (w) : Spec.map a w ∈ D g := by rw [← ha]; exact ⟨w, rfl⟩
    have hr : (Spec.map a ≫ f x).opensRange ≤ U := by
      rintro _ ⟨w, rfl⟩
      exact hgU (hmem w)
    let k : Spec (CommRingCat.of (Localization.Away g)) ⟶ U :=
      IsOpenImmersion.lift U.ι (Spec.map a ≫ f x) (by rw [Scheme.Opens.range_ι]; exact hr)
    have hk : k ≫ U.ι = Spec.map a ≫ f x := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion k := by
      have : IsOpenImmersion (k ≫ U.ι) := by rw [hk]; infer_instance
      exact IsOpenImmersion.of_comp k U.ι
    let e : (F.restrict (f x)).restrict (Spec.map a) ≅ V.restrict k :=
      ((restrictFunctorComp (Spec.map a) (f x)).app _).symm ≪≫ pushforwardRestrictIso U V k _ hk
    refine (hO k ?_).of_iso e.symm
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, huO, hu⟩ := hgO (hmem w)
    have h1 : U.ι (k w) = f x (Spec.map a w) := by
      rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply]
    have h2 : k w = u := Subtype.ext (h1.trans hu.symm)
    rw [h2]; exact huO
  choose T q hT hTz hq using hcond
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => ((f x).opensRange : Set X))
    fun x => (f x).opensRange.2.mem_nhds (hx x)
  let c (x : X) : ChartCondition F U := ⟨R x, f x, hf x, T x, hT x, q x, hTz x⟩
  obtain ⟨A, j, hA, hj, hjU, h⟩ := exists_cutOut F U (t.toList.map c)
  refine ⟨A, Or.inr (isFinitePresentation_of_charts A fun x => ?_),
    ⟨asIso ((restrictFunctor U.ι).map j) ≪≫ (restrictFunctorAdjCounitIso U.ι).app V⟩⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (Set.mem_univ x))
  have hc := h (c y) (List.mem_map.mpr ⟨y, by simpa using hy, rfl⟩)
  exact ⟨R y, f y, hf y, hxy, hq y ((restrictFunctor (f y)).map j) hc⟩

end AlgebraicGeometry.Scheme.Modules
