/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SubsheafCutOut
public import Mathlib.RingTheory.Filtration

/-!
# Vanishing of associated sheaves over an open subset, and the Artin–Rees lemma

Let `K` be a subsheaf, vanishing on an open subset `W`, of a sheaf on the spectrum of a Noetherian
ring, both associated to finitely generated modules. Some map from the sheaf to a quasi-coherent
sheaf vanishing on `W` is a monomorphism on `K`.

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for the classical Artin–Rees lemma; this
form for sheaves on the spectrum of a Noetherian ring is formalized here.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

open PushforwardLocalizing

variable {R : CommRingCat.{u}}

/-- Sections over `D(h)` of the sheaf of a module killed by a power of `g` vanish if
`D(h) ⊆ D(g)`. -/
private lemma sections_eq_zero (Q : ModuleCat.{u} R) (g h : R) (hh : D h ≤ D g)
    (hQ : ∀ x : Q, ∃ n : ℕ, g ^ n • x = 0) (s : Γ((tilde.functor R).obj Q, D h)) : s = 0 := by
  have hloc : IsLocalizedModule.Away h (tilde.toOpen Q (PrimeSpectrum.basicOpen h)).hom :=
    inferInstance
  obtain ⟨m, y, hy⟩ := hloc.surj _ _ s
  obtain ⟨n, hn⟩ := hQ y
  have hy' : h ^ m • s = (tilde.toOpen Q (PrimeSpectrum.basicOpen h)).hom y := hy
  refine regular (f := h) le_rfl m (regular (f := g) hh n ?_)
  rw [hy', smul_zero, smul_zero]
  have := (tilde.toOpen Q (PrimeSpectrum.basicOpen h)).hom.map_smul (g ^ n) y
  rw [hn, map_zero] at this
  exact this.symm

/-- Let `Q` be a module over a commutative ring `R` and `W` an open subset of `Spec R` contained in
a union of basic open subsets `D(g i)`. If every element of `Q` is killed by a power of each `g i`,
then the sheaf associated to `Q` restricts to zero on `W`. -/
theorem isZero_tilde_restrict (Q : ModuleCat.{u} R) {ι : Type*} (g : ι → R) (W : (Spec R).Opens)
    (hW : W ≤ ⨆ i, D (g i)) (h : ∀ i, ∀ x : Q, ∃ n : ℕ, g i ^ n • x = 0) :
    IsZero (((tilde.functor R).obj Q).restrict W.ι) := by
  refine isZero_of_sections _ fun O => ⟨fun s t => ?_⟩
  have key (O' : (Spec R).Opens) (hO' : O' ≤ W) (s t : Γ((tilde.functor R).obj Q, O')) :
      s = t := by
    apply TopCat.Presheaf.IsSheaf.section_ext ((tilde.functor R).obj Q).isSheaf
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW (hO' hx))
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show x ∈ (O' ⊓ D (g i) : (Spec R).Opens) from ⟨hx, hi⟩) (O' ⊓ D (g i)).2
    refine ⟨D f, fun y hy => (hf hy).1, hxf, ?_⟩
    rw [sections_eq_zero Q (g i) f (fun y hy => (hf hy).2) (h i)
        (((tilde.functor R).obj Q).presheaf.map _ s),
      sections_eq_zero Q (g i) f (fun y hy => (hf hy).2) (h i)
        (((tilde.functor R).obj Q).presheaf.map _ t)]
  refine key (W.ι ''ᵁ O) ?_ s t
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- **Artin–Rees.** Let `K` be a submodule of a finite module `N` over a Noetherian ring, and let
`g i` be elements of the ring, each of which has a power killing `K`. Then `N` has a submodule
meeting `K` trivially whose quotient is killed by a power of each `g i`.

Source: [Eisenbud, *Commutative Algebra*][eisenbud1995commutative]; this form is formalized here. -/
private theorem exists_avoiding_submodule {A N : Type*} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup N] [Module A N] [Module.Finite A N] (K : Submodule A N) {ι : Type*}
    (g : ι → A) (h : ∀ i, ∃ n : ℕ, ∀ x ∈ K, g i ^ n • x = 0) :
    ∃ M : Submodule A N, M ⊓ K = ⊥ ∧ ∀ i, ∃ n : ℕ, ∀ x : N, g i ^ n • x ∈ M := by
  choose n hn using h
  let I : Ideal A := Ideal.span (Set.range fun i => g i ^ n i)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I K
  refine ⟨I ^ (k + 1) • ⊤, ?_, fun i => ⟨n i * (k + 1), fun x => ?_⟩⟩
  · rw [hk (k + 1) (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one, eq_bot_iff]
    refine (Submodule.smul_mono (le_refl I) inf_le_right).trans ?_
    rw [Submodule.smul_le]
    intro r hr x hx
    rw [Submodule.mem_bot]
    induction hr using Submodule.span_induction with
    | mem r hr => obtain ⟨i, rfl⟩ := hr; exact hn i x hx
    | zero => exact zero_smul _ _
    | add r s _ _ hr hs => rw [add_smul, hr, hs, add_zero]
    | smul c r _ hr => rw [smul_assoc, hr, smul_zero]
  · rw [pow_mul]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _) trivial

variable {X : Scheme.{u}}

open MathlibExt.AlgebraicGeometry.AffineVanishing MathlibExt.AlgebraicGeometry.CoherentClosure in
/-- The cokernel of a map of quasi-coherent sheaves is quasi-coherent. -/
private theorem isQuasicoherent_cokernel {F G : X.Modules} (m : F ⟶ G)
    [SheafOfModules.IsQuasicoherent.{u} F] [SheafOfModules.IsQuasicoherent.{u} G] :
    SheafOfModules.IsQuasicoherent.{u} (cokernel m) :=
  (isQuasicoherent_iff _).mpr fun U hU => (tilde.functor _).essImage.prop_of_iso
    (PreservesCokernel.iso (restrictFunctor hU.fromSpec) m).symm
    (qc_cokernel ((isQuasicoherent_iff F).mp ‹_› U hU) ((isQuasicoherent_iff G).mp ‹_› U hU) _)

/-- Let `N` be a quasi-coherent sheaf on a locally Noetherian scheme which is zero or finitely
presented. Every quasi-coherent subsheaf of `N` is zero or finitely presented. -/
theorem zeroOrFP_of_mono [IsLocallyNoetherian X] {A N : X.Modules} (j : A ⟶ N) [Mono j]
    [SheafOfModules.IsQuasicoherent.{u} A] [SheafOfModules.IsQuasicoherent.{u} N]
    (hN : ZeroOrFP N) : ZeroOrFP A := by
  have hq : SheafOfModules.IsQuasicoherent.{u} (cokernel j) := isQuasicoherent_cokernel j
  have h := @ZeroOrFP.kernel _ _ _ _ (cokernel.π j) hN hq
  let e : A ≅ kernel (cokernel.π j) :=
    IsLimit.conePointUniqueUpToIso (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _))
      (limit.isLimit _)
  exact h.imp (fun h => h.of_iso e)
    (fun h => (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm h)

/-- A map of sheaves of modules on a scheme is zero if every point lies in the image of an open
immersion from an affine scheme along which the map restricts to zero. -/
theorem eq_zero_of_charts {B K : X.Modules} (b : B ⟶ K)
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      x ∈ f.opensRange ∧ (restrictFunctor f).map b = 0) : b = 0 := by
  ext O s
  apply TopCat.Presheaf.IsSheaf.section_ext K.isSheaf
  intro x hx
  obtain ⟨R, f, hf, hxf, h0⟩ := h x
  have hle : f ''ᵁ (f ⁻¹ᵁ O) ≤ O := Scheme.Hom.image_preimage_le f O
  refine ⟨f ''ᵁ (f ⁻¹ᵁ O), hle, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hxf
    exact ⟨y, hx, rfl⟩
  · have h1 : b.app (f ''ᵁ (f ⁻¹ᵁ O)) (B.presheaf.map (homOfLE hle).op s) = 0 :=
      congr(($h0).app (f ⁻¹ᵁ O) (B.presheaf.map (homOfLE hle).op s))
    have h2 := congr($(b.mapPresheaf.naturality (homOfLE hle).op) s)
    refine Eq.trans ?_ (h1.trans (map_zero (K.presheaf.map (homOfLE hle).op).hom).symm)
    exact h2.symm

/-- **Separating a subsheaf on an affine chart.** Let `R` be a Noetherian ring, let `k : K ⟶ N` be a
monomorphism between sheaves on `Spec R` associated to finitely generated modules, and suppose that
`K` vanishes on the open subset `W`. There is a map `q` from `N` to a quasi-coherent sheaf vanishing
on `W` such that `k ≫ q` is a monomorphism. -/
theorem exists_chart_condition {R : CommRingCat.{u}} [IsNoetherianRing R]
    {K N : (Spec R).Modules} (k : K ⟶ N) [Mono k] (hK : IsFGTilde K) (hN : IsFGTilde N)
    (W : (Spec R).Opens) (hz : IsZero (K.restrict W.ι)) :
    ∃ (T : (Spec R).Modules) (q : N ⟶ T), SheafOfModules.IsQuasicoherent.{u} T ∧
      IsZero (T.restrict W.ι) ∧ Mono (k ≫ q) := by
  obtain ⟨K₀, hK₀, ⟨a'⟩⟩ := hK
  obtain ⟨N₀, hN₀, ⟨a⟩⟩ := hN
  let g : K₀ ⟶ N₀ := (tilde.functor R).preimage (a'.inv ≫ k ≫ a.hom)
  have hg : (tilde.functor R).map g = a'.inv ≫ k ≫ a.hom := (tilde.functor R).map_preimage _
  have hgm : Mono g := (tilde.functor R).mono_of_mono_map (by rw [hg]; infer_instance)
  have hgi : Function.Injective g := (ModuleCat.mono_iff_injective g).mp hgm
  have hWc : IsCompact (W : Set (Spec R)) := NoetherianSpace.isCompact _
  obtain ⟨κ, hκ, γ, hγ⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact W hWc
  have hkill (i : κ) : ∃ n : ℕ, ∀ y : K₀, γ i ^ n • y = 0 := by
    have hle : D (γ i) ≤ W := by rw [hγ]; exact le_iSup_of_le i le_rfl
    have hsub : Subsingleton Γ((tilde.functor R).obj K₀, D (γ i)) := by
      have : IsZero (((tilde.functor R).obj K₀).restrict W.ι) :=
        hz.of_iso ((restrictFunctor W.ι).mapIso a'.symm)
      exact subsingleton_sections_of_le this _ hle
    have hloc : IsLocalizedModule.Away (γ i)
      (tilde.toOpen K₀ (PrimeSpectrum.basicOpen (γ i))).hom := inferInstance
    have h1 (y : K₀) : ∃ n : ℕ, γ i ^ n • y = 0 := by
      have h2 : (tilde.toOpen K₀ (PrimeSpectrum.basicOpen (γ i))).hom y = 0 := hsub.elim _ _
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers (γ i)) _).mp h2
      exact ⟨n, hn⟩
    obtain ⟨S, hS⟩ := hK₀.fg_top
    choose n hn using h1
    refine ⟨S.sup n, fun y => ?_⟩
    have hy : y ∈ Submodule.span R (S : Set K₀) := hS ▸ trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) hy), pow_add, mul_smul, hn, smul_zero]
    | zero => exact smul_zero _
    | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
    | smul c y _ hy => rw [smul_comm, hy, smul_zero]
  obtain ⟨M, hM, hMk⟩ := exists_avoiding_submodule (LinearMap.range g.hom) γ (fun i => by
    obtain ⟨n, hn⟩ := hkill i
    refine ⟨n, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [← g.hom.map_smul, hn, map_zero])
  let Q : ModuleCat.{u} R := ModuleCat.of R (N₀ ⧸ M)
  let π : N₀ ⟶ Q := ModuleCat.ofHom M.mkQ
  refine ⟨(tilde.functor R).obj Q, a.hom ≫ (tilde.functor R).map π, inferInstance, ?_, ?_⟩
  · refine isZero_tilde_restrict Q γ W hγ.le fun i x => ?_
    obtain ⟨n, hn⟩ := hMk i
    refine ⟨n, ?_⟩
    obtain ⟨x, rfl⟩ := M.mkQ_surjective x
    rw [← M.mkQ.map_smul]
    exact (Submodule.Quotient.mk_eq_zero M).mpr (hn x)
  · have hinj : Mono (g ≫ π) := by
      rw [ModuleCat.mono_iff_injective]
      refine (injective_iff_map_eq_zero (g ≫ π).hom).mpr fun y hy => ?_
      have h1 : g.hom y ∈ M := (Submodule.Quotient.mk_eq_zero M).mp hy
      have h2 : g.hom y ∈ M ⊓ LinearMap.range g.hom := ⟨h1, y, rfl⟩
      rw [hM, Submodule.mem_bot] at h2
      exact hgi (h2.trans (map_zero g.hom).symm)
    have h1 : k ≫ a.hom ≫ (tilde.functor R).map π =
        a'.hom ≫ (tilde.functor R).map (g ≫ π) := by
      rw [Functor.map_comp, hg, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    rw [h1]
    infer_instance

end AlgebraicGeometry.Scheme.Modules
