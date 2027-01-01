/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.LocalLifts
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Rational sheaves split by closed covers on compact Hausdorff spaces

A sheaf `F` is *split by covers* (`SplitByCovers`) when, for every finite closed cover, its identity
is a sum of endomorphisms factoring through the restrictions of `F` to the members of the cover.
Injective sheaves have this property. On a compact Hausdorff space, the sections of such a sheaf
over a closed subset extend (`SplitByCovers.exists_extend`), and it has no cohomology in positive
degrees (`SplitByCovers.ext_eq_zero`).

On a compact Hausdorff space, a cohomology class with coefficients in any rational sheaf that
vanishes on a closed subset also vanishes near it (`exists_open_ext_restr_eq_zero`). The proof is by
induction on the degree, through an embedding into an injective sheaf. In the proof of the Künneth
isomorphism, this takes the place of the proper base change theorem.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {Z W : TopCat.{0}}

/-- A rational sheaf is split by closed covers when, for every finite closed cover, its identity
is a sum of endomorphisms factoring through the restrictions to the members of the cover. -/
def SplitByCovers (F : RationalSheaf Z) : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ι → Closeds Z), (∀ z, ∃ i, z ∈ (N i : Set Z)) →
    ∃ r : ∀ i, (restr (N i)).obj F ⟶ F, ∑ i, (toRestr (N i)).app F ≫ r i = 𝟙 F

/-- Injective rational sheaves are split by closed covers. -/
theorem splitByCovers_of_injective (I : RationalSheaf Z) [Injective I] : SplitByCovers I := by
  intro ι _ N hN
  classical
  have : HasFiniteBiproducts (RationalSheaf Z) := Abelian.hasFiniteBiproducts
  let m : I ⟶ ⨁ fun i => (restr (N i)).obj I := biproduct.lift fun i => (toRestr (N i)).app I
  have hm : Mono m := by
    apply mono_of_st
    intro z
    obtain ⟨i, hi⟩ := hN z
    have h1 := (isRestr_toRestr (N i) I).iso z hi
    have h2 : (st z).map m ≫ (st z).map (biproduct.π _ i) = (st z).map ((toRestr (N i)).app I) := by
      rw [← Functor.map_comp, biproduct.lift_π]
    exact mono_of_mono_fac h2
  refine ⟨fun i => biproduct.ι (fun i => (restr (N i)).obj I) i ≫
    Injective.factorThru (𝟙 I) m, ?_⟩
  simp_rw [← Category.assoc]
  rw [← Preadditive.sum_comp, ← biproduct.lift_eq]
  exact Injective.comp_factorThru (𝟙 I) m

/-- The restriction to a closed subset has zero stalks where the sheaf has zero stalks. -/
theorem isZero_st_restr (S : Closeds Z) {F : RationalSheaf Z} {z : Z}
    (h : IsZero ((st z).obj F)) : IsZero ((st z).obj ((restr S).obj F)) := by
  by_cases hz : z ∈ (S : Set Z)
  · have := (isRestr_toRestr S F).iso z hz
    exact h.of_iso (asIso ((st z).map ((toRestr S).app F))).symm
  · exact (isRestr_toRestr S F).zero z hz

/-- The restriction of a sheaf split by covers to a closed subset is split by covers. -/
theorem SplitByCovers.restr {F : RationalSheaf Z} (h : SplitByCovers F) (S : Closeds Z) :
    SplitByCovers ((restr S).obj F) := by
  intro ι _ N hN
  obtain ⟨r, hr⟩ := h ι N hN
  have hd (i : ι) : ∃ d : (BettiKunneth.restr (N i)).obj ((BettiKunneth.restr S).obj F) ⟶
      (BettiKunneth.restr S).obj ((BettiKunneth.restr (N i)).obj F),
      (toRestr (N i)).app _ ≫ d = (BettiKunneth.restr S).map ((toRestr (N i)).app F) :=
    (isRestr_toRestr (N i) _).exists_desc _ fun z hz =>
      isZero_st_restr S ((isRestr_toRestr (N i) F).zero z hz)
  choose d hd using hd
  refine ⟨fun i => d i ≫ (BettiKunneth.restr S).map (r i), ?_⟩
  simp_rw [← Category.assoc, hd, ← Functor.map_comp]
  rw [← Functor.map_sum, hr]
  exact (BettiKunneth.restr S).map_id F

section Compact

variable [CompactSpace Z] [T2Space Z]

/-- On a compact Hausdorff space, if every point has a neighbourhood whose closed subsets all have a
property, then some finite closed cover consists of sets with this property. -/
theorem exists_closed_cover (P : Closeds Z → Prop)
    (h : ∀ z : Z, ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O → P S) :
    ∃ (ι : Type) (_ : Fintype ι) (N : ι → Closeds Z), (∀ i, P (N i)) ∧
      ∀ z, ∃ i, z ∈ (N i : Set Z) := by
  choose O hO hP using h
  have hN (z : Z) : ∃ N : Closeds Z, (N : Set Z) ∈ nhds z ∧ (N : Set Z) ⊆ O z := by
    obtain ⟨t, ht, hc, hs⟩ := exists_mem_nhds_isClosed_subset ((O z).isOpen.mem_nhds (hO z))
    exact ⟨⟨t, hc⟩, ht, hs⟩
  choose N hN hNO using hN
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun z => (N z : Set Z))
    (fun z _ => hN z)
  refine ⟨t, inferInstance, fun i => N i, fun i => hP _ _ (hNO _), fun z => ?_⟩
  have := ht (Set.mem_univ z)
  simp only [Set.mem_iUnion] at this
  obtain ⟨i, hi, hz⟩ := this
  exact ⟨⟨i, hi⟩, hz⟩

/-- On a compact Hausdorff space, the sections over a closed subset of a sheaf split by covers
extend to the whole space. -/
theorem SplitByCovers.exists_extend {F : RationalSheaf Z} (h : SplitByCovers F) (S : Closeds Z)
    (e : rationalConstantSheaf Z ⟶ (BettiKunneth.restr S).obj F) :
    ∃ t : rationalConstantSheaf Z ⟶ F, t ≫ (toRestr S).app F = e := by
  obtain ⟨ι, _, N, hN, hc⟩ := exists_closed_cover _ (exists_lift_restr S e)
  obtain ⟨r, hr⟩ := h ι N hc
  choose t ht using hN
  refine ⟨∑ i, t i ≫ r i, ?_⟩
  have h1 (i : ι) : (t i ≫ r i) ≫ (toRestr S).app F =
      e ≫ (BettiKunneth.restr S).map ((toRestr (N i)).app F ≫ r i) := by
    have hn := (toRestr S).naturality (r i)
    rw [Category.assoc, Functor.map_comp, ← Category.assoc e, ← ht i, Category.assoc]
    exact congrArg (t i ≫ ·) hn
  rw [Preadditive.sum_comp]
  simp_rw [h1]
  rw [← Preadditive.comp_sum, ← Functor.map_sum, hr]
  exact (congrArg (e ≫ ·) ((BettiKunneth.restr S).map_id F)).trans (Category.comp_id e)

end Compact

/-- Every rational sheaf is the first term of a short exact sequence whose middle term is injective.
-/
theorem exists_injSeq (F : RationalSheaf Z) :
    ∃ (I G : RationalSheaf Z) (i : F ⟶ I) (p : I ⟶ G) (w : i ≫ p = 0),
      Injective I ∧ (ShortComplex.mk i p w).ShortExact :=
  ⟨Injective.under F, cokernel (Injective.ι F), Injective.ι F, cokernel.π _,
    cokernel.condition _, inferInstance,
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := inferInstanceAs (Mono (Injective.ι F))
      epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι F))) }⟩

section Connecting

variable {F I G A : RationalSheaf Z} {i : F ⟶ I} {p : I ⟶ G} {w : i ≫ p = 0}
  (hS : (ShortComplex.mk i p w).ShortExact)

/-- The connecting class of a short exact sequence. -/
private def conn : Ext G F 1 := hS.extClass

/-- The connecting class of the restriction of a short exact sequence to a closed subset. -/
private def connRestr (N : Closeds Z) : Ext ((restr N).obj G) ((restr N).obj F) 1 :=
  (hS.map_of_exact (restr N)).extClass

private theorem p_comp_conn : (Ext.mk₀ p).comp (conn hS) (zero_add 1) = 0 := hS.comp_extClass

private theorem p_comp_connRestr (N : Closeds Z) :
    (Ext.mk₀ ((restr N).map p)).comp (connRestr hS N) (zero_add 1) = 0 :=
  (hS.map_of_exact (restr N)).comp_extClass

/-- Every class of positive degree is a connecting class when the middle term is injective. -/
private theorem exists_conn [Injective I] {n : ℕ} (β : Ext A F (n + 1)) :
    ∃ x : Ext A G n, x.comp (conn hS) rfl = β :=
  Ext.covariant_sequence_exact₁ A hS β (Ext.eq_zero_of_injective _) rfl

private theorem exists_of_comp_connRestr_eq_zero (N : Closeds Z) {n : ℕ}
    (x : Ext A ((restr N).obj G) n) (h : x.comp (connRestr hS N) rfl = 0) :
    ∃ y : Ext A ((restr N).obj I) n, y.comp (Ext.mk₀ ((restr N).map p)) (add_zero n) = x :=
  Ext.covariant_sequence_exact₃ A (hS.map_of_exact (restr N)) x rfl h

private theorem conn_comp_toRestr (N : Closeds Z) :
    (conn hS).comp (Ext.mk₀ ((toRestr N).app F)) (add_zero 1) =
      (Ext.mk₀ ((toRestr N).app G)).comp (connRestr hS N) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality hS (hS.map_of_exact (restr N))
    ((ShortComplex.mk i p w).mapNatTrans (toRestr N))

/-- Restriction to a closed subset is compatible with the connecting classes. -/
private theorem comp_conn_comp_toRestr (N : Closeds Z) {n : ℕ} (x : Ext A G n) :
    (x.comp (conn hS) rfl).comp (Ext.mk₀ ((toRestr N).app F)) (add_zero (n + 1)) =
      (x.comp (Ext.mk₀ ((toRestr N).app G)) (add_zero n)).comp (connRestr hS N) rfl := by
  rw [Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega), conn_comp_toRestr,
    Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega)]

end Connecting

/-- A class of positive degree vanishes on small closed sets. -/
private theorem exists_open_ext_eq_zero (n : ℕ) : ∀ {F : RationalSheaf Z}
    (β : Ext (rationalConstantSheaf Z) F (n + 1)) (z : Z),
    ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
      β.comp (Ext.mk₀ ((toRestr S).app F)) (add_zero (n + 1)) = 0 := by
  induction n with
  | zero =>
    intro F β z
    obtain ⟨I, G, i, p, w, hI, hS⟩ := exists_injSeq F
    obtain ⟨x, rfl⟩ := exists_conn hS β
    obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    have : Epi p := hS.epi_g
    obtain ⟨O, hO, h⟩ := exists_lift_epi p a z
    refine ⟨O, hO, fun S hS' => ?_⟩
    obtain ⟨t, ht⟩ := h S hS'
    rw [comp_conn_comp_toRestr hS S]
    change ((Ext.mk₀ a).comp (Ext.mk₀ _) _).comp _ _ = 0
    rw [Ext.mk₀_comp_mk₀, ← ht, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) rfl, p_comp_connRestr, Ext.comp_zero]
  | succ n ih =>
    intro F β z
    obtain ⟨I, G, i, p, w, hI, hS⟩ := exists_injSeq F
    obtain ⟨x, rfl⟩ := exists_conn hS β
    obtain ⟨O, hO, h⟩ := ih x z
    refine ⟨O, hO, fun S hS' => ?_⟩
    rw [comp_conn_comp_toRestr hS S, h S hS', Ext.zero_comp]

/-- A sheaf split by covers on a compact Hausdorff space has no cohomology in positive degrees. -/
theorem SplitByCovers.ext_eq_zero [CompactSpace Z] [T2Space Z] {F : RationalSheaf Z}
    (h : SplitByCovers F) {n : ℕ} (β : Ext (rationalConstantSheaf Z) F (n + 1)) : β = 0 := by
  obtain ⟨ι, _, N, hN, hc⟩ := exists_closed_cover _ (exists_open_ext_eq_zero n β)
  obtain ⟨r, hr⟩ := h ι N hc
  rw [← Ext.comp_mk₀_id β, ← hr, Ext.mk₀_sum, Ext.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero (n + 1)) (add_zero 0) (by omega),
    hN i, Ext.zero_comp]

/-- **Vanishing extends to neighbourhoods.** On a compact Hausdorff space, a cohomology class
vanishing on a closed subset vanishes on the closed subsets of some neighbourhood of it. -/
theorem exists_open_ext_restr_eq_zero [CompactSpace Z] [T2Space Z] (n : ℕ) :
    ∀ {F : RationalSheaf Z} (β : Ext (rationalConstantSheaf Z) F n) (S₀ : Closeds Z),
    β.comp (Ext.mk₀ ((toRestr S₀).app F)) (add_zero n) = 0 →
    ∃ O : Opens Z, (S₀ : Set Z) ⊆ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
      β.comp (Ext.mk₀ ((toRestr S).app F)) (add_zero n) = 0 := by
  induction n with
  | zero =>
    intro F β S₀ h
    obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective β
    change (Ext.mk₀ a).comp (Ext.mk₀ _) _ = 0 at h
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h
    have hv (z : S₀) : val a z.1 = 0 := by
      have h1 : val (a ≫ (toRestr S₀).app F) z.1 = 0 := by
        rw [h]; exact val_zero _
      have := (isRestr_toRestr S₀ F).iso z.1 z.2
      rw [val_comp] at h1
      exact (ConcreteCategory.bijective_of_isIso ((st z.1).map ((toRestr S₀).app F))).1
        (h1.trans (map_zero _).symm)
    choose O hO hOv using fun z : S₀ => exists_open_val_eq_zero a z.1 (hv z)
    refine ⟨⨆ z, O z, fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hO ⟨z, hz⟩⟩, fun S hS => ?_⟩
    change (Ext.mk₀ a).comp (Ext.mk₀ _) _ = 0
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff]
    refine val_ext fun z => ?_
    by_cases hz : z ∈ (S : Set Z)
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hS hz)
      rw [val_comp, hOv i z hi]
      exact (map_zero _).trans (val_zero z).symm
    · have hz0 := (isRestr_toRestr S F).zero z hz
      rw [val_eq_zero_of_isZero _ hz0, val_eq_zero_of_isZero _ hz0]
  | succ n ih =>
    intro F β S₀ h
    obtain ⟨I, G, i, p, w, hI, hS⟩ := exists_injSeq F
    obtain ⟨x, rfl⟩ := exists_conn hS β
    rw [comp_conn_comp_toRestr hS S₀ x] at h
    obtain ⟨e, he⟩ := exists_of_comp_connRestr_eq_zero hS S₀ _ h
    have hI : SplitByCovers I := splitByCovers_of_injective _
    obtain ⟨t, ht⟩ : ∃ t : Ext (rationalConstantSheaf Z) I n,
        t.comp (Ext.mk₀ ((toRestr S₀).app I)) (add_zero n) = e := by
      cases n with
      | zero =>
        obtain ⟨e', rfl⟩ := Ext.addEquiv₀.symm.surjective e
        obtain ⟨t, ht⟩ := hI.exists_extend S₀ e'
        refine ⟨Ext.mk₀ t, (Ext.mk₀_comp_mk₀ _ _).trans ?_⟩
        exact congrArg Ext.mk₀ ht
      | succ n => exact ⟨0, by rw [Ext.zero_comp]; exact ((hI.restr S₀).ext_eq_zero e).symm⟩
    have hu : (t.comp (Ext.mk₀ p) (add_zero n)).comp (conn hS) rfl = 0 := by
      rw [Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega), p_comp_conn, Ext.comp_zero]
    have hu0 : (t.comp (Ext.mk₀ p) (add_zero n)).comp (Ext.mk₀ ((toRestr S₀).app G))
        (add_zero n) = x.comp (Ext.mk₀ ((toRestr S₀).app G)) (add_zero n) := by
      rw [← he, ← ht, Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega),
        Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀]
      exact congrArg (fun y => t.comp (Ext.mk₀ y) (add_zero n)) ((toRestr S₀).naturality p)
    obtain ⟨O, hO, h1⟩ := ih (x + -(t.comp (Ext.mk₀ p) (add_zero n))) S₀ (by
      rw [Ext.add_comp, Ext.neg_comp, hu0, add_neg_cancel])
    refine ⟨O, hO, fun S hS' => ?_⟩
    have hx' : (x + -(t.comp (Ext.mk₀ p) (add_zero n))).comp (conn hS) rfl =
        x.comp (conn hS) rfl := by
      rw [Ext.add_comp, Ext.neg_comp, hu, neg_zero, add_zero]
    rw [← hx', comp_conn_comp_toRestr hS S, h1 S hS', Ext.zero_comp]

end MathlibExt.AlgebraicGeometry.BettiKunneth
