/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Group.Shrink
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
import MathlibExt.GroupTheory.ClassFunction

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra
open MathlibExt.GroupTheory.ClassFunctionWanted

noncomputable section

universe u v

namespace FDRep

/-- **Irreducible representations are simple objects.** Let $k$ be a field, $G$ a group and
$\rho$ an irreducible representation of $G$ on a finite-dimensional $k$-vector space $V$. Then
$\rho$, viewed as an object of the category of finite-dimensional representations of $G$ over
$k$, is a simple object. -/
public theorem simple_of_isIrreducible {k V : Type u} {G : Type v} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] : Simple (FDRep.of ρ) := by
  let F := forget₂ (FDRep k G) (Rep k G)
  constructor
  intro Y f hf
  constructor
  · intro hIso hzero
    have hsurj := (ConcreteCategory.bijective_of_isIso f).2
    have hsimple : IsSimpleModule k[G] ρ.asModule := inferInstance
    have hmodule : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] ρ.asModule
    have hV : Nontrivial V :=
      @Equiv.nontrivial V ρ.asModule ρ.asModuleEquiv.toEquiv.symm hmodule
    obtain ⟨x, hx⟩ := @exists_ne V hV 0
    obtain ⟨y, hy⟩ := hsurj x
    apply hx
    calc
      x = (ConcreteCategory.hom f) y := hy.symm
      _ = (ConcreteCategory.hom (0 : Y ⟶ FDRep.of ρ)) y :=
        ConcreteCategory.congr_hom hzero y
      _ = 0 := rfl
  · intro hne
    have hmap_ne : F.map f ≠ 0 := by
      intro h
      apply hne
      exact F.map_injective (by simpa using h)
    have hhom_ne : (F.map f).hom ≠ 0 := by
      intro h
      apply hmap_ne
      exact Rep.hom_ext h
    have hrep : (F.obj (FDRep.of ρ)).ρ = ρ := by
      simp only [F, FDRep.forget₂_ρ, FDRep.of_ρ']
      rfl
    let _ : (F.obj (FDRep.of ρ)).ρ.IsIrreducible :=
      hrep.symm ▸ (inferInstance : ρ.IsIrreducible)
    have hsurj : Function.Surjective (F.map f).hom :=
      (Representation.IsIrreducible.surjective_or_eq_zero (F.map f).hom).resolve_right hhom_ne
    have hmapEpi : Epi (F.map f) := (Rep.epi_iff_surjective (F.map f)).mpr hsurj
    let _ : Epi f := F.epi_of_epi_map hmapEpi
    exact isIso_of_mono_of_epi f

private def irrCharPairing {G : Type*} [Group G] [Finite G] (W : FDRep ℂ G) :
    (G → ℂ) →ₗ[ℂ] ℂ := by
  exact {
    toFun := fun f ↦ (Nat.card G : ℂ)⁻¹ * ∑ᶠ g, f g * W.character g⁻¹
    map_add' := by
      let _ := Fintype.ofFinite G
      intro f h
      simp only [finsum_eq_sum_of_fintype, Pi.add_apply, add_mul,
        Finset.sum_add_distrib, mul_add]
    map_smul' := by
      let _ := Fintype.ofFinite G
      intro c f
      simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      calc
        (Nat.card G : ℂ)⁻¹ * ∑ g, c * f g * W.character g⁻¹ =
            ∑ g, (Nat.card G : ℂ)⁻¹ * (c * f g * W.character g⁻¹) :=
          Finset.mul_sum _ _ _
        _ = ∑ g, c * ((Nat.card G : ℂ)⁻¹ * (f g * W.character g⁻¹)) := by
          apply Finset.sum_congr rfl
          intro g hg
          ring
        _ = c * ∑ g, (Nat.card G : ℂ)⁻¹ * (f g * W.character g⁻¹) :=
          (Finset.mul_sum _ _ _).symm
        _ = c * ((Nat.card G : ℂ)⁻¹ * ∑ g, f g * W.character g⁻¹) := by
          congr 1
          exact (Finset.mul_sum _ _ _).symm }

open Classical in
/-- **Row orthogonality for `irrCharPairing`.** Let $G$ be a finite group and let $V$, $W$ be
simple finite-dimensional complex representations of $G$. Then pairing the character of $V$
against $W$ gives $1$ if $V \cong W$ and $0$ otherwise. -/
private theorem irrCharPairing_character {G : Type*} [Group G] [Finite G]
    (V W : FDRep ℂ G) [Simple V] [Simple W] :
    irrCharPairing W V.character = if Nonempty (V ≅ W) then 1 else 0 := by
  let _ := Fintype.ofFinite G
  change (Nat.card G : ℂ)⁻¹ * ∑ᶠ g, V.character g * W.character g⁻¹ = _
  rw [finsum_eq_sum_of_fintype, FDRep.char_orthonormal]

/-- **Characters of nonisomorphic simple representations are linearly independent.** Let $G$ be
a finite group and let $(V_i)_{i \in I}$ be a family of simple finite-dimensional complex
representations of $G$ such that $V_i \cong V_j$ implies $i = j$. Then the characters of the
$V_i$ are linearly independent over $\mathbb{C}$. -/
public theorem linearIndependent_character {I G : Type*} [Group G] [Finite G]
    (V : I → FDRep ℂ G) [∀ i, Simple (V i)]
    (hV : ∀ ⦃i j⦄, Nonempty (V i ≅ V j) → i = j) :
    LinearIndependent ℂ fun i ↦ (V i).character := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  have hp := congrArg (irrCharPairing (V i)) h
  simp only [map_zero, map_sum, map_smul] at hp
  have hpair : ∀ j, irrCharPairing (V i) (V j).character = if j = i then 1 else 0 := by
    intro j
    rw [irrCharPairing_character]
    by_cases hj : j = i
    · simp [hj]
    · have hno : ¬Nonempty (V j ≅ V i) := fun hIso ↦ hj (hV hIso)
      simp [hj, hno]
  simp_rw [hpair] at hp
  simpa [hi] using hp

/-- **A class function orthogonal to all irreducible characters vanishes.** Let $G$ be a finite
group and let $f : G \to \mathbb{C}$ satisfy $f(hgh^{-1}) = f(g)$ for all $g, h \in G$. Suppose
that for every simple finite-dimensional complex representation $W$ of $G$, with character
$\chi_W$,

$$\frac{1}{|G|} \sum_{g \in G} f(g)\, \chi_W(g^{-1}) = 0.$$

Then $f = 0$. -/
public theorem eq_zero_of_isClassFunction_of_orthogonal {G : Type*} [Group G] [Finite G]
    (f : G → ℂ) (hf : ∀ g h : G, f (h * g * h⁻¹) = f g)
    (horth : ∀ (W : FDRep ℂ G) [Simple W],
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, f g * W.character g⁻¹ = 0) :
    f = 0 := by
  let _ := Fintype.ofFinite G
  -- Pull `f` back to a model of `G` in the lowest universe.
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let _ : Fintype (Shrink.{0} G) := .ofEquiv G e.symm.toEquiv
  have h0 : f ∘ e = 0 := by
    refine BurnsidePaqb.classfun_eq_zero_of_orth _ (fun g h ↦ by simp [hf]) fun c ↦ ?_
    obtain ⟨⟨V, hV⟩, rfl⟩ := Quotient.exists_rep c
    -- Restriction along `e.symm` is an equivalence, so it sends `V` to a simple representation
    -- of `G`, whose character at `e g` is by definition that of `V` at `g`.
    let F := (Action.resEquiv (FGModuleCat ℂ) e.symm).functor
    let _ : Simple (F.obj V) := simple_obj F V
    have h := horth (F.obj V)
    rw [finsum_eq_sum_of_fintype, ← e.toEquiv.sum_comp, ← Nat.card_congr e.toEquiv] at h
    exact h
  funext g
  simpa using congrFun h0 (e.symm g)

end FDRep

namespace MathlibExt.GroupTheory.IrreducibleCharacterBasisWanted

/-!
# Basis of irreducible characters

Row orthogonality of irreducible characters is `FDRep.char_orthonormal`; the
companion basis statements are recorded here: distinct irreducible complex
characters are linearly independent, they span the class functions, and there
are as many of them as conjugacy classes.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "orthonormal basis of irreducible characters" (reference-only, no Lean
formalization); J.-P. Serre, Linear Representations of Finite Groups, GTM 42,
§2.5–§2.7 (orthogonality relations and the basis theorem).
-/

/--
**Irreducible characters are linearly independent.** Let $G$ be a finite group. The irreducible
complex characters of $G$, that is, the functions $G \to \mathbb{C}$ that are the character of
some simple finite-dimensional complex representation of $G$, are linearly independent over
$\mathbb{C}$ in the space of functions $G \to \mathbb{C}$.

Proof: Apply row orthogonality (C. Teleman, *Representation Theory*, Cambridge lecture
notes, 2005, Theorem 8.10) as coordinate functionals to a vanishing finite linear
combination of pairwise distinct irreducible characters.

Proves `Wanted` entry `linearIndependent_irrCharacters`.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "orthonormal basis of irreducible characters"; J.-P. Serre, Linear
Representations of Finite Groups, GTM 42, §2.5 (independence of irreducible
characters).
-/
public theorem linearIndependent_irrCharacters (G : Type*) [Group G]
    [Finite G] :
    LinearIndependent ℂ (Subtype.val :
      {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} → (G → ℂ)) := by
  classical
  let V : {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} → FDRep ℂ G :=
    fun χ ↦ Classical.choose χ.property
  let _ : ∀ χ, Simple (V χ) := fun χ ↦ (Classical.choose_spec χ.property).1
  have hchar (χ) : (V χ).character = χ.1 := (Classical.choose_spec χ.property).2
  have hnoniso : ∀ ⦃χ ψ⦄, Nonempty (V χ ≅ V ψ) → χ = ψ := by
    intro χ ψ h
    apply Subtype.ext
    rw [← hchar χ, ← hchar ψ]
    exact FDRep.char_iso h.some
  have hLI := FDRep.linearIndependent_character V hnoniso
  convert hLI using 1
  ext χ g
  exact (congrFun (hchar χ) g).symm

/--
**Irreducible characters span the class functions.** Let $G$ be a finite group and let
$f : G \to \mathbb{C}$ satisfy $f(hgh^{-1}) = f(g)$ for all $g, h \in G$. Then $f$ is a
$\mathbb{C}$-linear combination of irreducible complex characters of $G$, that is, of functions
$G \to \mathbb{C}$ that are the character of some simple finite-dimensional complex representation
of $G$.

Proof: Subtract the orthogonal projection onto the irreducible characters. The
remainder vanishes by Schur's lemma, Maschke's theorem, and the regular
representation on a small model of the complex group algebra, as in the proof of
Teleman's Theorem 9.3 (completeness of characters).

Proves `Wanted` entry `mem_span_irrCharacters_of_isClassFunction`.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "orthonormal basis of irreducible characters"; J.-P. Serre, Linear
Representations of Finite Groups, GTM 42, §2.7, Theorem 6 (irreducible
characters span the class functions).
-/
public theorem mem_span_irrCharacters_of_isClassFunction (G : Type*)
    [Group G] [Finite G] (f : G → ℂ) (hf : ∀ g h : G, f (h * g * h⁻¹) = f g) :
    f ∈ Submodule.span ℂ
      {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} := by
  classical
  let _ := Fintype.ofFinite G
  let I := {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}
  let _ : Finite I := (linearIndependent_irrCharacters G).finite
  let _ := Fintype.ofFinite I
  let coeff : I → ℂ := fun χ ↦
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g * χ.1 g⁻¹
  let p : G → ℂ := ∑ χ : I, coeff χ • χ.1
  have hchar_class (χ : I) : ∀ g h : G, χ.1 (h * g * h⁻¹) = χ.1 g := by
    obtain ⟨V, hV, hχ⟩ := χ.property
    rw [← hχ]
    exact character_isClassFunction V
  have hp_class : ∀ g h : G, p (h * g * h⁻¹) = p g := by
    intro g h
    simp only [p, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [hchar_class χ g h]
  have hd_class : ∀ g h : G, (f - p) (h * g * h⁻¹) = (f - p) g := by
    intro g h
    simp only [Pi.sub_apply]
    rw [hf g h, hp_class g h]
  have horth : ∀ (W : FDRep ℂ G) [Simple W],
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, (f - p) g * W.character g⁻¹ = 0 := by
    intro W hW
    let χW : I := ⟨W.character, W, hW, rfl⟩
    have hpair (χ : I) : FDRep.irrCharPairing W χ.1 = if χ = χW then 1 else 0 := by
      by_cases heq : χ = χW
      · subst χ
        rw [ite_eq_left rfl]
        have hself := FDRep.irrCharPairing_character W W
        rw [ite_eq_left ⟨Iso.refl W⟩] at hself
        exact hself
      · obtain ⟨V, hV, hχ⟩ := χ.property
        rw [ite_eq_right heq, ← hχ, FDRep.irrCharPairing_character]
        have hno : ¬Nonempty (V ≅ W) := by
          intro hIso
          apply heq
          apply Subtype.ext
          exact hχ.symm.trans (FDRep.char_iso hIso.some)
        simp [hno]
    have hp_pair : FDRep.irrCharPairing W p = coeff χW := by
      simp only [p, map_sum, map_smul, hpair]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact Fintype.sum_ite_eq' χW coeff
    change FDRep.irrCharPairing W (f - p) = 0
    rw [map_sub, hp_pair]
    have hf_pair : FDRep.irrCharPairing W f = coeff χW := by
      unfold FDRep.irrCharPairing
      change (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, f g * W.character g⁻¹ = coeff χW
      rw [finsum_eq_sum_of_fintype]
    rw [hf_pair, sub_self]
  have hzero := FDRep.eq_zero_of_isClassFunction_of_orthogonal (f - p) hd_class horth
  have hfp : f = p := sub_eq_zero.mp hzero
  rw [hfp]
  apply Submodule.sum_mem
  intro χ hχ
  exact Submodule.smul_mem _ _ (Submodule.subset_span χ.property)

/--
**Number of irreducible characters.** Let $G$ be a finite group. The number of irreducible
complex characters of $G$, that is, of functions $G \to \mathbb{C}$ that are the character of
some simple finite-dimensional complex representation of $G$, equals the number of conjugacy
classes of $G$.

Proof: The irreducible characters are linearly independent and span the class functions, so
they form a basis of that space; compare its cardinality with the known dimension of that
space (P. Etingof et al., *Introduction to representation theory*, arXiv:0901.0827,
Theorem 3.5 and Corollary 3.6).

Proves `Wanted` entry `card_irrCharacters_eq_card_conjClasses`.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "orthonormal basis of irreducible characters"; J.-P. Serre, Linear
Representations of Finite Groups, GTM 42, §2.7 (number of irreducible
characters).
-/
public theorem card_irrCharacters_eq_card_conjClasses (G : Type*)
    [Group G] [Finite G] :
    Nat.card {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} =
      Nat.card (ConjClasses G) := by
  classical
  let _ := Fintype.ofFinite G
  let I := {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}
  let _ : Finite I := (linearIndependent_irrCharacters G).finite
  let _ := Fintype.ofFinite I
  have hspan : Submodule.span ℂ
      {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} =
      classFunctions G ℂ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro χ hχ
      obtain ⟨V, hV, hchar⟩ := hχ
      change IsClassFunction χ
      rw [← hchar]
      exact character_isClassFunction V
    · intro f hf
      exact mem_span_irrCharacters_of_isClassFunction G f hf
  have hfinrank := finrank_span_eq_card (linearIndependent_irrCharacters G)
  change Module.finrank ℂ ↥(Submodule.span ℂ
    (Set.range (Subtype.val : I → (G → ℂ)))) = Fintype.card I at hfinrank
  have hrange : Set.range (Subtype.val : I → (G → ℂ)) =
      {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ} :=
    Subtype.range_val_subtype
  rw [hrange, hspan] at hfinrank
  change Nat.card I = Nat.card (ConjClasses G)
  rw [Nat.card_eq_fintype_card]
  exact hfinrank.symm.trans (finrank_classFunctions_eq_card_conjClasses G ℂ)

end MathlibExt.GroupTheory.IrreducibleCharacterBasisWanted
