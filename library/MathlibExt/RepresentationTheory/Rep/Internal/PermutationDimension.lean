/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Maps, products and telescopes of permutation representations

These constructions are used for dimension bounds and for the Kropholler group.
-/

@[expose] public section

open CategoryTheory Limits
open scoped MonoidAlgebra

universe u

namespace MonoidAlgebra

variable {k : Type*} [Ring k] {S Y : Type*}

/-- A surjection induces a surjective linear map on free modules. -/
lemma mapDomainLinearMap_surjective {f : S → Y} (hf : Function.Surjective f) :
    Function.Surjective (mapDomainLinearMap k k f : k[S] →ₗ[k] k[Y]) := fun v => by
  obtain ⟨w, hw⟩ := Finsupp.mapDomain_surjective hf v.coeff
  exact ⟨.ofCoeff w, MonoidAlgebra.ext (by simpa using hw)⟩

end MonoidAlgebra

namespace Rep

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

/-- The category of representations admits extension groups in the given universe. -/
instance instHasExt : HasExt.{u} (Rep.{u} k G) := hasExt_of_enoughProjectives.{u} _

/-! ### Morphisms out of permutation representations -/

variable {S S' : Type u} [MulAction G S] [MulAction G S']

/-- The linear extension of an equivariant map from a group action to a representation. -/
noncomputable def ofMulActionHom (E : Rep k G) (φ : S → E)
    (h : ∀ (g : G) s, φ (g • s) = E.ρ g (φ s)) : ofMulAction k G S ⟶ E :=
  Rep.ofHom ⟨Finsupp.linearCombination k φ ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap,
    fun g => by
      refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
      simp [h]⟩

/-- The linear extension sends a single term to the corresponding multiple of its image. -/
@[simp]
lemma ofMulActionHom_single (E : Rep k G) (φ : S → E) (h) (s : S) (r : k) :
    (ofMulActionHom E φ h).hom (.single s r) = r • φ s := by
  change Finsupp.linearCombination k φ _ = _
  simp

/-- Morphisms out of a permutation representation agree if they agree on basis vectors. -/
lemma ofMulAction_hom_ext {E : Rep k G} {f g : ofMulAction k G S ⟶ E}
    (h : ∀ s, f.hom (.single s 1) = g.hom (.single s 1)) : f = g := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring (h s)

variable (k) in
/-- The morphism of permutation representations induced by an equivariant map. -/
noncomputable def ofMulActionMap (f : S → S') (h : ∀ (g : G) s, f (g • s) = g • f s) :
    ofMulAction k G S ⟶ ofMulAction k G S' :=
  Rep.ofHom ⟨MonoidAlgebra.mapDomainLinearMap k k f, fun g => by
    refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp [h]⟩

private lemma ofMulActionMap_apply (f : S → S') (h : ∀ (g : G) s, f (g • s) = g • f s) (v : k[S]) :
    (ofMulActionMap k f h).hom v = MonoidAlgebra.mapDomainLinearMap k k f v := rfl

/-! ### Exactness on elements -/

/-- A short complex of representations is exact when it is exact on elements. -/
lemma exact_of_forall {S : ShortComplex (Rep k G)}
    (h : ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x) : S.Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful S (forget₂ (Rep k G) (ModuleCat k)),
    ShortComplex.moduleCat_exact_iff]
  exact h

/-! ### Products -/

/-- The product of two representations. -/
noncomputable abbrev prod (V W : Rep.{u} k G) : Rep.{u} k G := Rep.of (V.ρ.prod W.ρ)

/- The split short exact sequence `0 ⟶ V ⟶ V × W ⟶ W ⟶ 0`. -/
private noncomputable abbrev prodComplex (V W : Rep.{u} k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk (X₁ := V) (X₂ := prod V W) (X₃ := W)
    (Rep.ofHom ⟨LinearMap.inl k V W, fun g => by ext <;> simp⟩)
    (Rep.ofHom ⟨LinearMap.snd k V W, fun g => by ext <;> simp⟩) (by ext; rfl)

private lemma prodComplex_shortExact (V W : Rep.{u} k G) : (prodComplex V W).ShortExact where
  exact := exact_of_forall fun x hx => ⟨x.1, Prod.ext rfl (Eq.symm hx)⟩
  mono_f := (Rep.mono_iff_injective _).2 LinearMap.inl_injective
  epi_g := (Rep.epi_iff_surjective _).2 LinearMap.snd_surjective

/-- If both factors have projective dimension below `n`, so does their product. -/
lemma prod_hasProjectiveDimensionLT (V W : Rep.{u} k G) (n : ℕ) (hV : HasProjectiveDimensionLT V n)
    (hW : HasProjectiveDimensionLT W n) : HasProjectiveDimensionLT (prod V W) n :=
  (prodComplex_shortExact V W).hasProjectiveDimensionLT_X₂ n hV hW

/-- If `Extⁿ` into `I` vanishes for each factor, it vanishes for their product. -/
lemma ext_prod_subsingleton (V W I : Rep.{u} k G) (n : ℕ)
    (hV : Subsingleton (Abelian.Ext V I n)) (hW : Subsingleton (Abelian.Ext W I n)) :
    Subsingleton (Abelian.Ext (prod V W) I n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₂ (prodComplex_shortExact V W) I x
    (Subsingleton.elim (α := Abelian.Ext V I n) _ _)
  rw [← hy, Subsingleton.elim (α := Abelian.Ext W I n) y 0, Abelian.Ext.comp_zero]

/-! ### Telescopes over an increasing chain of subgroups -/

section Telescope

variable {Y : Type u} [MulAction G Y] (A : ℕ → Subgroup G)

/-- The disjoint union of the coset spaces of a sequence of subgroups. -/
abbrev Telescope : Type u := Σ n, G ⧸ A n

namespace Telescope

variable {A}

/-- The map `gAₙ ↦ gAₙ₊₁` for an increasing sequence of subgroups. -/
def shift (hA : Monotone A) (s : Telescope A) : Telescope A :=
  ⟨s.1 + 1, Subgroup.quotientMapOfLE (hA s.1.le_succ) s.2⟩

/-- The shift along an increasing sequence of subgroups is equivariant. -/
lemma shift_smul (hA : Monotone A) (g : G) (s : Telescope A) :
    shift hA (g • s) = g • shift hA s := by
  obtain ⟨n, s⟩ := s
  induction s using QuotientGroup.induction_on with
  | H s => rfl

/-- After `j` shifts along an increasing chain, `gAₙ` becomes the coset of `g` at `n + j`. -/
lemma iterate_shift (hA : Monotone A) (n j : ℕ) (g : G) :
    (shift hA)^[j] ⟨n, (g : G ⧸ A n)⟩ = ⟨n + j, (g : G ⧸ A (n + j))⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The map `gAₙ ↦ g • b`, when `b` is fixed by every `Aₙ`. -/
def proj (b : Y) (hb : ∀ n, ∀ g ∈ A n, g • b = b) (s : Telescope A) : Y :=
  Quotient.liftOn' s.2 (· • b) fun g h hgh => by
    have := hb _ _ (QuotientGroup.leftRel_apply.1 hgh)
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm

/-- Projection to the orbit of a point fixed by all the subgroups is equivariant. -/
lemma proj_smul (b : Y) (hb : ∀ n, ∀ g ∈ A n, g • b = b) (g : G) (s : Telescope A) :
    proj b hb (g • s) = g • proj b hb s := by
  obtain ⟨n, s⟩ := s
  induction s using QuotientGroup.induction_on with
  | H s => exact mul_smul _ _ _

/-- At the same level `n`, the cosets represented by `g` and `g'` agree if `g⁻¹ g' ∈ A n`. -/
lemma mk_eq_mk {N N' : ℕ} (h : N = N') {g g' : G} (hg : g⁻¹ * g' ∈ A N) :
    (⟨N, (g : G ⧸ A N)⟩ : Telescope A) = ⟨N', (g' : G ⧸ A N')⟩ := by
  subst h
  exact congrArg _ (QuotientGroup.eq.2 hg)

end Telescope

end Telescope

end Rep
