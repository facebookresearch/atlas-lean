/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Projection
import MathlibExt.AlgebraicGeometry.CoherentEuler.StalkMultiplicity

/-!
# Top intersections on the components of a closed support

The top difference discards contributions supported in lower dimension. On the remaining
components its weights are the lengths of the actual stalks, computed on affine opens by
`Internal.mult_eq_length_stalk`. Dévissage proves finiteness of the lengths together with
the formula, without requiring the ambient local rings to be Artinian.

`mix_support_components` uses the points whose closures have the prescribed dimension.
When the closed support bound is the entire space and all components have that dimension,
these are exactly their generic points. For the structure sheaf their multiplicities become
the lengths of the local rings, giving the formula of `mix_structureModule`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u v

namespace Internal

private lemma range_generic {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z] :
    Set.range i = closure {i (genericPoint Z)} := by
  refine le_antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
    ⟨genericPoint Z, rfl⟩) i.isClosedEmbedding.isClosed_range)
  rintro _ ⟨x, rfl⟩
  exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map i.continuous)

variable {X : Scheme.{u}} {K : Type u} [Field K] {f : X ⟶ Spec (.of K)}
    {ι : Type v} [Fintype ι] {d : ℕ} {L : Fin d → X.Modules} {T : Set X}
    {η : ι → X} {V : ι → X.Opens} (hη : ∀ i, η i ∈ V i)

private noncomputable def len (F : X.Modules) (i : ι) : ℕ∞ :=
  mult (⟨η i, hη i⟩ : V i) F

private noncomputable def weightedSum (a : ι → ℤ) (F : X.Modules) : ℤ :=
  ∑ i, ((len hη F i).toNat : ℤ) * a i

variable (a : ι → ℤ) (hv : ∀ i, IsAffineOpen (V i))

include hv in
private lemma count_add (S : ShortComplex X.Modules) (hs : S.ShortExact) (h₁ : IsCoh S.X₁)
    (h₁' : ∀ i, len hη S.X₁ i ≠ ⊤) (h₃' : ∀ i, len hη S.X₃ i ≠ ⊤) :
    weightedSum hη a S.X₂ = weightedSum hη a S.X₁ + weightedSum hη a S.X₃ := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : len hη S.X₂ i = len hη S.X₁ i + len hη S.X₃ i :=
    mult_add (hv i) _ hs h₁.isQC
  rw [e, ENat.toNat_add (h₁' i) (h₃' i), Nat.cast_add, add_mul]

variable (hinj : Function.Injective η)
    (hmin : ∀ i, ∀ w ∈ T, w ⤳ η i → w = η i)
    (hcomp : ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      Set.range i ⊆ T → ∀ j, i (genericPoint Z) = η j →
        mix f d L ((Scheme.Modules.pushforward i).obj (structureModule Z)) = a j)
    (hcover : ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      Set.range i ⊆ T → (d : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range i) →
        ∃ j, i (genericPoint Z) = η j)
    [IsProper f] (hL : ∀ i, IsLineBundle (L i))

include hv hinj hmin hcomp hcover hL in
private lemma integral_count (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (hi : Set.range i ⊆ T) :
    let F := (Scheme.Modules.pushforward i).obj (structureModule Z)
    (∀ j, len hη F j ≠ ⊤) ∧ mix f d L F = weightedSum hη a F := by
  classical
  let F := (Scheme.Modules.pushforward i).obj (structureModule Z)
  let y := i (genericPoint Z)
  have hc := i.isClosedEmbedding.isClosed_range
  have hs : SuppIn F (Set.range i) := suppIn_pushforward_structureModule i
  have hf : IsCoh F := isCoh_structureModule.pushforward i
  have hm (j : ι) : len hη F j = if y = η j then 1 else 0 := by
    split
    · next he =>
      exact mult_closure (hv j) _ i ((range_generic i).trans (by rw [show i _ = _ from he]))
    · next he =>
      refine mult_eq_zero (hv j) _ hf.isQC hc hs fun hy ↦ he ?_
      have h : η j ∈ closure {y} := (range_generic i).le hy
      exact hmin j _ (hi ⟨_, rfl⟩) (specializes_iff_mem_closure.mpr h)
  refine ⟨fun j ↦ by rw [hm]; split <;> simp, ?_⟩
  change mix f d L F = ∑ j, ((len hη F j).toNat : ℤ) * a j
  by_cases h : ∃ j, y = η j
  · obtain ⟨j, hj⟩ := h
    rw [hcomp Z i hi j hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [hm j, hj]
    · intro k _ hne
      simp [hm k, show y ≠ η k from fun e ↦ hne (hinj (e.symm.trans hj))]
  · have hdim : topologicalKrullDim (Set.range i) < d := lt_of_not_ge fun he ↦ h (hcover Z i hi he)
    rw [mix_eq_zero f d L hL hf hc hs hdim]
    exact (Finset.sum_eq_zero fun j _ ↦ by simp [hm j, not_exists.mp h j]).symm

include hv hinj hmin hcomp hcover hL in
private lemma components (ht : IsClosed T) {F : X.Modules} (hf : IsCoh F) (hs : SuppIn F T) :
    (∀ j, mult (⟨η j, hη j⟩ : V j) F ≠ ⊤) ∧
      mix f d L F = ∑ j, ((mult (⟨η j, hη j⟩ : V j) F).toNat : ℤ) * a j := by
  have := isSeparated_of_isProper f
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  let P (G : X.Modules) := (∀ j, len hη G j ≠ ⊤) ∧ mix f d L G = weightedSum hη a G
  refine coherent_devissage affInf_of_isSeparated T P (fun {G H} e h ↦ ?_)
    (fun S h h₁ h₂ h₃ _ e₁ e₃ ↦ ?_) (fun S h h₁ h₂ h₃ _ e₂ e₃ ↦ ?_)
    (fun Z i _ _ hi _ ↦ integral_count hη a hv hinj hmin hcomp hcover hL Z i hi)
    (fun G h ↦ ?_) ht hf hs
  · have he : len hη G = len hη H := funext fun _ ↦ mult_congr _ e
    exact ⟨he ▸ h.1, by rw [← mix_congr f d L e, h.2]; simp only [weightedSum, he]⟩
  · have hall (j : ι) : len hη S.X₂ j ≠ ⊤ := by
      have hh : len hη S.X₂ j = len hη S.X₁ j + len hη S.X₃ j := mult_add (hv j) _ h h₁.isQC
      rw [hh, ← ENat.natCast_toNat (e₁.1 j), ← ENat.natCast_toNat (e₃.1 j), ← Nat.cast_add]
      simp
    exact ⟨hall, by rw [mix_add f d L hL S h h₁ h₂ h₃, count_add hη a hv S h h₁ e₁.1 e₃.1,
      e₁.2, e₃.2]⟩
  · have hall (j : ι) : len hη S.X₁ j ≠ ⊤ := by
      have hh : len hη S.X₂ j = len hη S.X₁ j + len hη S.X₃ j := mult_add (hv j) _ h h₁.isQC
      intro he
      exact e₂.1 j (by rw [hh, he, top_add])
    refine ⟨hall, ?_⟩
    have hsum := mix_add f d L hL S h h₁ h₂ h₃
    rw [e₂.2, count_add hη a hv S h h₁ hall e₃.1, e₃.2] at hsum
    exact (add_right_cancel hsum).symm
  · have he (j : ι) : len hη G j = 0 :=
      mult_eq_zero (hv j) _ (IsQC.of_zero h) isClosed_empty
        (fun U _ ↦ subsingleton_of_isZero h U) (Set.notMem_empty _)
    exact ⟨fun j ↦ by simp [he], by simp [mix_of_isZero f d L h, weightedSum, he]⟩

-- A point of maximal possible dimension in the support has no proper generalization there.
private lemma eq_of_specializes {x y : X} (ht : IsClosed T) (hd : topologicalKrullDim T ≤ d)
    (hx : topologicalKrullDim (closure {x}) = d) (hy : y ∈ T) (h : y ⤳ x) : y = x := by
  have hyT : closure {y} ⊆ T := closure_minimal (Set.singleton_subset_iff.mpr hy) ht
  have hxy : closure {x} ⊆ closure {y} := specializes_iff_closure_subset.mp h
  by_contra he
  have hne : closure {x} ≠ closure {y} := fun e ↦
    he (h.antisymm (specializes_iff_closure_subset.mpr e.ge)).eq
  have hlt := isIrreducible_singleton.closure.topologicalKrullDim_add_one_le_of_isClosed_of_ne
    isClosed_closure hxy hne
  rw [hx] at hlt
  have hdim := (Topology.IsEmbedding.inclusion hyT).isInducing.topologicalKrullDim_le.trans hd
  exact (show (d : WithBot ℕ∞) < d + 1 by exact_mod_cast Nat.lt_succ_self d).not_ge
    (hlt.trans hdim)

private lemma finite_top_points [NoetherianSpace X] (ht : IsClosed T)
    (hd : topologicalKrullDim T ≤ d) :
    {x : X | x ∈ T ∧ topologicalKrullDim (closure {x}) = d}.Finite := by
  have : QuasiSober T := ht.isClosedEmbedding_subtypeVal.quasiSober
  have hfin := (genericPoints.finite (α := T) NoetherianSpace.finite_irreducibleComponents).image
    (Subtype.val : T → X)
  refine hfin.subset fun x hx ↦ ?_
  let y : T := ⟨x, hx.1⟩
  let C : irreducibleComponents T := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
  let z := genericPoints.ofComponent C
  have hzy : z.val ⤳ y := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  exact ⟨z.val, z.property, eq_of_specializes ht hd hx.2 z.val.property
    (hzy.map continuous_subtype_val)⟩

end Internal

open Internal

/-- **Top mixed difference on the support of a coherent sheaf.** Suppose `X` is proper over a
field, `F` is coherent and supported in a closed subset `T` of dimension at most `d`, and the
`d` sheaves `L j` are invertible. The points of `T` whose closures have dimension `d` form a
finite set. At these points the stalks of `F` have finite length over the respective local rings.
The mixed difference of `F` equals the sum of the mixed differences of the structure sheaves of
those reduced closures, using the restricted line bundles and weighting by the stalk lengths.
This generalizes `mix_structureModule` from the structure sheaf in pure dimension to arbitrary
coherent sheaves, with no purity hypothesis or supplied component data.

Source: [The Stacks Project authors, *The Stacks Project* (Lemma 33.45.2, Tag 0BEN, and
Definition 33.45.3, Tag 0BEP)][stacks-project]. The formula is formalized here using differences
and allows a closed upper bound for the support. -/
theorem mix_support_components {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [IsProper f] {d : ℕ} (L : Fin d → X.Modules) (hL : ∀ i, IsLineBundle (L i))
    {F : X.Modules} (hF : IsCoh F) {T : Set X} (ht : IsClosed T) (hs : SuppIn F T)
    (hd : topologicalKrullDim T ≤ d) :
    let S := {x : X | x ∈ T ∧ topologicalKrullDim (closure {x}) = d}
    S.Finite ∧ (∀ x ∈ S, Module.length (X.presheaf.stalk x) (F.presheaf.stalk x) ≠ ⊤) ∧
      mix f d L F = ∑ᶠ x : S,
        ((Module.length (X.presheaf.stalk x.val) (F.presheaf.stalk x.val)).toNat : ℤ) *
          mix (ptClosureι x.val ≫ f) d (fun j ↦ (Scheme.Modules.pullback (ptClosureι x.val)).obj
            (L j)) (structureModule (ptClosure x.val)) := by
  classical
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  have : AlgebraicGeometry.IsNoetherian X := {}
  let S := {x : X | x ∈ T ∧ topologicalKrullDim (closure {x}) = d}
  have hS : S.Finite := finite_top_points ht hd
  let := hS.fintype
  let a (x : S) := mix (ptClosureι x.val ≫ f) d
    (fun j ↦ (Scheme.Modules.pullback (ptClosureι x.val)).obj (L j))
    (structureModule (ptClosure x.val))
  have hV (x : S) : ∃ V : X.Opens, IsAffineOpen V ∧ x.val ∈ V := by
    obtain ⟨_, ⟨V, hv, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x.val) isOpen_univ
    exact ⟨V, hv, hx⟩
  choose V hv hη using hV
  have hmin (x : S) (y : X) (hy : y ∈ T) (h : y ⤳ x.val) :=
    eq_of_specializes ht hd x.property.2 hy h
  have hcomp (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (_ : Set.range i ⊆ T) (x : S) (hx : i (genericPoint Z) = x.val) :
      mix f d L ((Scheme.Modules.pushforward i).obj (structureModule Z)) = a x := by
    have he : Set.range i = Set.range (ptClosureι x.val) := by
      rw [range_generic i, hx, range_ptClosureι]
    exact (mix_congr f d L (pushIso i _ he)).trans
      (mix_pushforward _ _ f d L hL isQC_structureModule).symm
  have hcover (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (hi : Set.range i ⊆ T) (hle : (d : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range i)) :
      ∃ x : S, i (genericPoint Z) = x.val := by
    refine ⟨⟨_, hi ⟨genericPoint Z, rfl⟩, ?_⟩, rfl⟩
    rw [← range_generic i]
    exact le_antisymm ((Topology.IsEmbedding.inclusion hi).isInducing.topologicalKrullDim_le.trans
      hd) hle
  obtain ⟨hfin, he⟩ := components hη a hv Subtype.val_injective hmin hcomp hcover hL ht hF hs
  have hlen (x : S) := mult_eq_length_stalk hF.isQC (hv x) (⟨x.val, hη x⟩ : V x)
  refine ⟨hS, fun x hx ↦ (hlen ⟨x, hx⟩) ▸ hfin ⟨x, hx⟩, ?_⟩
  rw [finsum_eq_sum_of_fintype, he]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (fun b : ℕ∞ ↦ (b.toNat : ℤ) * a x) (hlen x)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
