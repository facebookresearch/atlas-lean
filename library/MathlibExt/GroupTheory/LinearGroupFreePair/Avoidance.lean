/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Avoiding finitely many linear conditions

Suppose left translations of a group act linearly on the values of a map
into a finite-dimensional vector space. On some finite-index subgroup,
if finitely many subspaces cover the image, one of them contains the image.
We split the group into finitely many pieces with this property and
translate a point on just one maximal piece to the identity.
-/

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable (K : Type) {V G : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Every finite subspace cover of the values on `s` has a member
containing all those values. -/
@[expose] public def IndecomposableOn (f : G → V) (s : Set G) : Prop :=
  ∀ {ι : Type} [Finite ι] (U : ι → Submodule K V),
    (∀ x ∈ s, ∃ i, f x ∈ U i) → ∃ i, ∀ x ∈ s, f x ∈ U i

variable {K} {f : G → V} {s : Set G}

/-- A linear map preserves indecomposability of the image on a set. -/
public theorem IndecomposableOn.comp {W : Type} [AddCommGroup W] [Module K W]
    (h : IndecomposableOn K f s) (L : V →ₗ[K] W) :
    IndecomposableOn K (fun x ↦ L (f x)) s := by
  intro ι _ U
  exact h (fun i ↦ (U i).comap L)

private theorem decompose [FiniteDimensional K V] (f : G → V) (X : Submodule K V) :
    ∃ C : Set (Submodule K V), C.Finite ∧
      (∀ U ∈ C, IndecomposableOn K f {x | f x ∈ U}) ∧
      ∀ x, f x ∈ X → ∃ U ∈ C, f x ∈ U := by
  induction X using WellFoundedLT.induction with
  | ind X ih =>
    by_cases h : IndecomposableOn K f {x | f x ∈ X}
    · exact ⟨{X}, Set.finite_singleton _, by simpa, fun _ hx ↦ ⟨X, rfl, hx⟩⟩
    unfold IndecomposableOn at h
    simp only [not_forall] at h
    obtain ⟨ι, hi, U, hcov, hbad⟩ := h
    have hlt (i : ι) : X ⊓ U i < X := by
      refine lt_of_le_not_ge inf_le_left fun hle ↦ ?_
      exact hbad ⟨i, fun _ hx ↦ (hle hx).2⟩
    choose C hf hc hx using fun i ↦ ih _ (hlt i)
    refine ⟨⋃ i, C i, Set.finite_iUnion hf, ?_, fun x h ↦ ?_⟩
    · intro Y hY
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hY
      exact hc i Y hi
    · obtain ⟨i, hi⟩ := hcov x h
      obtain ⟨Y, hY, hy⟩ := hx i x ⟨h, hi⟩
      exact ⟨Y, Set.mem_iUnion.mpr ⟨i, hY⟩, hy⟩

variable [Group G] {τ : G → Module.End K V}

private def shift (g : G) (s : Set G) := {x | g * x ∈ s}

private theorem shift_indec (ht : ∀ g x, f (g * x) = τ g (f x))
    (hs : IndecomposableOn K f s) (g : G) :
    IndecomposableOn K f (shift g s) := by
  intro ι _ U h
  obtain ⟨i, hi⟩ := hs (fun i ↦ (U i).comap (τ g⁻¹)) (by
    intro x hx
    simpa only [Submodule.mem_comap, ← ht] using
      h (g⁻¹ * x) (by simpa [shift]))
  refine ⟨i, fun x hx ↦ ?_⟩
  simpa only [Submodule.mem_comap, ← ht, inv_mul_cancel_left] using hi (g * x) hx

private theorem component [FiniteDimensional K V]
    (ht : ∀ g x, f (g * x) = τ g (f x)) :
    ∃ s : Set G, IndecomposableOn K f s ∧ (Set.range fun g ↦ shift g s).Finite ∧
      ∃ a ∈ s, ∀ g, g * a ∈ s → shift g s = s := by
  obtain ⟨C, hf, hc, hcov⟩ := decompose f (⊤ : Submodule K V)
  have : Finite C := hf.to_subtype
  let P := fun U : Submodule K V ↦ {x | f x ∈ U}
  obtain ⟨Y, hY, -⟩ := hcov 1 Submodule.mem_top
  obtain ⟨X, hX, hm⟩ := hf.exists_maximalFor P C ⟨Y, hY⟩
  have hs : IndecomposableOn K f (P X) := hc X hX
  have cover (t : Set G) (ht : IndecomposableOn K f t) : ∃ U ∈ C, t ⊆ P U := by
    obtain ⟨U, hu⟩ := ht (fun U : C ↦ U.val) (by
      intro x _
      obtain ⟨Z, hz, hx⟩ := hcov x Submodule.mem_top
      exact ⟨⟨Z, hz⟩, hx⟩)
    exact ⟨U, U.property, fun x hx ↦ hu x hx⟩
  have translates (g : G) : ∃ U ∈ C, shift g (P X) = P U := by
    obtain ⟨U, hu, hlu⟩ := cover _ (shift_indec ht hs g)
    obtain ⟨W, hw, hlw⟩ := cover _ (shift_indec ht (hc U hu) g⁻¹)
    have hxw : P X ⊆ P W := by
      intro x hx
      apply hlw
      change g⁻¹ * x ∈ P U
      apply hlu
      simpa [shift]
    refine ⟨U, hu, Set.Subset.antisymm hlu ?_⟩
    intro x hx
    apply hm hw hxw
    apply hlw
    simpa [shift]
  refine ⟨P X, hs, (hf.image P).subset ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨U, hu, he⟩ := translates g
    exact ⟨U, hu, he.symm⟩
  let D := {U ∈ C | P U ≠ P X}
  have : Finite D := (hf.subset (show D ⊆ C from fun _ h ↦ h.1)).to_subtype
  by_contra! hn
  obtain ⟨U, hu⟩ := hs (fun U : D ↦ U.val) (by
    intro a ha
    obtain ⟨g, hg, he⟩ := hn a ha
    obtain ⟨U, hu, heq⟩ := translates g
    exact ⟨⟨U, hu, heq ▸ he⟩, show a ∈ P U from heq ▸ (show a ∈ shift g (P X) from hg)⟩)
  have hxu : P X ⊆ P U := fun x hx ↦ hu x hx
  exact U.property.2 (Set.Subset.antisymm (hm U.property.1 hxu) hxu)

/-- If left translations of `G` on the values of `f` are given by linear maps
on a finite-dimensional space, some finite-index subgroup has image
indecomposable under finite subspace covers. -/
public theorem exists_indecomposable [FiniteDimensional K V]
    (ht : ∀ g x, f (g * x) = τ g (f x)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IndecomposableOn K (fun x : H ↦ f x) Set.univ := by
  obtain ⟨s, hs, hf, a, ha, he⟩ := component ht
  have stable (g : G) (hg : a * g ∈ s) (x : G) : a * (g * x) ∈ s ↔ a * x ∈ s := by
    have h := he (a * g * a⁻¹) (by simpa)
    simpa [shift, mul_assoc] using Set.ext_iff.mp h (a * x)
  let H : Subgroup G :=
    { carrier := shift a s
      one_mem' := by simpa [shift]
      mul_mem' := fun {x y} hx hy ↦ (stable x hx y).mpr hy
      inv_mem' := fun {x} hx ↦ (stable x hx x⁻¹).mp (by simpa) }
  refine ⟨H, ?_, ?_⟩
  · have := hf.to_subtype
    let q : G ⧸ H → Set.range (fun g ↦ shift g s) :=
      fun x ↦ ⟨_, a * x.out⁻¹, rfl⟩
    have : Finite (G ⧸ H) := Finite.of_injective q (by
      intro x y h
      have heq : shift (a * x.out⁻¹) s = shift (a * y.out⁻¹) s := congrArg Subtype.val h
      have hmem : y.out ∈ shift (a * x.out⁻¹) s := by rw [heq]; simpa [shift]
      refine x.out_eq.symm.trans ((QuotientGroup.eq.mpr ?_).trans y.out_eq)
      change a * (x.out⁻¹ * y.out) ∈ s
      rwa [← mul_assoc])
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro ι _ U h
    obtain ⟨i, hi⟩ := shift_indec ht hs a U (fun x hx ↦ h ⟨x, hx⟩ trivial)
    exact ⟨i, fun x _ ↦ hi x x.property⟩

end MathlibExt.GroupTheory.LinearGroupFreePair
