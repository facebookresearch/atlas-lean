/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Spatiotemporal
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Closure

/-!
# The ultrafilter lift of a topological temporal model

For a topological temporal model `M` with spatial universe `X`, relate two ultrafilters `x`, `y`
on `X` when `interior A ∈ x` implies `A ∈ y` for every `A ⊆ X`. The ultrafilter lift of `M` keeps
the time flow of `M`, takes the ultrafilters on `X` as spatial points with the topology whose open
sets are the sets closed upward under this relation, and lets a spatial variable denote, at each
time, the ultrafilters containing its extension in `M`. For every term built from spatial
variables by complement, intersection, interior and next (the terms of the sublanguage
`Fragment.nextTerms`), an ultrafilter lies in the extension of the term in the lift exactly when
the extension of the term in `M` belongs to it.

## Main definitions and statements

* `ultrafilterInteriorRel`: the relation `x R y` on ultrafilters.
* `ultrafilterLiftTopology`: the topology of `R`-upward-closed sets of ultrafilters. It is used
  as a local instance in this file only.
* `Model.ultrafilterLift`: the ultrafilter lift of a model.
* `Model.mem_ultrafilterLift_region_iff`: the lift preserves term membership on the next-time
  term fragment.

## References

* D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining Spatial and
  Temporal Logics: Expressiveness vs. Complexity", *Journal of Artificial Intelligence Research*
  23 (2005), <https://doi.org/10.1613/jair.1537>, Appendix B, equation (12) and its next-time
  case in the proof of Lemma B.1(ii), pp. 200–201 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Modal.Spatiotemporal

universe u v w

variable {Atom : Type u} {Time : Type v} {X : Type w} [TopologicalSpace X]

/-- The relation on ultrafilters on a topological space `X` used by the ultrafilter lift:
`ultrafilterInteriorRel x y` holds when `interior A ∈ x` implies `A ∈ y` for every `A ⊆ X`. -/
def ultrafilterInteriorRel (x y : Ultrafilter X) : Prop :=
  ∀ A : Set X, interior A ∈ x → A ∈ y

/-- The relation `ultrafilterInteriorRel` is reflexive. -/
theorem ultrafilterInteriorRel_refl (x : Ultrafilter X) : ultrafilterInteriorRel x x :=
  fun _ hA => Ultrafilter.mem_coe.1
    (Filter.mem_of_superset (Ultrafilter.mem_coe.2 hA) interior_subset)

/-- The relation `ultrafilterInteriorRel` is transitive. -/
theorem ultrafilterInteriorRel_trans {x y z : Ultrafilter X} (hxy : ultrafilterInteriorRel x y)
    (hyz : ultrafilterInteriorRel y z) : ultrafilterInteriorRel x z :=
  fun A hA => hyz A (hxy (interior A) (by rwa [interior_interior]))

variable (X) in
/-- The topology on the ultrafilters on `X` whose open sets are the sets closed upward under
`ultrafilterInteriorRel`. -/
@[instance_reducible]
def ultrafilterLiftTopology : TopologicalSpace (Ultrafilter X) where
  IsOpen S := ∀ x ∈ S, ∀ y, ultrafilterInteriorRel x y → y ∈ S
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter S T hS hT x hx y hxy := Set.mem_inter (hS x hx.1 y hxy) (hT x hx.2 y hxy)
  isOpen_sUnion F hF x hx y hxy := by
    obtain ⟨S, hSF, hxS⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_sUnion.2 ⟨S, hSF, hF S hSF x hxS y hxy⟩

attribute [local instance] ultrafilterLiftTopology

/-- In the topology `ultrafilterLiftTopology`, an ultrafilter lies in the interior of a set `S`
exactly when every ultrafilter related to it by `ultrafilterInteriorRel` lies in `S`. -/
theorem mem_interior_ultrafilterLift {S : Set (Ultrafilter X)} {x : Ultrafilter X} :
    x ∈ interior S ↔ ∀ y, ultrafilterInteriorRel x y → y ∈ S := by
  constructor
  · intro hx y hxy
    obtain ⟨t, hts, hto, hxt⟩ := mem_interior.1 hx
    exact hts (hto x hxt y hxy)
  · intro h
    refine mem_interior.2 ⟨{z | ∀ y, ultrafilterInteriorRel z y → y ∈ S},
      fun z hz => hz z (ultrafilterInteriorRel_refl z), ?_, h⟩
    intro z hz y hzy
    change ∀ y', ultrafilterInteriorRel y y' → y' ∈ S
    exact fun y' hyy' => hz y' (ultrafilterInteriorRel_trans hzy hyy')

/-- The sets `B` with `interior B ∈ x`, as a filter. -/
private def interiorFilter (x : Ultrafilter X) : Filter X where
  sets := {B | interior B ∈ x}
  univ_sets := by
    change interior Set.univ ∈ x
    rw [interior_univ]
    exact Ultrafilter.mem_coe.1 Filter.univ_mem
  sets_of_superset := fun {B C} hB hBC =>
    Ultrafilter.mem_coe.1
      (Filter.mem_of_superset (Ultrafilter.mem_coe.2 (hB : interior B ∈ x)) (interior_mono hBC))
  inter_sets := fun {B C} hB hC => by
    change interior (B ∩ C) ∈ x
    rw [interior_inter]
    exact Ultrafilter.mem_coe.1 (Filter.inter_mem (Ultrafilter.mem_coe.2 (hB : interior B ∈ x))
      (Ultrafilter.mem_coe.2 (hC : interior C ∈ x)))

/-- A set `A` belongs to every ultrafilter related to `x` by `ultrafilterInteriorRel` exactly
when `interior A ∈ x`. -/
theorem forall_ultrafilterInteriorRel_mem_iff (x : Ultrafilter X) (A : Set X) :
    (∀ y, ultrafilterInteriorRel x y → A ∈ y) ↔ interior A ∈ x := by
  refine ⟨fun h => ?_, fun hA y hxy => hxy A hA⟩
  by_contra hA
  have hne : (interiorFilter x ⊓ Filter.principal Aᶜ).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro B hB
    by_contra hBA
    rw [Set.not_nonempty_iff_eq_empty] at hBA
    have hsub : B ⊆ A := fun p hp => by
      by_contra hpA
      have hp' : p ∈ B ∩ Aᶜ := Set.mem_inter hp hpA
      rw [hBA] at hp'
      exact (Set.mem_empty_iff_false p).1 hp'
    exact hA (Ultrafilter.mem_coe.1
      (Filter.mem_of_superset (Ultrafilter.mem_coe.2 (hB : interior B ∈ x)) (interior_mono hsub)))
  have := hne
  obtain ⟨y, hy⟩ := Ultrafilter.exists_le (interiorFilter x ⊓ Filter.principal Aᶜ)
  have hrel : ultrafilterInteriorRel x y := fun B hB =>
    Ultrafilter.mem_coe.1 (hy (Filter.mem_inf_of_left (hB : B ∈ interiorFilter x)))
  have hAc : Aᶜ ∈ y :=
    Ultrafilter.mem_coe.1 (hy (Filter.mem_inf_of_right (Filter.mem_principal_self Aᶜ)))
  exact Ultrafilter.compl_mem_iff_notMem.1 hAc (h y hrel)

namespace Model

/-- **Ultrafilter lift of a topological temporal model.** For a model `M` with spatial universe
`X`, the lift has the same time flow, the ultrafilters on `X` as spatial points with the topology
`ultrafilterLiftTopology` of `ultrafilterInteriorRel`-upward-closed sets, and at each time `w`
gives the spatial variable `p` the extension `{x | M.valuation p w ∈ x}`. -/
def ultrafilterLift (M : Model Atom Time X) : Model Atom Time (Ultrafilter X) where
  flow := M.flow
  nonemptySpace := M.nonemptySpace.map fun p => (pure p : Ultrafilter X)
  valuation p w := {x | M.valuation p w ∈ x}

private theorem mem_ultrafilterLift_region_iff_aux (M : Model Atom Time X) :
    ∀ τ : Term Atom, τ.InFragment .nextTerms → ∀ (w : Time) (x : Ultrafilter X),
      (x ∈ M.ultrafilterLift.region τ w ↔ M.region τ w ∈ x) := by
  intro τ
  induction τ with
  | atom _ => intro _ w x; exact Iff.rfl
  | compl τ ih =>
    intro hτ w x
    change x ∈ (M.ultrafilterLift.region τ w)ᶜ ↔ (M.region τ w)ᶜ ∈ x
    rw [Set.mem_compl_iff, ih hτ w x, Ultrafilter.compl_mem_iff_notMem]
  | inter τ σ ihτ ihσ =>
    intro hτσ w x
    obtain ⟨hτ, hσ⟩ := hτσ
    change x ∈ M.ultrafilterLift.region τ w ∩ M.ultrafilterLift.region σ w ↔
      M.region τ w ∩ M.region σ w ∈ x
    rw [Set.mem_inter_iff, ihτ hτ w x, ihσ hσ w x]
    exact ⟨fun h => Ultrafilter.mem_coe.1
        (Filter.inter_mem (Ultrafilter.mem_coe.2 h.1) (Ultrafilter.mem_coe.2 h.2)),
      fun h => ⟨Ultrafilter.mem_coe.1
          (Filter.mem_of_superset (Ultrafilter.mem_coe.2 h) Set.inter_subset_left),
        Ultrafilter.mem_coe.1
          (Filter.mem_of_superset (Ultrafilter.mem_coe.2 h) Set.inter_subset_right)⟩⟩
  | interior τ ih =>
    intro hτ w x
    change x ∈ _root_.interior (M.ultrafilterLift.region τ w) ↔
      _root_.interior (M.region τ w) ∈ x
    rw [mem_interior_ultrafilterLift]
    simp only [ih hτ w]
    exact forall_ultrafilterInteriorRel_mem_iff x (M.region τ w)
  | unary op τ ih =>
    intro hτ w x
    obtain ⟨hop, hτ⟩ := hτ
    rcases hop with h | rfl
    · cases h
    · change (∃ s, M.flow.Adjacent w s ∧ x ∈ M.ultrafilterLift.region τ s) ↔
        {y | ∃ s, M.flow.Adjacent w s ∧ y ∈ M.region τ s} ∈ x
      by_cases hs : ∃ s, M.flow.Adjacent w s
      · obtain ⟨s₀, hs₀⟩ := hs
        have hset : {y | ∃ s, M.flow.Adjacent w s ∧ y ∈ M.region τ s} = M.region τ s₀ := by
          ext p
          constructor
          · rintro ⟨s, hs, hp⟩
            rwa [Flow.Adjacent.right_unique hs₀ hs]
          · intro hp
            exact ⟨s₀, hs₀, hp⟩
        rw [hset, ← ih hτ s₀ x]
        constructor
        · rintro ⟨s, hs, hx⟩
          rwa [Flow.Adjacent.right_unique hs₀ hs]
        · intro hx
          exact ⟨s₀, hs₀, hx⟩
      · have hempty : {y | ∃ s, M.flow.Adjacent w s ∧ y ∈ M.region τ s} = ∅ := by
          ext p
          constructor
          · rintro ⟨s, hs', -⟩
            exact absurd ⟨s, hs'⟩ hs
          · intro hp
            exact ((Set.mem_empty_iff_false p).1 hp).elim
        rw [hempty]
        constructor
        · rintro ⟨s, hs', -⟩
          exact absurd ⟨s, hs'⟩ hs
        · intro h
          obtain ⟨p, hp⟩ := Ultrafilter.nonempty_of_mem h
          exact ((Set.mem_empty_iff_false p).1 hp).elim
  | binary _ _ _ _ _ =>
    intro hτ w x
    obtain ⟨h, -⟩ := hτ
    cases h

/-- **The ultrafilter lift preserves next-time term membership.** Let `M` be a topological
temporal model (on a nonempty strict linear order of times, with a nonempty spatial universe `X`)
and let `τ` be a term built from spatial variables by complement, intersection, interior and next
(`τ.InFragment .nextTerms`). Then for every time `w` and every ultrafilter `x` on `X`, `x` lies in
the extension of `τ` at `w` in the ultrafilter lift `M.ultrafilterLift` exactly when the
extension of `τ` at `w` in `M` belongs to `x`.

Here the lift has the same time flow, the ultrafilters on `X` as points, related by
`ultrafilterInteriorRel` (`interior A ∈ x` implies `A ∈ y`), the topology of upward-closed sets
of this relation, and the variable extensions `{x | M.valuation p w ∈ x}`.

Source: D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining
Spatial and Temporal Logics: Expressiveness vs. Complexity", *Journal of Artificial Intelligence
Research* 23 (2005), <https://doi.org/10.1613/jair.1537>, Appendix B, equation (12) and its
next-time case in the proof of Lemma B.1(ii), pp. 200–201 (not read; unverified). -/
theorem mem_ultrafilterLift_region_iff (M : Model Atom Time X) {τ : Term Atom}
    (hτ : τ.InFragment .nextTerms) (w : Time) (x : Ultrafilter X) :
    x ∈ M.ultrafilterLift.region τ w ↔ M.region τ w ∈ x :=
  mem_ultrafilterLift_region_iff_aux M τ hτ w x

end Model

end Cslib.Modal.Spatiotemporal
