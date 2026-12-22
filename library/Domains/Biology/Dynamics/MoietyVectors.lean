/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Setoid.Basic

/-! # Moiety vectors from an atom transition network -/

@[expose] public noncomputable section

namespace WantedExt.Biology.MoietyVectorsWanted

/-- Metabolite atoms and element-preserving atom mappings for internal reactions.
Each substrate atom has one specified product atom under each reaction's mapping. -/
structure AtomMappingNetwork (m n : ℕ) (Atom Element : Type*) where
  metabolite : Atom → Fin m
  element : Atom → Element
  substrate : Fin n → Set Atom
  product : Fin n → Set Atom
  atomMapping : ∀ r, {a // a ∈ substrate r} → {a // a ∈ product r}
  preservesElement : ∀ r a, element (atomMapping r a).val = element a.val

/-- The directed graph with metabolite atoms as vertices and substrate-to-product
atom transitions of internal reactions as edges. -/
@[instance_reducible]
def atomTransitionNetwork {m n : ℕ} {Atom Element : Type*}
    (N : AtomMappingNetwork m n Atom Element) : Quiver Atom where
  Hom a b := PLift (∃ r, ∃ ha : a ∈ N.substrate r, (N.atomMapping r ⟨a, ha⟩).val = b)

/-- Maximal connected components after ignoring the directions of atom transitions. -/
abbrev Component {m n : ℕ} {Atom Element : Type*}
    (N : AtomMappingNetwork m n Atom Element) :=
  @Quiver.WeaklyConnectedComponent Atom (atomTransitionNetwork N)

/-- The natural-valued vector counting a component's atoms in each metabolite. -/
def atomConservationVector {m n : ℕ} {Atom Element : Type*} [Fintype Atom]
    (N : AtomMappingNetwork m n Atom Element) (C : Component N) : Fin m → ℕ := by
  classical
  letI := atomTransitionNetwork N
  exact fun i => (Finset.univ.filter fun a =>
    Quiver.WeaklyConnectedComponent.mk a = C ∧ N.metabolite a = i).card

/-- Components are isomorphic in the moiety sense exactly when their atom
conservation vectors are equal. -/
def componentIsomorphism {m n : ℕ} {Atom Element : Type*} [Fintype Atom]
    (N : AtomMappingNetwork m n Atom Element) : Setoid (Component N) :=
  Setoid.ker (atomConservationVector N)

/-- A conserved moiety is an equivalence class of components with the same atom
conservation vector. -/
def ConservedMoiety {m n : ℕ} {Atom Element : Type*} [Fintype Atom]
    (N : AtomMappingNetwork m n Atom Element) :=
  Quotient (componentIsomorphism N)

/-- The moiety vector of a conserved moiety is the common atom conservation vector
of every component in its class. The vector's entry at a metabolite counts the
component's atoms belonging to that metabolite. Components are maximal connected
components of the atom transition graph with directions ignored, and their
isomorphism relation is equality of atom conservation vectors.

The network has finitely many atoms, metabolites and internal reactions. Each atom
belongs to exactly one metabolite, and each reaction maps each of its substrate
atoms to a single product atom of the same element.

Source: H. S. Haraldsdóttir and R. M. T. Fleming, "Identification of conserved moieties
in metabolic networks by graph theoretical analysis of atom transition networks",
PLOS Computational Biology 12 (2016), e1004999, Theoretical Framework,
"Atom transition networks" and "Moiety vectors", Eqs. (2)–(3); Results,
"Identification of conserved moieties in the dopamine synthesis pathway"; Methods,
"Identification of conserved moieties", Eq. (12).
https://doi.org/10.1371/journal.pcbi.1004999 -/
def moietyVector {m n : ℕ} {Atom Element : Type*} [Fintype Atom]
    (N : AtomMappingNetwork m n Atom Element) :
    {l : ConservedMoiety N → Fin m → ℕ //
      ∀ (K : ConservedMoiety N) (C : Component N),
        Quotient.mk (componentIsomorphism N) C = K → l K = atomConservationVector N C} := by
  refine ⟨Setoid.kerLift (atomConservationVector N), ?_⟩
  rintro _ C rfl
  rfl

end WantedExt.Biology.MoietyVectorsWanted
