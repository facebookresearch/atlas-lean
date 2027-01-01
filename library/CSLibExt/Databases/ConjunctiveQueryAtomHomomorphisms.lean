/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.ConjunctiveQueryCores

/-!
# Homomorphisms between sets of atoms with constants

This file adds, for the conjunctive queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants`, the homomorphism notion between arbitrary sets
of atoms with distinguished tuples, and reads the existing query homomorphisms and isomorphisms
through it. It changes none of the existing definitions.

Atoms are pairs `(R, w̄)` of a relation name and a list of terms, where each term is a variable or
a constant (`WithConstants.Term`). For sets `S` and `S'` of atoms, finite or infinite, and term
tuples `ū` and `v̄`, a homomorphism from `(S, ū)` to `(S', v̄)` is a map on terms that fixes every
constant, sends every atom `R(w̄)` of `S` to the atom `R(h(w̄))` of `S'`, and sends `ū` to `v̄`.
Such a map is `Term.subst h` for a map `h` from variables to terms.

## Main definitions

* `AtomHom S ū S' v̄ h`: `Term.subst h` is a homomorphism from `(S, ū)` to `(S', v̄)`.
* `HasAtomHom S ū S' v̄`: some homomorphism goes from `(S, ū)` to `(S', v̄)`, written
  `(S, ū) → (S', v̄)`.

## Main results

* `hom_iff_atomHom`, `exists_hom_iff_hasAtomHom`: a homomorphism `Hom Q' Q h` between queries is
  exactly a homomorphism from `(A_{Q'}, x̄')` to `(A_Q, x̄)`, where `A_Q` is the set of body atoms
  of `Q` and `x̄` its head; so `(Q', x̄') → (Q, x̄)` is `HasAtomHom` on these sets.
* `iso_iff_exists_equiv`: `Q₁` and `Q₂` are isomorphic (`Iso`) exactly when some bijection
  between their variables, extended by the identity on constants, is a homomorphism from
  `(A_{Q₁}, x̄₁)` to `(A_{Q₂}, x̄₂)` whose inverse is a homomorphism from `(A_{Q₂}, x̄₂)` to
  `(A_{Q₁}, x̄₁)`.

Containment and equivalence of queries with constants are `Contained` and `Equivalent`;
`contained_iff_answers_subset` reads containment as `Q(D) ⊆ Q'(D)` on every database `D`.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022, Chapter 15 (containment, equivalence and the
  notation `(q', x̄') → (q, x̄)`) and Chapter 16 (isomorphic conjunctive queries, before
  Proposition 16.7).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Homomorphism between sets of atoms.** For sets `S` and `S'` of atoms `(R, w̄)` over
constants and variables, finite or infinite, and term tuples `u` and `v`, the map `Term.subst h`
(the variable `x` goes to `h x`, every constant is fixed) is a homomorphism from `(S, u)` to
`(S', v)`: it sends every atom `(R, w̄)` of `S` to the atom `(R, h(w̄))` of `S'`, and `u` to `v`.
Only the values of `h` at the variables occurring in `S` and `u` matter. -/
def AtomHom (S : Set (ℕ × List Term)) (u : List Term) (S' : Set (ℕ × List Term))
    (v : List Term) (h : ℕ → Term) : Prop :=
  (∀ a ∈ S, (a.1, a.2.map (Term.subst h)) ∈ S') ∧ u.map (Term.subst h) = v

/-- `(S, u) → (S', v)`: some map on terms that fixes every constant is a homomorphism from
`(S, u)` to `(S', v)` (`AtomHom`). -/
def HasAtomHom (S : Set (ℕ × List Term)) (u : List Term) (S' : Set (ℕ × List Term))
    (v : List Term) : Prop :=
  ∃ h : ℕ → Term, AtomHom S u S' v h

/-- **Query homomorphisms are homomorphisms of atom sets.** For conjunctive queries with
constants `Q'` and `Q`, `Hom Q' Q h` holds exactly when `Term.subst h` is a homomorphism from
`(A_{Q'}, x̄')` to `(A_Q, x̄)`, where `A_{Q'}` and `A_Q` are the sets of body atoms and `x̄'` and
`x̄` the heads. -/
theorem hom_iff_atomHom (Q' Q : Query) (h : ℕ → Term) :
    Hom Q' Q h ↔ AtomHom (↑Q'.atoms) Q'.head (↑Q.atoms) Q.head h := by
  simp [Hom, AtomHom, Query.atoms, and_comm]

/-- `(Q', x̄') → (Q, x̄)`: some homomorphism maps `Q'` to `Q` exactly when
`(A_{Q'}, x̄') → (A_Q, x̄)`, for the sets of body atoms `A_{Q'}` and `A_Q` and the heads `x̄'`
and `x̄`. -/
theorem exists_hom_iff_hasAtomHom (Q' Q : Query) :
    (∃ h, Hom Q' Q h) ↔ HasAtomHom (↑Q'.atoms) Q'.head (↑Q.atoms) Q.head := by
  simp only [HasAtomHom, hom_iff_atomHom]

/-- A homomorphism sends a variable occurring in its source query to terms occurring in its
target query: if `h v` is the variable `w`, then `w` occurs in the target. -/
private theorem hasVar_of_hom {Q₁ Q₂ : Query} {h : ℕ → Term} (hh : Hom Q₁ Q₂ h) {v w : ℕ}
    (hv : Q₁.HasVar v) (hw : h v = .var w) : Q₂.HasVar w := by
  rcases hv with hv | ⟨a, ha, hv⟩
  · left
    rw [← hh.1]
    exact List.mem_map.mpr ⟨.var v, hv, hw⟩
  · right
    exact ⟨_, hh.2 a ha, List.mem_map.mpr ⟨.var v, hv, hw⟩⟩

/-- **Isomorphism is a bijection of variables.** Conjunctive queries with constants `Q₁` and
`Q₂` are isomorphic (`Iso`) exactly when some bijection `e` between the variables occurring in
`Q₁` and those occurring in `Q₂`, extended by the identity on constants, is a homomorphism from
`(A_{Q₁}, x̄₁)` to `(A_{Q₂}, x̄₂)` whose inverse is a homomorphism from `(A_{Q₂}, x̄₂)` to
`(A_{Q₁}, x̄₁)`. Here `A_{Q₁}` and `A_{Q₂}` are the sets of body atoms and `x̄₁` and `x̄₂` the
heads, and the extensions are maps `h` and `g` from variables to terms that send each variable of
`Q₁` to the variable `e v` and each variable of `Q₂` to the variable `e⁻¹ w`. -/
theorem iso_iff_exists_equiv (Q₁ Q₂ : Query) :
    Iso Q₁ Q₂ ↔ ∃ e : {v // Q₁.HasVar v} ≃ {w // Q₂.HasVar w}, ∃ h g : ℕ → Term,
      (∀ v (hv : Q₁.HasVar v), h v = .var (e ⟨v, hv⟩)) ∧
      (∀ w (hw : Q₂.HasVar w), g w = .var (e.symm ⟨w, hw⟩)) ∧
      AtomHom (↑Q₁.atoms) Q₁.head (↑Q₂.atoms) Q₂.head h ∧
      AtomHom (↑Q₂.atoms) Q₂.head (↑Q₁.atoms) Q₁.head g := by
  constructor
  · rintro ⟨h, g, hh, hg, hhg, hgh⟩
    choose f hf using hhg
    choose f' hf' using hgh
    let e : {v // Q₁.HasVar v} ≃ {w // Q₂.HasVar w} :=
      { toFun := fun v => ⟨f v.1 v.2, hasVar_of_hom hh v.2 (hf v.1 v.2).1⟩
        invFun := fun w => ⟨f' w.1 w.2, hasVar_of_hom hg w.2 (hf' w.1 w.2).1⟩
        left_inv := fun v => by
          apply Subtype.ext
          have h1 := (hf v.1 v.2).2
          have h2 := (hf' (f v.1 v.2) (hasVar_of_hom hh v.2 (hf v.1 v.2).1)).1
          exact (Term.var.inj (h1.symm.trans h2)).symm
        right_inv := fun w => by
          apply Subtype.ext
          have h1 := (hf' w.1 w.2).2
          have h2 := (hf (f' w.1 w.2) (hasVar_of_hom hg w.2 (hf' w.1 w.2).1)).1
          exact (Term.var.inj (h1.symm.trans h2)).symm }
    refine ⟨e, h, g, fun v hv => (hf v hv).1, fun w hw => (hf' w hw).1,
      (hom_iff_atomHom Q₁ Q₂ h).mp hh, (hom_iff_atomHom Q₂ Q₁ g).mp hg⟩
  · rintro ⟨e, h, g, he, hge, hh, hg⟩
    refine ⟨h, g, (hom_iff_atomHom Q₁ Q₂ h).mpr hh, (hom_iff_atomHom Q₂ Q₁ g).mpr hg,
      fun v hv => ⟨e ⟨v, hv⟩, he v hv, ?_⟩, fun w hw => ⟨e.symm ⟨w, hw⟩, hge w hw, ?_⟩⟩
    · rw [hge _ (e ⟨v, hv⟩).2]
      simp
    · rw [he _ (e.symm ⟨w, hw⟩).2]
      simp

end Cslib.Databases.ConjunctiveQueries.WithConstants
