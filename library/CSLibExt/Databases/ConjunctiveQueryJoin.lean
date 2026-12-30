/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SafeConjunctiveQueries
public import CSLibExt.Databases.AcyclicSchema

/-! # Computing conjunctive query answers by projection of a natural join -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

open AcyclicSchema

/-- Extend a partial assignment by zero outside its domain. -/
def tupleAssign (t : Tuple ℕ ℕ) : Assign := fun v => (t v).getD 0

private theorem map_eval_eq_iff {ts : List Term} {σ τ : Assign} :
    ts.map (Term.eval σ) = ts.map (Term.eval τ) ↔
      ∀ v ∈ (ts.flatMap Term.vars).toFinset, σ v = τ v := by
  rw [List.map_inj_left]
  constructor
  · intro h v hv
    obtain ⟨t, ht, htv⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    cases t with
    | const => simp [Term.vars] at htv
    | var w =>
      simp only [Term.vars, List.mem_singleton] at htv
      subst w
      exact h _ ht
  · intro h t ht
    cases t with
    | const => rfl
    | var v =>
      exact h v (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, ht, by simp [Term.vars]⟩))

/-- The partial assignments on exactly the variables of an atom whose argument list
evaluates to a stored fact. Constants keep their values and each occurrence of the
same variable reads the same column. -/
def atomRows (D : DB) (a : ℕ × List Term) : Set (Tuple ℕ ℕ) :=
  {t | t.IsOver (a.2.flatMap Term.vars).toFinset ∧ a.2.map (Term.eval (tupleAssign t)) ∈ D a.1}

/-- The rows of one atom form a finite relation, even with an infinite value domain. -/
theorem finite_atomRows (D : DB) (a : ℕ × List Term) : (atomRows D a).Finite := by
  refine Set.Finite.of_injOn (f := fun t => a.2.map (Term.eval (tupleAssign t)))
    (fun _ ht => ht.2) ?_ (D a.1).finite_toSet
  intro t ht u hu he
  apply ht.1.eq_of_compatible hu.1
  intro v
  by_cases hv : v ∈ (a.2.flatMap Term.vars).toFinset
  · have eq := map_eval_eq_iff.mp he v hv
    rcases h : t v with _ | x
    · exact .inl rfl
    rcases k : u v with _ | y
    · exact .inr (.inl rfl)
    exact .inr (.inr (congrArg some (by simpa [tupleAssign, h, k] using eq)))
  · exact Or.inl (ht.1.eq_none hv)

/-- An atom without variables admits just the empty tuple if its constant arguments
form a fact, and no tuple otherwise. -/
theorem atomRows_of_no_vars (D : DB) (r : ℕ) (ts : List Term)
    (h : (ts.flatMap Term.vars).toFinset = ∅) :
    atomRows D (r, ts) =
      if ts.map (Term.eval (fun _ => 0)) ∈ D r then {fun _ => none} else ∅ := by
  ext t
  have dom : t.IsOver (ts.flatMap Term.vars).toFinset ↔ t = fun _ => none := by
    rw [h]
    exact ⟨fun ht => funext fun v => ht.eq_none (by simp), by
      rintro rfl
      simp [Tuple.IsOver]⟩
  have eval : ts.map (Term.eval (tupleAssign t)) = ts.map (Term.eval (fun _ => 0)) :=
    map_eval_eq_iff.mpr (by simp [h])
  simp only [atomRows, Set.mem_ofPred_eq, dom, eval]
  split <;> simp_all

/-- Natural join of the atom relations. The index is a body position, so two occurrences
of a relation name may have different sets of variables. -/
noncomputable def atomJoin (D : DB) (Q : Query) : Set (Tuple ℕ ℕ) :=
  fullJoin (fun i : Fin Q.body.length => (Q.body[i].2.flatMap Term.vars).toFinset)
    (fun i => (finite_atomRows D Q.body[i]).toFinset)

private theorem eval_restrict (ts : List Term) (t : Tuple ℕ ℕ) :
    ts.map (Term.eval (tupleAssign (t.restrict (ts.flatMap Term.vars).toFinset))) =
      ts.map (Term.eval (tupleAssign t)) := by
  apply map_eval_eq_iff.mpr
  intro v hv
  simp [tupleAssign, hv]

/-- A joined row has exactly the body variables as columns and its extension satisfies
all the atoms. This holds for arbitrary schemas, including cyclic ones. -/
theorem mem_atomJoin {D : DB} {Q : Query} {t : Tuple ℕ ℕ} :
    t ∈ atomJoin D Q ↔ t.IsOver Q.bodyVars.toFinset ∧ Satisfies D Q (tupleAssign t) := by
  have union : Finset.univ.biUnion (fun i : Fin Q.body.length =>
      (Q.body[i].2.flatMap Term.vars).toFinset) = Q.bodyVars.toFinset := by
    ext v
    rw [Finset.mem_biUnion, List.mem_toFinset, Query.bodyVars, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, h⟩
      exact ⟨_, List.get_mem _ i, List.mem_toFinset.mp h⟩
    · rintro ⟨a, ha, hv⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hv⟩
  simp only [atomJoin, fullJoin, Set.mem_ofPred_eq, union, Set.Finite.mem_toFinset, atomRows,
    eval_restrict]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact (h i).2
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i => ⟨ht.restrict ?_, h _ (List.get_mem _ i)⟩⟩
    intro v hv
    exact List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨_, List.get_mem _ i, List.mem_toFinset.mp hv⟩)

/-- **Conjunctive query answers as a projection of a join.** For a safe query with
a nonempty body on a finite database, join the relations of matching assignments,
one per atom. Project to the distinct head variables, then reconstruct the head in
order with its constants and repetitions. The resulting set is exactly the answer set.
No acyclicity hypothesis is needed.

The nonempty-body hypothesis records the query convention here. The same proof also
works for the empty family of relations under `AcyclicSchema.fullJoin`.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (authors' web
edition, Theorem 4.4.8 and step (ii) of its proof, pp. 60–61)][abiteboul1995foundations]
(not read; unverified)
-/
theorem answers_eq_projected_join (D : DB) (Q : Query) (_hne : 1 ≤ Q.body.length) (hQ : Q.Safe) :
    answers D Q = (fun t => Q.reconstruct (Q.headOrder.map (tupleAssign t))) ''
      (Tuple.restrict Q.headVars.toFinset '' atomJoin D Q) := by
  ext x
  rw [mem_answers]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    let t := Tuple.restrict Q.bodyVars.toFinset (fun v => some (σ v))
    have agree (v : ℕ) (hv : v ∈ Q.bodyVars) : tupleAssign t v = σ v := by
      simp [tupleAssign, t, hv]
    refine ⟨_, ⟨t, mem_atomJoin.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · intro v
      simp [t]
    · intro a ha
      rw [(map_eval_eq_iff (τ := σ) (ts := a.2) (σ := tupleAssign t)).mpr
        (fun v hv => agree v (List.mem_flatMap.mpr ⟨a, ha, List.mem_toFinset.mp hv⟩))]
      exact hσ a ha
    · simp only [Query.reconstruct_map]
      apply map_eval_eq_iff.mpr
      intro v hv
      have hmem : v ∈ Q.headVars.toFinset := hv
      simpa only [tupleAssign, Tuple.restrict_apply, ite_eq_left hmem] using
        agree v (hQ v (List.mem_toFinset.mp hmem))
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨tupleAssign t, (mem_atomJoin.mp ht).2, ?_⟩
    simp only [Query.reconstruct_map]
    exact (eval_restrict Q.head t).symm

end Cslib.Databases.ConjunctiveQueries.WithConstants
