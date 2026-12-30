/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExactTwo

/-!
# Replacing triples by pairs of gates

Name zero is the common reference. Variables from the original
formula get positive multiples of four. Clause number `j` owns
names `4j+1`, `4j+2` and `4j+3`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

open Cslib.Logic.LegacyPL

/-- Rename an input variable while retaining polarity. -/
def renameLit (l : Lit) : Lit := (4 * l.1 + 4, l.2)

/-- Two gates sharing a complemented bit, with a reference in the second. -/
def gates (j : ℕ) (x y z : Lit) : List Gate :=
  [(renameLit x, renameLit y, (4*j+1,true), (4*j+2,true)),
   ((4*j+1,false), renameLit z, (0,true), (4*j+3,true))]

/-- Extract each of the first three positions by a one-element slice.
A list shorter than three gives no gates. -/
def pairAt (c : CNFClause) (j : ℕ) : List Gate :=
  ((c.drop 0).take 1).flatMap fun x =>
    ((c.drop 1).take 1).flatMap fun y =>
      ((c.drop 2).take 1).flatMap fun z => gates j x y z

/-- Concatenate the gate pairs with clause indices starting at zero. -/
def compileGates (φ : CNF) := φ.zipIdx.flatMap fun cj => pairAt cj.1 cj.2

/-- Reading the original variables off the positive multiples of four. -/
def sourceValues (a : ℕ → Bool) (n : ℕ) := a (4*n+4)

/-- Extend an assignment by three auxiliary bits per clause,
with the reference fixed to false. -/
def withAux (f : ℕ → Bool) (b : ℕ → Bool × Bool × Bool) (n : ℕ) :=
  if n % 4 = 1 then (b (n/4)).1 else
  if n % 4 = 2 then (b (n/4)).2.1 else
  if n % 4 = 3 then (b (n/4)).2.2 else
  if n = 0 then false else f (n/4-1)

private theorem pair_iff {a : ℕ → Bool} (ha : a 0 = false) (j : ℕ) (x y z : Lit) :
    (∀ g ∈ pairAt [x,y,z] j, Gate.holds g a) ↔
      spin (sourceValues a x.1 == x.2) + spin (sourceValues a y.1 == y.2) +
        spin (a (4*j+1)) + spin (a (4*j+2)) = 0 ∧
      spin (!a (4*j+1)) + spin (sourceValues a z.1 == z.2) +
        spin false + spin (a (4*j+3)) = 0 := by
  change (∀ g ∈ gates j x y z, Gate.holds g a) ↔ _
  simp [gates, Gate.holds, signal, renameLit, sourceValues, ha]

/-- With reference false, satisfying the pair for a triple implies
that the original triple is satisfied by the source variables. -/
theorem pair_sound {a : ℕ → Bool} {c : CNFClause} {j : ℕ} (ha : a 0 = false)
    (hc : c.length = 3) (h : ∀ g ∈ pairAt c j, Gate.holds g a) :
    CNFClause.Satisfies (sourceValues a) c := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hc
  have t := (pair_iff ha j x y z).mp h
  have ht := (clause_table (sourceValues a x.1 == x.2) (sourceValues a y.1 == y.2)
    (sourceValues a z.1 == z.2)).mp ⟨_,_,_,t⟩
  simpa only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, CNFLiteral.satisfies_def,
    or_false, beq_iff_eq] using ht

/-- If a triple is satisfied, three local bits suffice for the pair
regardless of the choices at all other clause indices. -/
theorem pair_complete {c : CNFClause} (j : ℕ) {f : ℕ → Bool}
    (hc : c.length = 3) (h : CNFClause.Satisfies f c) :
    ∃ v, ∀ b : ℕ → Bool × Bool × Bool, b j = v →
      ∀ g ∈ pairAt c j, Gate.holds g (withAux f b) := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hc
  obtain ⟨t,u,v,hq⟩ := (clause_table (f x.1 == x.2) (f y.1 == y.2) (f z.1 == z.2)).mpr
    (by simpa only [CNFClause.satisfies_cons, CNFClause.satisfies_nil,
      CNFLiteral.satisfies_def, or_false, beq_iff_eq] using h)
  refine ⟨(t,u,v), fun b hb => ?_⟩
  have e : sourceValues (withAux f b) = f := by
    funext n
    simp [sourceValues, withAux, show (4*n+4) % 4 = 0 by omega]
  rw [pair_iff (a := withAux f b) (by simp [withAux]), e]
  simpa [withAux, show (4*j+1)%4 = 1 by omega, show (4*j+2)%4 = 2 by omega,
    show (4*j+3)%4 = 3 by omega, show (4*j+1)/4 = j by omega, show (4*j+2)/4 = j by omega,
    show (4*j+3)/4 = j by omega, hb] using hq

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
