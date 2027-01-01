/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Suppress
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Max

/-!
# Directed substitution costs on displayed trees

Assignments are total functions on the original vertex type. Only the retained arcs are
charged. States outside the retained set play no role, and the only constraints on an
assignment come from the original, taxon-labelled leaves.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset

variable {V X A : Type} {k : ℕ}

/-- Sum of the substitution costs in the columns of `b`. Use `univ` for full sequences. -/
def distance (W : A → A → ℝ) (b : Finset (Fin k)) (x y : Fin k → A) :=
  ∑ i ∈ b, W (x i) (y i)

/-- By `Finset.sum_boole`, unit mismatch cost on all columns gives the Hamming distance. -/
theorem distance_unit [DecidableEq A] (x y : Fin k → A) :
    distance (fun a b => if a = b then 0 else 1) univ x y = (hammingDist x y : ℝ) := by
  simpa [distance, hammingDist, ite_not] using
    (sum_boole (R := ℝ) (fun i => x i ≠ y i) univ)

/-- Sum of costs from parent states to child states over the retained arcs. -/
def charge {M : Type} [AddCommMonoid M] (W : A → A → M) (T : Display V) (f : V → A) :=
  ∑ e ∈ T.2, W (f e.1) (f e.2)

/-- Substitution cost of sequence labels restricted to a block of columns. -/
def sequenceCost (W : A → A → ℝ) (T : Display V) (b : Finset (Fin k)) (f : V → Fin k → A) :=
  charge (distance W b) T f

/-- By `Finset.sum_comm`, summing by arcs or by sites gives the same sequence cost. -/
theorem sequenceCost_eq (W : A → A → ℝ) (T : Display V) (b : Finset (Fin k)) (f : V → Fin k → A) :
    sequenceCost W T b f = ∑ i ∈ b, charge W T (fun v => f v i) := by
  unfold sequenceCost charge distance
  exact sum_comm

variable [Fintype V] {G : Digraph V} [DecidableRel G.Adj] (leaf : X ≃ ↥G.leaves)

/-- The state at each original leaf is the observed state of its taxon. -/
def Fits (obs : X → A) (f : V → A) : Prop := ∀ x, f (leaf x).val = obs x

/-- An original leaf carries its observation. Every other vertex has no constraint. -/
def pin [DecidableEq V] (obs : X → A) (v : V) : Option A :=
  if hv : v ∈ G.leaves then some (obs (leaf.symm ⟨v, hv⟩)) else none

/-- An observation supplies a marker state, even without a global nonemptiness assumption
on the alphabet. -/
noncomputable def defaultState (r : V) (hd : G.IsAcyclic) (obs : X → A) : A := by
  letI : Nonempty V := ⟨r⟩
  exact obs (leaf.symm ⟨_, hd.leaves_nonempty.choose_spec⟩)

/-- For a site on a finite acyclic digraph with a vertex `r` and bijectively labelled leaves,
there is an assignment extending its observations. -/
theorem fits_exists (r : V) (hd : G.IsAcyclic) (obs : X → A) : ∃ f, Fits leaf obs f := by
  classical
  refine ⟨fun v => (pin leaf obs v).getD (defaultState leaf r hd obs), ?_⟩
  intro x
  simp [pin, (leaf x).property]

/-- The `sInf` of the costs of assignments agreeing with the site on the original leaves.
For a finite alphabet and a nonempty finite DAG this is a minimum (`treeCost_least`). -/
noncomputable def treeCost (W : A → A → ℝ) (obs : X → A) (T : Display V) : ℝ :=
  sInf {c | ∃ f, Fits leaf obs f ∧ charge W T f = c}

/-- For a finite acyclic digraph with a vertex `r`, a leaf bijection and a finite alphabet,
the infimum is attained by a compatible labeling and is at most every compatible cost on
the given arc set. The cost table may be any real function. -/
theorem treeCost_least [Finite A] (r : V) (hd : G.IsAcyclic) (W : A → A → ℝ) (obs : X → A)
    (T : Display V) : IsLeast {c | ∃ f, Fits leaf obs f ∧ charge W T f = c}
      (treeCost leaf W obs T) := by
  classical
  let _ := Fintype.ofFinite A
  let S := univ.filter (Fits leaf obs)
  obtain ⟨g, hg⟩ := fits_exists leaf r hd obs
  have hs : S.Nonempty := ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  obtain ⟨f, hf, hm⟩ := S.exists_min_image (charge W T) hs
  have h : IsLeast {c | ∃ f, Fits leaf obs f ∧ charge W T f = c} (charge W T f) := by
    refine ⟨⟨f, (mem_filter.mp hf).2, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hm _ (mem_filter.mpr ⟨mem_univ _, hv⟩)
  rwa [treeCost, h.csInf_eq]

end Cslib.Bioinformatics.Phylogenetics.Parsimony
