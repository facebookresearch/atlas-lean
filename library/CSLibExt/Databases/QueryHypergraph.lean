/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SafeConjunctiveQueries
public import CSLibExt.Databases.ConjunctiveQueryCores
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# Query hypergraphs, fractional vertex covers and fractional edge packings

The hypergraph of a conjunctive query `Q` has one vertex for each distinct variable of `Q`
(`Query.hypergraphVertices`) and one hyperedge per distinct body atom, consisting of the
variables occurring in that atom (`Query.hypergraphEdges`). Constants contribute no vertices,
repeated variables within an atom count once, and distinct atoms with the same variable set
retain separate indices.

A fractional vertex cover assigns nonnegative weights to the variables so that every atom has
total incident variable weight at least `1`; a fractional edge packing assigns nonnegative
weights to the atoms so that every variable has total incident atom weight at most `1`.
Whenever every body atom contains at least one variable, strong linear programming duality
shows that the minimum total weight of a fractional vertex cover and the maximum total weight
of a fractional edge packing are both attained and equal (`Query.exists_fractionalVertexCoverNumber`
and `Query.fractionalVertexCoverNumber`).

## References

* P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*,
  Proceedings of the 32nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems
  (PODS 2013), Section 2.3 ("Vertex Cover and Edge Packing") and Figure 1, pp. 4-5,
  <https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf>.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The vertices of the query hypergraph: each query variable occurs once. -/
def Query.hypergraphVertices (Q : Query) : Finset ℕ :=
  Q.varOrder.toFinset

/-- One hyperedge per atom, containing its distinct variables. Atoms with the same
variable set retain separate indices; constants contribute no vertices. -/
def Query.hypergraphEdges (Q : Query) (a : Q.atoms) : Finset ℕ :=
  (a.val.2.flatMap Term.vars).toFinset

/-- Nonnegative variable weights covering every atom by weight at least one.
Weights outside the query's vertex set are irrelevant. -/
def Query.IsFractionalVertexCover (Q : Query) (v : ℕ → ℝ) : Prop :=
  (∀ x ∈ Q.hypergraphVertices, 0 ≤ v x) ∧
    ∀ a : Q.atoms, 1 ≤ ∑ x ∈ Q.hypergraphEdges a, v x

/-- Nonnegative atom weights whose total at each incident variable is at most one. -/
def Query.IsFractionalEdgePacking (Q : Query) (u : Q.atoms → ℝ) : Prop :=
  (∀ a, 0 ≤ u a) ∧
    ∀ x ∈ Q.hypergraphVertices,
      (∑ a : Q.atoms, if x ∈ Q.hypergraphEdges a then u a else 0) ≤ 1

/-- Total weights of the fractional vertex covers of the query hypergraph. -/
def Query.fractionalVertexCoverValues (Q : Query) : Set ℝ :=
  {t | ∃ v : ℕ → ℝ, Q.IsFractionalVertexCover v ∧
    t = ∑ x ∈ Q.hypergraphVertices, v x}

/-- Total weights of the fractional edge packings of the query hypergraph. -/
def Query.fractionalEdgePackingValues (Q : Query) : Set ℝ :=
  {t | ∃ u : Q.atoms → ℝ, Q.IsFractionalEdgePacking u ∧ t = ∑ a : Q.atoms, u a}

/-- Every variable occurring in a body atom belongs to the hypergraph vertex set. -/
private lemma hypergraphEdges_subset_hypergraphVertices (Q : Query) (a : Q.atoms) :
    Q.hypergraphEdges a ⊆ Q.hypergraphVertices := by
  intro x hx
  simp only [Query.hypergraphEdges, Query.hypergraphVertices, Query.varOrder,
    List.mem_toFinset, List.mem_dedup, List.mem_append] at hx ⊢
  refine Or.inr ?_
  have ha : a.val ∈ Q.body := List.mem_toFinset.mp a.property
  exact List.mem_flatMap.mpr ⟨a.val, ha, hx⟩

/-- Weak duality for query hypergraphs: every fractional edge packing has total weight at most
that of any fractional vertex cover. -/
private lemma fractionalEdgePacking_le_fractionalVertexCover (Q : Query)
    {v : ℕ → ℝ} (hv : Q.IsFractionalVertexCover v)
    {u : Q.atoms → ℝ} (hu : Q.IsFractionalEdgePacking u) :
    ∑ a : Q.atoms, u a ≤ ∑ x ∈ Q.hypergraphVertices, v x := by
  calc
    ∑ a : Q.atoms, u a
        ≤ ∑ a : Q.atoms, u a * ∑ x ∈ Q.hypergraphEdges a, v x := by
          refine Finset.sum_le_sum fun a _ => ?_
          simpa using mul_le_mul_of_nonneg_left (hv.2 a) (hu.1 a)
    _ = ∑ a : Q.atoms, ∑ x ∈ Q.hypergraphVertices,
          if x ∈ Q.hypergraphEdges a then u a * v x else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun hx => ⟨hypergraphEdges_subset_hypergraphVertices Q a hx, hx⟩, fun hx => hx.2⟩
    _ = ∑ x ∈ Q.hypergraphVertices,
          (∑ a : Q.atoms, if x ∈ Q.hypergraphEdges a then u a else 0) * v x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
    _ ≤ ∑ x ∈ Q.hypergraphVertices, 1 * v x :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hu.2 x hx) (hv.1 x hx)
    _ = ∑ x ∈ Q.hypergraphVertices, v x := by simp

/-- **Existence and duality of the fractional vertex covering number.** For every
conjunctive query `Q` in which each distinct body atom contains at least one variable
(`hatomVars`), there exists a real number `τ` that is both the attained minimum total
weight of a fractional vertex cover and the attained maximum total weight of a
fractional edge packing of the query hypergraph.

Unlike `Query.fractionalVertexCoverNumber`, this theorem requires neither schema
admissibility, nor fullness, nor self-join-freeness; it assumes only `hatomVars`.

Source: P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query
Processing*, PODS 2013, Section 2.3, "Vertex Cover and Edge Packing", and Figure 1,
pp. 4-5, <https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf> (proved here for
arbitrary conjunctive queries whose body atoms each contain at least one variable). -/
theorem Query.exists_fractionalVertexCoverNumber (Q : Query)
    (hatomVars : ∀ a : Q.atoms, (Q.hypergraphEdges a).Nonempty) :
    ∃ τ : ℝ, IsLeast Q.fractionalVertexCoverValues τ ∧
      IsGreatest Q.fractionalEdgePackingValues τ := by
  classical
  let eV : ↥Q.hypergraphVertices ≃ Fin Q.hypergraphVertices.card := Q.hypergraphVertices.equivFin
  let eA : ↥Q.atoms ≃ Fin Q.atoms.card := Q.atoms.equivFin
  let M : Matrix (Fin Q.hypergraphVertices.card) (Fin Q.atoms.card) ℝ :=
    fun j i => if (eV.symm j : ℕ) ∈ Q.hypergraphEdges (eA.symm i) then 1 else 0
  let b : Fin Q.hypergraphVertices.card → ℝ := fun _ => 1
  let c : Fin Q.atoms.card → ℝ := fun _ => 1
  have hfeas : ∃ x : Fin Q.atoms.card → ℝ,
      (∀ i, 0 ≤ x i) ∧ ∀ j, (M.mulVec x) j ≤ b j := by
    refine ⟨0, fun _ => le_rfl, fun j => ?_⟩
    simp [b]
  have hdual_one : ∀ i : Fin Q.atoms.card, c i ≤ (M.transpose.mulVec b) i := by
    intro i
    obtain ⟨x₀, hx₀⟩ := hatomVars (eA.symm i)
    let j₀ : Fin Q.hypergraphVertices.card :=
      eV ⟨x₀, hypergraphEdges_subset_hypergraphVertices Q (eA.symm i) hx₀⟩
    have hj₀_val : (eV.symm j₀ : ℕ) = x₀ := by
      simp [j₀]
    have hterm : (1 : ℝ) ≤ M j₀ i * b j₀ := by
      simp [M, b, hj₀_val, hx₀]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin Q.hypergraphVertices.card)),
        0 ≤ M j i * b j := by
      intro j _
      simp only [M, b, mul_one]
      split_ifs <;> norm_num
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ j₀)
    simpa [c, Matrix.mulVec, dotProduct] using hterm.trans hle
  have hbdd : ∃ B : ℝ, ∀ x : Fin Q.atoms.card → ℝ,
      (∀ i, 0 ≤ x i) → (∀ j, (M.mulVec x) j ≤ b j) → c ⬝ᵥ x ≤ B := by
    refine ⟨b ⬝ᵥ b, fun x hx hMx => ?_⟩
    exact MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
      M b c hx hMx (fun _ => zero_le_one) hdual_one
  obtain ⟨x, y, hx, hMx, hy, hMty, heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality M b c hfeas hbdd
  let u : Q.atoms → ℝ := fun a => x (eA a)
  let v : ℕ → ℝ := fun w => if hw : w ∈ Q.hypergraphVertices then y (eV ⟨w, hw⟩) else 0
  have hu : Q.IsFractionalEdgePacking u := by
    refine ⟨fun a => hx (eA a), fun w hw => ?_⟩
    let j : Fin Q.hypergraphVertices.card := eV ⟨w, hw⟩
    have hj_val : (eV.symm j : ℕ) = w := by simp [j]
    have hsum :
        (∑ a : Q.atoms, if w ∈ Q.hypergraphEdges a then u a else 0) = (M.mulVec x) j := by
      rw [← eA.symm.sum_comp]
      simp only [Matrix.mulVec, dotProduct, M, u, hj_val, Equiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hsum]
    exact hMx j
  have hv : Q.IsFractionalVertexCover v := by
    refine ⟨fun w hw => by simp [v, hw, hy], fun a => ?_⟩
    let i : Fin Q.atoms.card := eA a
    have hi_val : eA.symm i = a := eA.symm_apply_apply a
    have hsum : (∑ w ∈ Q.hypergraphEdges a, v w) = (M.transpose.mulVec y) i := by
      have hfilter :
          (∑ w ∈ Q.hypergraphEdges a, v w) =
            ∑ w ∈ Q.hypergraphVertices, if w ∈ Q.hypergraphEdges a then v w else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w
        simp only [Finset.mem_filter]
        exact ⟨fun hw => ⟨hypergraphEdges_subset_hypergraphVertices Q a hw, hw⟩, fun hw => hw.2⟩
      rw [hfilter, ← Finset.sum_coe_sort Q.hypergraphVertices, ← eV.symm.sum_comp]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if (eV.symm j : ℕ) ∈ Q.hypergraphEdges a then v (eV.symm j : ℕ) else 0) =
        M j i * y j
      simp only [M, v, hi_val, Finset.coe_mem, dite_true]
      split_ifs <;> simp
    rw [hsum]
    exact hMty i
  have hu_val : ∑ a : Q.atoms, u a = c ⬝ᵥ x := by
    rw [← eA.symm.sum_comp]
    simp [u, c, dotProduct]
  have hv_val : ∑ w ∈ Q.hypergraphVertices, v w = b ⬝ᵥ y := by
    rw [← Finset.sum_coe_sort Q.hypergraphVertices, ← eV.symm.sum_comp]
    simp [v, b, dotProduct]
  have hval_eq : ∑ a : Q.atoms, u a = ∑ w ∈ Q.hypergraphVertices, v w := by
    rw [hu_val, hv_val, heq]
  refine ⟨∑ w ∈ Q.hypergraphVertices, v w, ⟨⟨v, hv, rfl⟩, ?_⟩, ⟨⟨u, hu, hval_eq.symm⟩, ?_⟩⟩
  · rintro _ ⟨v', hv', rfl⟩
    rw [← hval_eq]
    exact fractionalEdgePacking_le_fractionalVertexCover Q hv' hu
  · rintro _ ⟨u', hu', rfl⟩
    exact fractionalEdgePacking_le_fractionalVertexCover Q hv hu'

/-- **Query hypergraph and fractional vertex covering number.** The number `τ*(Q)`
is the attained minimum total fractional vertex cover weight of the query hypergraph,
bundled with its defining conditions and its equal attained maximum fractional edge
packing weight, as characterized by linear programming duality.

`_hQ` requires a nonempty, schema-typed body and a variable-only, range-restricted head;
`_hfull` requires every body variable in the head; `_hnoSelfJoins` requires distinct
relation names. The vertex and atom sets are finite because the query uses finite lists.
`hatomVars` requires a variable in every atom. Variables repeated within an atom count
once, and different atoms with the same variable set retain separate indices. The
arguments `_S`, `_hQ`, `_hfull` and `_hnoSelfJoins` record the source's query class and
are not needed by the proof, which proceeds from `hatomVars` alone via
`Query.exists_fractionalVertexCoverNumber`.

This vertex covering and edge packing problem is used in the MPC lower bound;
the AGM bound instead uses fractional edge covering.

Source: P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query
Processing*, PODS 2013, Section 2.3, "Vertex Cover and Edge Packing", and Figure 1,
pp. 4-5, <https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf>. -/
noncomputable def Query.fractionalVertexCoverNumber
    (_S : Schema) (Q : Query) (_hQ : Q.Admissible _S)
    (_hfull : ∀ x ∈ Q.bodyVars, x ∈ Q.headVars)
    (_hnoSelfJoins : (Q.body.map Prod.fst).Nodup)
    (hatomVars : ∀ a : Q.atoms, (Q.hypergraphEdges a).Nonempty) :
    {τ : ℝ // IsLeast Q.fractionalVertexCoverValues τ ∧
      IsGreatest Q.fractionalEdgePackingValues τ} :=
  ⟨sInf Q.fractionalVertexCoverValues, by
    obtain ⟨τ, hmin, hmax⟩ := Q.exists_fractionalVertexCoverNumber hatomVars
    simpa [hmin.csInf_eq] using And.intro hmin hmax⟩

end Cslib.Databases.ConjunctiveQueries.WithConstants
