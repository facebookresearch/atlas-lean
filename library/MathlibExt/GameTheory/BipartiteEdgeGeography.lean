/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Bipartite undirected edge geography

Rows and columns are disjoint vertex classes. A matrix entry records one undirected edge, so
clearing it prevents traversal in either direction. Previously visited vertices remain legal.

Source: Alan Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), CMU combinatorics course notes, Fall 2003, Class 32, §2, Lemma 2 (binary matrix criterion).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BipartiteEdgeGeography

open Finset Matrix Submodule MetaMathlibExt.SpragueGrundy

variable {R C : Type} [DecidableEq R] [DecidableEq C]

/-- **An edge deletion changes just one entry.** After using the edge joining row $i$ to column
$j$, its entry is zero while every other incidence is unchanged.

Source: Alan Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), Fall 2003, Class 32, §2, before Lemma 2 (move rule). -/
def eraseEdge (A : Matrix R C (ZMod 2)) (i : R) (j : C) : Matrix R C (ZMod 2) :=
  Matrix.of fun r c => if r = i ∧ c = j then 0 else A r c

/-- **Linear dependence at a specified vertex.** For a family $v$ of binary vectors, the
vector indexed by $i$ belongs to the span over $\mathbb F_2$ of those with indices other than
$i$. The other vectors need not be independent.

Source: Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), Fall 2003, Class 32, §2, Lemma 2 (span condition). -/
def InOtherSpan (v : R → C → ZMod 2) (i : R) : Prop :=
  v i ∈ span (ZMod 2) (Set.range fun r : {r : R // r ≠ i} => v r.val)

private theorem bit_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by decide +revert

omit [DecidableEq R] [DecidableEq C] in
private theorem span_iff_relation [Fintype R] (v : R → C → ZMod 2) (i : R) :
    InOtherSpan v i ↔ ∃ x : R → ZMod 2, x i = 1 ∧ ∑ r, x r • v r = 0 := by
  classical
  let s := (univ : Finset R).erase i
  have hs (r) : r ∈ s ↔ r ≠ i := by simp [s]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).mp h
    let x (r : R) := if e : r ≠ i then w ⟨r, e⟩ else 1
    have hx : x i = 1 := by simp [x]
    refine ⟨x, hx, ?_⟩
    have hsum : ∑ r ∈ s, x r • v r = v i := by
      have ex (r : {r : R // r ≠ i}) : x r.val = w r := dite_eq_left r.property
      calc
        _ = ∑ r : {r : R // r ≠ i}, x r.val • v r.val := sum_subtype s hs _
        _ = v i := by simpa only [ex] using hw
    rw [← sum_erase_add univ (fun r => x r • v r) (mem_univ i), hsum, hx, one_smul,
      ZModModule.add_self]
  · rintro ⟨x, hx, he⟩
    apply (mem_span_range_iff_exists_fun (ZMod 2)).mpr
    refine ⟨fun r => x r.val, ?_⟩
    have h := sum_erase_add univ (fun r => x r • v r) (mem_univ i)
    rw [he, hx, one_smul] at h
    rw [← sum_subtype s hs (fun r => x r • v r)]
    exact (neg_eq_of_add_eq_zero_left h).symm.trans
      (neg_eq_of_add_eq_zero_left (ZModModule.add_self (v i)))

omit [DecidableEq C] in
/-- **The token's row lies outside the other rows' span exactly when $Ax=e_i$ is solvable.**
Both vertex classes are finite. All entries and coefficients are in $\mathbb F_2$; $e_i$ has a
one only at the token's row.

Source: Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), Fall 2003, Class 32, §2, proof of Lemma 2, equations (1)–(2) (column-sum witness). The equivalence in linear-system form is proved here. -/
theorem row_outside_span_iff_solvable [Finite R] [Fintype C] (A : Matrix R C (ZMod 2)) (i : R) :
    ¬ InOtherSpan A.row i ↔ ∃ x, A *ᵥ x = Pi.single i 1 := by
  classical
  let _ := Fintype.ofFinite R
  constructor
  · intro hn
    let S := span (ZMod 2) (Set.range fun r : {r : R // r ≠ i} => A.row r.val)
    obtain ⟨φ, hφ, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show A.row i ∉ S from hn) inferInstance
    let x (j : C) := φ (Pi.single j 1)
    have pairing (v : C → ZMod 2) : v ⬝ᵥ x = φ v := by
      have hv : ∑ j : C, v j • (Pi.single j 1 : C → ZMod 2) = v := by
        funext k
        simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
      calc
        _ = ∑ j, φ (v j • (Pi.single j 1 : C → ZMod 2)) := by simp [dotProduct, x, smul_eq_mul]
        _ = _ := by rw [← map_sum, hv]
    refine ⟨x, funext fun r => ?_⟩
    change A.row r ⬝ᵥ x = _
    rw [pairing]
    by_cases e : r = i
    · subst r; simpa using bit_one hφ
    · have hr : A.row r ∈ S := subset_span ⟨⟨r, e⟩, rfl⟩
      have hm := Submodule.mem_map_of_mem (f := φ) hr
      rw [hS, mem_bot] at hm
      simpa [Pi.single_apply, e] using hm
  · rintro ⟨x, hx⟩ h
    obtain ⟨w, hw, hz⟩ := (span_iff_relation A.row i).mp h
    have hv : w ᵥ* A = 0 := (vecMul_eq_sum w A).trans hz
    have eq := dotProduct_mulVec w A x
    rw [hx, dotProduct_single_one, hw, hv, zero_dotProduct] at eq
    exact one_ne_zero eq

private theorem transpose_erase (A : Matrix R C (ZMod 2)) (i : R) (j : C) :
    eraseEdge Aᵀ j i = (eraseEdge A i j)ᵀ := by
  ext c r
  simp [eraseEdge, and_comm]

private theorem erased_system [Fintype C] {A : Matrix R C (ZMod 2)} {i : R} {j : C}
    (he : A i j = 1) (x : C → ZMod 2) (hx : x j = 1) :
    (eraseEdge A i j) *ᵥ x = 0 ↔ A *ᵥ x = Pi.single i 1 := by
  have h : eraseEdge A i j = A - Matrix.single i j 1 := by
    ext r c
    by_cases hr : r = i <;> by_cases hc : c = j <;> simp_all [eraseEdge, eq_comm]
  rw [h, sub_mulVec, sub_eq_zero, single_mulVec, hx, one_mul]
  rfl

/-- **A unit-vector solution identifies a winning edge.**
Both vertex classes are finite. The witness argument itself needs only finitely many columns. If
$Ax=e_i$ over $\mathbb F_2$, there is a column $j$ where both $A_{ij}$ and $x_j$ are one. After
clearing that entry, column $j$ belongs to the span of the other columns of the new matrix.

Source: Alan Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), CMU combinatorics course notes, Fall 2003, Class 32, §2, proof of Lemma 2, equation (2) (winning edge from a column sum). -/
theorem edge_of_unit_solution [Fintype C] (A : Matrix R C (ZMod 2)) (i : R)
    (x : C → ZMod 2) (hx : A *ᵥ x = Pi.single i 1) :
    ∃ j, A i j = 1 ∧ x j = 1 ∧ InOtherSpan (eraseEdge A i j).col j := by
  have hi : ∑ j, A i j * x j = 1 := by simpa [mulVec_apply_eq_sum] using congrFun hx i
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (hi.trans_ne one_ne_zero)
  have he := bit_one (left_ne_zero_of_mul hj)
  have hxj := bit_one (right_ne_zero_of_mul hj)
  refine ⟨j, he, hxj, (span_iff_relation _ j).mpr ⟨x, hxj, ?_⟩⟩
  change ∑ r, x r • (eraseEdge A i j)ᵀ r = 0
  rw [← vecMul_eq_sum, vecMul_transpose]
  exact (erased_system he x hxj).mpr hx

private theorem row_alternative [Finite R] [Finite C] (A : Matrix R C (ZMod 2)) (i : R) :
    ¬ InOtherSpan A.row i ↔ ∃ j, A i j = 1 ∧ InOtherSpan (eraseEdge A i j).col j := by
  let _ := Fintype.ofFinite C
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (row_outside_span_iff_solvable A i).mp h
    obtain ⟨j, he, _, hj⟩ := edge_of_unit_solution A i x hx
    exact ⟨j, he, hj⟩
  · rintro ⟨j, he, hc⟩
    obtain ⟨x, hxj, hz⟩ := (span_iff_relation _ j).mp hc
    refine (row_outside_span_iff_solvable A i).mpr ⟨x, (erased_system he x hxj).mp ?_⟩
    exact (vecMul_transpose _ _).symm.trans ((vecMul_eq_sum x (eraseEdge A i j)ᵀ).trans hz)

variable [Fintype R] [Fintype C]

/-- **Legal moves toggle the side of the token and erase the traversed edge.** From a row,
choose a column carrying a one in that row; from a column the choice is among its incident
rows. No vertex is deleted.

Source: Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), Fall 2003, Class 32, §2, Lemma 2 (matrix moves). -/
def moves (A : Matrix R C (ZMod 2)) : R ⊕ C → Finset (Matrix R C (ZMod 2) × (R ⊕ C))
  | .inl i => (univ.filter fun j => A i j = 1).image fun j => (eraseEdge A i j, .inr j)
  | .inr j => (univ.filter fun i => A i j = 1).image fun i => (eraseEdge A i j, .inl i)

private def edges (A : Matrix R C (ZMod 2)) := univ.filter fun e : R × C => A e.1 e.2 = 1

private theorem edges_erase (A : Matrix R C (ZMod 2)) (i : R) (j : C) :
    edges (eraseEdge A i j) = (edges A).erase (i,j) := by
  ext ⟨r,c⟩
  unfold edges
  rw [mem_filter, mem_erase, mem_filter]
  change (_ ∈ univ ∧ (if r = i ∧ c = j then (0 : ZMod 2) else A r c) = 1) ↔ _
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc]

private theorem rank_lt (A : Matrix R C (ZMod 2)) (s) (q) (hq : q ∈ moves A s) :
    (edges q.1).card < (edges A).card := by
  cases s <;> obtain ⟨k, hk, rfl⟩ := mem_image.mp hq <;>
    rw [edges_erase] <;>
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩)

/-- **Normal-play bipartite edge geography.**
Both vertex classes are finite. Start with matrix $A$ and a token in either vertex class. The
number of ones decreases on every turn; an isolated token loses.

Source: Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), Fall 2003, Class 32, §2, Lemma 2 (positions and ending rule). -/
def game (A : Matrix R C (ZMod 2)) (s : R ⊕ C) : ImpartialGame where
  Pos := Matrix R C (ZMod 2) × (R ⊕ C)
  eqDec := inferInstance
  moves p := moves p.1 p.2
  rank p := (univ.filter fun e : R × C => p.1 e.1 e.2 = 1).card
  rank_lt := by intro p q h; exact rank_lt _ _ _ h
  start := (A,s)

/-- **The token loses exactly when its vector is generated by the other vectors on its side.**
Both vertex classes are finite. For an undirected bipartite position, test the current row
against the other rows, or the current column against the other columns, over $\mathbb F_2$.
Outside the span there is an incident edge whose deletion leaves the opponent at a losing
vertex.

Source: Alan Frieze, [*Geography*](https://www.math.cmu.edu/~af1p/Teaching/Combinatorics/F03/Class32.pdf), CMU combinatorics course notes, Fall 2003, Class 32, §2, Lemma 2 (both vertex classes and the winning move). -/
theorem losing_iff_in_other_span (A : Matrix R C (ZMod 2)) (s : R ⊕ C) :
    let G := game A s
    let dep (B : Matrix R C (ZMod 2)) := Sum.elim (InOtherSpan B.row) (InOtherSpan B.col)
    (IsP G (A,s) ↔ dep A s) ∧
      (¬ dep A s → ∃ q ∈ moves A s, IsP G q) := by
  intro G dep
  have alt (B : Matrix R C (ZMod 2)) (v) : ¬ dep B v ↔ ∃ q ∈ moves B v, dep q.1 q.2 := by
    cases v with
    | inl i => simpa [moves, dep] using row_alternative B i
    | inr j => simpa [moves, dep, transpose_erase] using row_alternative Bᵀ j
  have classify (p : G.Pos) : IsP G p ↔ dep p.1 p.2 := by
    induction p using (wfRel G).induction with
    | h p ih =>
      rw [isP_iff]
      constructor
      · intro h
        by_contra hn
        obtain ⟨q, hq, hd⟩ := (alt _ _).mp hn
        exact h q hq ((ih q hq).mpr hd)
      · intro hp q hq hP
        exact ((alt _ _).mpr ⟨q, hq, (ih q hq).mp hP⟩) hp
  exact ⟨classify _, fun h => by
    obtain ⟨q, hq, hd⟩ := (alt A s).mp h
    exact ⟨q, hq, (classify q).mpr hd⟩⟩

end MathlibExt.GameTheory.BipartiteEdgeGeography
