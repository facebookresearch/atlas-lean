/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: listing the vertices of a bounded polyhedron
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.RatArith
public import MathlibExt.Analysis.Convex.BasicSolutions
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Integer linear programming in fixed dimension: listing the vertices of a bounded polyhedron

For a fixed dimension `N` and a list of integer constraints `a ⬝ x ≤ β`, each with exactly `N`
coefficients, the candidate vertices are the solutions, by Cramer's rule, of the `N`-tuples of
constraints with nonzero determinant that satisfy every constraint (`vertexList`). Listing them is
polynomial-time (`isPolyTime_vertexList`), they lie in the polyhedron, and a bounded polyhedron lies
in their convex hull (`vertexList_spec`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MathlibExt.Analysis.Convex.BasicSolutions Matrix
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (hPolyhedron)
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-! ### Rational points and integer rows -/

/-- **Integer constraint.** A pair $(a, \beta)$ of a list of magnitude–sign pairs, the coefficients,
and one magnitude–sign pair, the right-hand side, standing for the constraint
$a \cdot x \le \beta$. -/
abbrev Row := List (ℕ × Bool) × (ℕ × Bool)

/-- **Real point of a rational vector.** For a natural number $N$ and a list $v$ of encoded
rationals, the point of $\mathbb{R}^N$ whose coordinate $j$ is the number that entry $j$ of $v$
encodes, and $0$ past the end of $v$. -/
def toPt (N : ℕ) (v : List RatEnc) : Fin N → ℝ := fun j => (toRat (qg v j) : ℝ)

/-- **Integer row times rational vector.** For a natural number $N$, a list $a$ of magnitude–sign
pairs and a list $v$ of encoded rationals, an encoding of $\sum_{j < N} a_j v_j$, where missing
entries count as $0$. -/
def rowDotQ (N : ℕ) (p : List (ℕ × Bool) × List RatEnc) : RatEnc :=
  ratDot N (p.1.map ratOfInt, p.2)

/-- **Value of an integer row times a rational vector.** For a natural number $N$, a list $a$ of
magnitude–sign pairs and a list $v$ of encoded rationals, `rowDotQ N (a, v)` encodes
$\sum_{j < N} a_j v_j$, where $a_j$ is the integer decoded from the $j$-th pair of $a$ and $v_j$ the
number that the $j$-th element of $v$ encodes, and $0$ past the end of a list. -/
theorem toRat_rowDotQ (N : ℕ) (p : List (ℕ × Bool) × List RatEnc) :
    toRat (rowDotQ N p) = ∑ j ∈ Finset.range N, (rowEnt p.1 j : ℚ) * toRat (qg p.2 j) := by
  rw [rowDotQ, toRat_ratDot]
  simp only [toRat_qg_map_ratOfInt]

/-- **Integer row times rational vector is polynomial-time.** For a fixed natural number $N$, the
map `rowDotQ N` is polynomial-time computable. It sends a pair of a list of magnitude–sign pairs and
a list of encoded rationals to an encoding of the dot product of their first $N$ entries, where
missing entries count as $0$. -/
theorem isPolyTime_rowDotQ (N : ℕ) : IsPolyTime (rowDotQ N) :=
  comp2 (polyListMap (g := fun p : Bool × (ℕ × Bool) => ratOfInt p.2) (const true) fst
    (snd.comp isPolyTime_ratOfInt)) snd (isPolyTime_ratDot N)

-- Whether the rational point `v` satisfies every constraint, reading `N` coordinates.
private def satQ (N : ℕ) (q : List Row × List RatEnc) : Bool :=
  q.1.all fun ae => ratEncLe (rowDotQ N (ae.1, q.2)) (ratOfInt ae.2)

/-- **A constraint at a real point.** For a natural number $N$, a constraint $(a, \beta)$ and a
point $x \in \mathbb{R}^N$, the proposition $\sum_{j < N} a_j x_j \le \beta$, where $a_j$ and
$\beta$ are the integers decoded from the magnitude–sign pairs, and $a_j = 0$ past the end of the
row. -/
def RowHolds (N : ℕ) (ae : Row) (x : Fin N → ℝ) : Prop :=
  ∑ j : Fin N, (rowEnt ae.1 j : ℝ) * x j ≤ (decodeIntILP ae.2 : ℝ)

/-- **Real polyhedron of a list of constraints.** For a natural number $N$ and a list of integer
constraints $(a, \beta)$, the set of the points $x \in \mathbb{R}^N$ with
$\sum_{j < N} a_j x_j \le \beta$ for every constraint of the list, where missing coefficients count
as $0$. -/
def polyOf (N : ℕ) (rows : List Row) : Set (Fin N → ℝ) := {x | ∀ ae ∈ rows, RowHolds N ae x}

private theorem satQ_iff (N : ℕ) (rows : List Row) (v : List RatEnc) :
    satQ N (rows, v) = true ↔ toPt N v ∈ polyOf N rows := by
  simp only [satQ, List.all_eq_true, polyOf, Set.mem_ofPred_eq]
  refine forall₂_congr fun ae _ => ?_
  rw [ratEncLe_iff, toRat_rowDotQ, toRat_ratOfInt, RowHolds, ← Fin.sum_univ_eq_sum_range]
  have e : ∑ j : Fin N, (rowEnt ae.1 j : ℝ) * toPt N v j =
      ((∑ j : Fin N, (rowEnt ae.1 j : ℚ) * toRat (qg v j) : ℚ) : ℝ) := by
    simp [toPt]
  rw [e, show ((decodeIntILP ae.2 : ℤ) : ℝ) = (((decodeIntILP ae.2 : ℤ) : ℚ) : ℝ) by simp,
    Rat.cast_le]

private theorem isPolyTime_satQ (N : ℕ) : IsPolyTime (satQ N) :=
  polyListAll (g := fun p : List RatEnc × Row =>
    ratEncLe (rowDotQ N (p.2.1, p.1)) (ratOfInt p.2.2)) snd fst
    (comp2 (comp2 (snd.comp fst) fst (isPolyTime_rowDotQ N))
      ((snd.comp snd).comp isPolyTime_ratOfInt) isPolyTime_ratEncLe)

/-! ### Cramer's rule -/

-- The rows of `q.1` that have an entry in `q.2`, with entry `j` of row `i` replaced by entry `i` of
-- `q.2` where row `i` has an entry `j`.
private def replaceCol (j : ℕ) (q : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    List (List (ℕ × Bool)) :=
  (q.1.zip q.2).map fun re => re.1.set j re.2

private theorem isPolyTime_replaceCol (j : ℕ) : IsPolyTime (replaceCol j) :=
  polyListMap (g := fun p : Bool × (List (ℕ × Bool) × (ℕ × Bool)) => p.2.1.set j p.2.2)
    (const true) PolyRaw.zip.isPolyTime (listSet (snd.comp fst) (const j) (snd.comp snd))

private theorem mat_replaceCol {N : ℕ} (q : List (List (ℕ × Bool)) × List (ℕ × Bool))
    (hrows : q.1.length = N) (hlen : ∀ row ∈ q.1, row.length = N) (hb : q.2.length = N)
    (j : Fin N) :
    intCode.mat N (replaceCol j q) = (intCode.mat N q.1).updateCol j fun i => rowEnt q.2 i := by
  ext i k
  have hi1 : (i : ℕ) < q.1.length := by omega
  have hi2 : (i : ℕ) < q.2.length := by omega
  have hrow : (q.1[(i : ℕ)]).length = N := hlen _ (List.getElem_mem _)
  simp only [RingCode.mat, RingCode.entry, replaceCol, Matrix.of_apply, Matrix.updateCol_apply,
    rowEnt]
  have e1 : ((q.1.zip q.2).map fun re => re.1.set (j : ℕ) re.2).getD (i : ℕ) [] =
      (q.1[(i : ℕ)]).set (j : ℕ) (q.2[(i : ℕ)]) := by
    rw [List.getD_eq_getElem _ _ (by simp [hi1, hi2]), List.getElem_map, List.getElem_zip]
  rw [e1]
  by_cases hk : k = j
  · subst hk
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; omega), List.getElem_set_self,
      List.getD_eq_getElem _ _ hi2]
    simp [intCode]
  · have hk' : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
    simp only [hk, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; omega),
      List.getElem_set_ne hk', List.getD_eq_getElem _ _ hi1,
      List.getD_eq_getElem _ _ (by omega)]

-- The quotients of Cramer's rule for the rows `q.1` and the right-hand sides `q.2`. They solve the
-- system when there are `N` rows of length `N` with nonzero determinant and `N` right-hand sides
-- (`cramerE_solves`).
private noncomputable def cramerE (N : ℕ) (q : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    List RatEnc :=
  (List.range N).map fun j =>
    ratDiv (ratOfInt (intCode.det N (replaceCol j q))) (ratOfInt (intCode.det N q.1))

private theorem isPolyTime_cramerE (N : ℕ) : IsPolyTime (cramerE N) :=
  (PolyRaw.map_const _ fun j _ => exists_raw (comp2 (((isPolyTime_replaceCol j).comp
    (intCode.isPolyTime_det N)).comp isPolyTime_ratOfInt) ((fst.comp
      (intCode.isPolyTime_det N)).comp isPolyTime_ratOfInt) isPolyTime_ratDiv)).isPolyTime

-- For a square system of size `N` whose matrix `A` has nonzero determinant, the vector `x` that
-- `cramerE` computes solves the system: `∑ A_ik x_k = b_i` for every row `i`.
private theorem cramerE_solves {N : ℕ} (q : List (List (ℕ × Bool)) × List (ℕ × Bool))
    (hrows : q.1.length = N) (hlen : ∀ row ∈ q.1, row.length = N) (hb : q.2.length = N)
    (hdet : (intCode.mat N q.1).det ≠ 0) (i : Fin N) :
    ∑ k : Fin N, (intCode.mat N q.1 i k : ℚ) * toRat (qg (cramerE N q) k) = (rowEnt q.2 i : ℚ) := by
  let A : Matrix (Fin N) (Fin N) ℚ := (intCode.mat N q.1).map (Int.castRingHom ℚ)
  let bv : Fin N → ℚ := fun i => (rowEnt q.2 i : ℚ)
  have hdetA : A.det = ((intCode.mat N q.1).det : ℚ) := (RingHom.map_det _ _).symm
  have hx : ∀ k : Fin N, toRat (qg (cramerE N q) k) = Matrix.cramer A bv k / A.det := by
    intro k
    rw [cramerE, qg_range_map k.isLt, toRat_ratDiv, toRat_ratOfInt, toRat_ratOfInt]
    change ((intCode.val (intCode.det N (replaceCol k q)) : ℤ) : ℚ) /
      ((intCode.val (intCode.det N q.1) : ℤ) : ℚ) = _
    rw [intCode.val_det, intCode.val_det, Matrix.cramer_apply, hdetA,
      mat_replaceCol q hrows hlen hb k]
    congr 1
    have e : (Int.castRingHom ℚ).mapMatrix ((intCode.mat N q.1).updateCol k
        fun i => rowEnt q.2 i) = A.updateCol k bv := by
      ext a c
      by_cases hc : c = k <;> simp [A, bv, hc]
    rw [← e, ← RingHom.map_det]
    rfl
  have hA : (A.det : ℚ) ≠ 0 := by rw [hdetA]; exact_mod_cast hdet
  have hmul := congrFun (Matrix.mulVec_cramer A bv) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
  calc ∑ k : Fin N, (intCode.mat N q.1 i k : ℚ) * toRat (qg (cramerE N q) k)
      = (∑ k : Fin N, A i k * Matrix.cramer A bv k) / A.det := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hx k]
        simp [A, mul_div_assoc]
    _ = bv i := by rw [hmul]; field_simp

/-! ### The candidate vertices -/

/-- **Candidate vertices of a list of constraints.** For a natural number $N$ and a list of integer
constraints $(a, \beta)$, each with exactly $N$ coefficients, the list of the rational vectors of
length $N$ that Cramer's rule yields for the systems $a \cdot x = \beta$ of the $N$-tuples of
constraints of the list with nonzero determinant, restricted to those that satisfy
$\sum_{j < N} a_j x_j \le \beta$ for every constraint of the list. For other lists, coefficients
past the first $N$ are ignored and missing ones count as $0$, but the numerator for coordinate $j$
then has the right-hand side in place of the $j$-th coefficient only in the constraints that have
one, so that the vectors need not solve these systems. -/
@[no_expose] noncomputable def vertexList (N : ℕ) (rows : List Row) : List (List RatEnc) :=
  (((List.replicate N rows).sections.filter fun S =>
    !decide ((intCode.det N (S.map Prod.fst)).1 = 0)).map
      fun S => cramerE N (S.map Prod.fst, S.map Prod.snd)).filter fun v => satQ N (rows, v)

/-- **Listing the candidate vertices is polynomial-time.** For a fixed natural number $N$, the map
`vertexList N` is polynomial-time computable. It sends a list of integer constraints with exactly
$N$ coefficients each to the list of its candidate vertices. -/
theorem isPolyTime_vertexList (N : ℕ) : IsPolyTime (vertexList N) := by
  have hf : IsPolyTime fun S : List Row => S.map Prod.fst :=
    polyListMap (g := fun p : Bool × Row => p.2.1) (const true) polyId (snd.comp fst)
  have hs : IsPolyTime fun S : List Row => S.map Prod.snd :=
    polyListMap (g := fun p : Bool × Row => p.2.2) (const true) polyId (snd.comp snd)
  have hdet : IsPolyTime (fun S : List Row => !decide ((intCode.det N (S.map Prod.fst)).1 = 0)) :=
    ((hf.comp (intCode.isPolyTime_det N)).comp (fst.comp isZero)).comp bnot
  have hcr : IsPolyTime (fun S : List Row => cramerE N (S.map Prod.fst, S.map Prod.snd)) :=
    (pair hf hs).comp (isPolyTime_cramerE N)
  have hsel : IsPolyTime (fun rows : List Row => (List.replicate N rows).sections.filter fun S =>
      !decide ((intCode.det N (S.map Prod.fst)).1 = 0)) :=
    (PolyRaw.filter_comp (exists_raw (listTuples polyId N))
      (exists_raw (snd.comp hdet))).isPolyTime
  have hcand := polyListMap (g := fun p : Bool × List Row =>
    cramerE N (p.2.map Prod.fst, p.2.map Prod.snd)) (const true) hsel (snd.comp hcr)
  exact (PolyRaw.filter_comp (p := fun rows v => satQ N (rows, v)) (exists_raw hcand)
    (exists_raw (isPolyTime_satQ N))).isPolyTime

-- The constraints of a list, as rows of reals indexed by their positions.
private noncomputable def rowsMat (N : ℕ) (rows : List Row) : Fin rows.length → Fin N → ℝ :=
  fun r j => (rowEnt (rows[r]).1 j : ℝ)

private noncomputable def rowsRhs (rows : List Row) : Fin rows.length → ℝ :=
  fun r => (decodeIntILP (rows[r]).2 : ℝ)

private theorem hPolyhedron_rowsMat (N : ℕ) (rows : List Row) :
    hPolyhedron (rowsMat N rows) (rowsRhs rows) = polyOf N rows := by
  ext x
  change (∀ r, rowsMat N rows r ⬝ᵥ x ≤ rowsRhs rows r) ↔ _
  simp only [polyOf, Set.mem_ofPred_eq, RowHolds, rowsMat, rowsRhs, dotProduct]
  constructor
  · intro h ae hae
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hae
    exact h ⟨r, hr⟩
  · intro h r
    exact h _ (List.getElem_mem _)

/-- **The polyhedron of a list of constraints is convex.** For a natural number $N$ and a list of
integer constraints $(a, \beta)$, the set of the points $x \in \mathbb{R}^N$ with
$\sum_{j < N} a_j x_j \le \beta$ for every constraint of the list, where missing coefficients count
as $0$, is convex. -/
theorem convex_polyOf (N : ℕ) (rows : List Row) : Convex ℝ (polyOf N rows) := by
  rw [← hPolyhedron_rowsMat]
  exact convex_hPolyhedron _ _

/-- **The candidate vertices span a bounded polyhedron.** Let $N$ be a natural number and consider a
list of integer constraints $(a, \beta)$, each with exactly $N$ coefficients, such that the set $P$
of the points $x \in \mathbb{R}^N$ with $a \cdot x \le \beta$ for every constraint of the list is
bounded. Then every candidate vertex of the list lies in $P$, and $P$ lies in the convex hull of the
candidate vertices. -/
theorem vertexList_spec (N : ℕ) (rows : List Row) (hshape : ∀ ae ∈ rows, ae.1.length = N)
    (hbdd : Bornology.IsBounded (polyOf N rows)) :
    (∀ v ∈ vertexList N rows, toPt N v ∈ polyOf N rows) ∧
      polyOf N rows ⊆ convexHull ℝ (toPt N '' {v | v ∈ vertexList N rows}) := by
  have hmem : ∀ v, v ∈ vertexList N rows ↔ satQ N (rows, v) = true ∧
      ∃ S ∈ (List.replicate N rows).sections, (intCode.det N (S.map Prod.fst)).1 ≠ 0 ∧
        cramerE N (S.map Prod.fst, S.map Prod.snd) = v := by
    intro v
    simp only [vertexList, List.mem_filter, List.mem_map, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨S, ⟨hS, hd⟩, rfl⟩, hsat⟩
      exact ⟨hsat, S, hS, hd, rfl⟩
    · rintro ⟨hsat, S, hS, hd, rfl⟩
      exact ⟨⟨S, ⟨hS, hd⟩, rfl⟩, hsat⟩
  refine ⟨fun v hv => (satQ_iff N rows v).1 ((hmem v).1 hv).1, ?_⟩
  rw [← hPolyhedron_rowsMat] at hbdd ⊢
  refine (subset_convexHull_basicSols _ _ hbdd).trans (convexHull_mono ?_)
  intro x hx
  obtain ⟨S, hli, htight⟩ := exists_rows_of_mem_basicSols _ _ hx
  let T : List Row := List.ofFn fun k => rows[S k]
  have hT : T ∈ (List.replicate N rows).sections :=
    mem_sections_replicate.mpr ⟨by simp [T], fun ae hae => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hae
      exact List.getElem_mem _⟩
  have hTrows : (T.map Prod.fst).length = N := by simp [T]
  have hTlen : ∀ row ∈ T.map Prod.fst, row.length = N := by
    intro row hrow
    obtain ⟨ae, hae, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hae
    exact hshape _ (List.getElem_mem _)
  have hTb : (T.map Prod.snd).length = N := by simp [T]
  -- the real matrix of the chosen rows
  have hent : ∀ k j : Fin N, ((intCode.mat N (T.map Prod.fst) k j : ℤ) : ℝ) =
      rowsMat N rows (S k) j := by
    intro k j
    simp [RingCode.mat, RingCode.entry, intCode, rowsMat, rowEnt, T]
  let M : Matrix (Fin N) (Fin N) ℝ := (intCode.mat N (T.map Prod.fst)).map (Int.castRingHom ℝ)
  have hMrow : M.row = fun k => rowsMat N rows (S k) := by
    funext k j
    simp [M, Matrix.row, hent]
  have hunit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp (hMrow ▸ hli)
  have hdetM : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp hunit |>.ne_zero
  have hdet : (intCode.mat N (T.map Prod.fst)).det ≠ 0 := by
    intro h
    apply hdetM
    rw [show M.det = (Int.castRingHom ℝ) (intCode.mat N (T.map Prod.fst)).det from
      (RingHom.map_det _ _).symm, h, map_zero]
  have hdetE : (intCode.det N (T.map Prod.fst)).1 ≠ 0 := by
    intro h
    apply hdet
    rw [← intCode.val_det, ← Int.natAbs_eq_zero]
    exact (natAbs_decodeIntILP _).trans h
  set y := cramerE N (T.map Prod.fst, T.map Prod.snd) with hy
  -- the Cramer solution is the basic solution
  have hsolve : M *ᵥ toPt N y = M *ᵥ x := by
    funext k
    have h1 := cramerE_solves (T.map Prod.fst, T.map Prod.snd) hTrows hTlen hTb hdet k
    have hb : ((rowEnt (T.map Prod.snd) k : ℚ) : ℝ) = rowsRhs rows (S k) := by
      simp [rowsRhs, rowEnt, T]
    have hMk : ∀ j, M k j = rowsMat N rows (S k) j := fun j => by simp [M, hent]
    have hR : (M *ᵥ x) k = rowsRhs rows (S k) := by
      simp only [Matrix.mulVec, dotProduct, hMk]
      exact htight k
    have hL : (M *ᵥ toPt N y) k = rowsRhs rows (S k) := by
      rw [← hb, ← h1]
      push_cast
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M, toPt, hy]
    rw [hL, hR]
  have hxy : toPt N y = x := (Matrix.mulVec_injective_iff_isUnit.mpr hunit) hsolve
  refine ⟨y, (hmem y).2 ⟨?_, T, hT, hdetE, rfl⟩, hxy⟩
  rw [satQ_iff N rows y, hxy, ← hPolyhedron_rowsMat]
  exact hx.1

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
