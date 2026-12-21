/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Godsil–McKay switching

Average within each switching cell, treating the unswitched vertices as singleton cells. Twice
this projection minus the identity is an involution. It intertwines the old and new adjacency
matrices and commutes with the all-ones matrix, so it works for the complements as well.
-/

namespace SimpleGraph

open Finset Matrix

variable {V I : Type*} [Fintype V]

/-- **Godsil–McKay switch.** Label the switching cells of a finite graph by $i$ and give the
remaining vertices the label `none`. Between a remaining vertex and a cell, toggle all edges
if that vertex sees exactly half the cell. Leave every other pair unchanged.

Sources:
- C. D. Godsil and B. D. McKay, *Constructing cospectral graphs* (1982),
  [Construction 2.1, p. 258](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf#page=2).
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
  [§1.8.3, p. 24](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=24). -/
@[expose] public noncomputable def godsilMcKaySwitch (G : SimpleGraph V) (c : V → Option I) :
    SimpleGraph V := by
  classical
  let cell (i : I) := univ.filter fun u => c u = some i
  let flip (x y : V) : Prop := ∃ i, c x = none ∧ c y = some i ∧
    2 * ((cell i).filter (G.Adj x)).card = (cell i).card
  exact { Adj := fun x y => G.Adj x y ↔ ¬(flip x y ∨ flip y x)
          symm := ⟨fun x y h => (G.adj_comm y x).trans (h.trans (not_congr or_comm))⟩
          loopless := ⟨fun x h => G.irrefl (h.mpr (by cases hx : c x <;> simp [flip, hx]))⟩ }

open Classical in
/-- **Godsil–McKay switching partition.** On a finite vertex set, vertices outside the
exceptional set are grouped into cells. Within each cell, all vertices have the same number
of neighbors in any given cell. Each exceptional vertex sees none, exactly half, or all of
each cell. A label with no vertices denotes no cell.

Sources:
- C. D. Godsil and B. D. McKay, *Constructing cospectral graphs* (1982),
  [Construction 2.1, p. 258](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf#page=2).
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
  [§1.8.3, p. 24](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=24). -/
@[expose] public def IsGodsilMcKayPartition (G : SimpleGraph V) (c : V → Option I) : Prop :=
  let S (j : I) := univ.filter fun u => c u = some j
  let d (x : V) (j : I) := ((S j).filter (G.Adj x)).card
  (∀ i j x y, c x = some i → c y = some i → d x j = d y j) ∧
    ∀ x, c x = none → ∀ i, d x i = 0 ∨ 2 * d x i = (S i).card ∨ d x i = (S i).card

private def key (c : V → Option I) (x : V) : I ⊕ V :=
  (c x).elim (.inr x) Sum.inl

open Classical in
private noncomputable def block (c : V → Option I) (x : V) := univ.filter fun u => key c u = key c x

private lemma own (c : V → Option I) (x : V) : x ∈ block c x := by classical simp [block]

open Classical in
private lemma inside (c : V → Option I) {x : V} {i : I} (hx : c x = some i) :
    block c x = univ.filter (fun y => c y = some i) := by
  classical
  ext y; cases hy : c y <;> simp [block, key, hx, hy]

private lemma outside (c : V → Option I) {x : V} (hx : c x = none) : block c x = {x} := by
  classical
  ext y; by_cases hyx : y = x
  · subst y; simp [own]
  · cases hy : c y <;> simp [block, key, hx, hy, hyx]

private noncomputable def avg (c : V → Option I) : Matrix V V ℚ := by
  classical exact of fun x u => if u ∈ block c x then ((block c x).card : ℚ)⁻¹ else 0

private lemma avg_mul (c : V → Option I) (A : Matrix V V ℚ) (x y : V) :
    (avg c * A) x y = ((block c x).card : ℚ)⁻¹ * ∑ u ∈ block c x, A u y := by
  classical simp [avg, Matrix.mul_apply, ite_mul, mul_sum]

private lemma avg_symm (c : V → Option I) : (avg c)ᵀ = avg c := by
  classical
  ext x y; by_cases he : key c x = key c y <;>
    simp [avg, block, he, Ne.symm, Matrix.transpose_apply, eq_comm]

private lemma avg_idem (c : V → Option I) : avg c * avg c = avg c := by
  classical
  ext x y; rw [avg_mul]
  have same (u) (hu : u ∈ block c x) : avg c u y = avg c x y := by
    have eq := (mem_filter.mp hu).2
    simp [avg, block, eq]
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (card_pos.mpr ⟨x, own c x⟩).ne'

open Classical in
private noncomputable abbrev cnt (G : SimpleGraph V) (S : Finset V) (x : V) :=
  (S.filter (G.Adj x)).card

open Classical in
private lemma avg_adj (G : SimpleGraph V) (c : V → Option I) (x y : V) :
    (avg c * G.adjMatrix ℚ) x y = ((block c x).card : ℚ)⁻¹ * cnt G (block c x) y := by
  classical
  simp only [avg_mul, adjMatrix_apply, G.adj_comm _ y, sum_boole, cnt]

omit [Fintype V] in
private lemma density_symm (G : SimpleGraph V) {S T : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ T) (hs : ∀ u ∈ S, cnt G T u = cnt G T x)
    (ht : ∀ v ∈ T, cnt G S v = cnt G S y) :
    (S.card : ℚ)⁻¹ * cnt G S y = (T.card : ℚ)⁻¹ * cnt G T x := by
  classical
  have dc : S.card * cnt G T x = T.card * cnt G S y := by
    apply card_mul_eq_card_mul G.Adj hs
    intro v hv
    simpa only [bipartiteBelow, cnt, G.adj_comm _ v] using ht v hv
  have hS : (S.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'
  have hT : (T.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨y,hy⟩).ne'
  field_simp; exact_mod_cast (by simpa [mul_comm] using dc.symm)

open Classical in
private noncomputable abbrev cell (c : V → Option I) (i : I) := univ.filter fun u => c u = some i

private lemma fixedInside (G : SimpleGraph V) {c : V → Option I} {x y : V} {i j : I}
    (hx : c x = some i) (hy : c y = some j) : (G.godsilMcKaySwitch c).Adj x y ↔ G.Adj x y := by
  classical simp [godsilMcKaySwitch, hx, hy]

open Classical in
private lemma across (G : SimpleGraph V) {c : V → Option I} {x y : V} {i : I}
    (hx : c x = none) (hy : c y = some i) : (G.godsilMcKaySwitch c).Adj x y ↔
      if 2 * cnt G (cell c i) x = (cell c i).card then ¬G.Adj x y else G.Adj x y := by
  classical
  by_cases h : 2 * cnt G (cell c i) x = (cell c i).card <;>
    simp_all [godsilMcKaySwitch, cell, cnt]

private lemma preserve_count (G : SimpleGraph V) (c : V → Option I) (i : I) (x : V) :
    cnt (G.godsilMcKaySwitch c) (cell c i) x = cnt G (cell c i) x := by
  classical
  cases hx : c x with
  | some j => exact congrArg card (filter_congr fun y hy => fixedInside G hx (mem_filter.mp hy).2)
  | none =>
    by_cases h : 2 * cnt G (cell c i) x = (cell c i).card
    · have eq := filter_congr (s := cell c i) fun y hy =>
        (across G hx (mem_filter.mp hy).2).trans (by rw [ite_eq_left h])
      have total := card_filter_add_card_filter_not (s := cell c i) (G.Adj x)
      dsimp only [cnt] at h ⊢; rw [eq]; omega
    · exact congrArg card (filter_congr fun y hy =>
        (across G hx (mem_filter.mp hy).2).trans (by rw [ite_eq_right h]))

open Classical in
private lemma mixed_average (G : SimpleGraph V) {c : V → Option I} (h : G.IsGodsilMcKayPartition c)
    {x y : V} {i : I} (hx : c x = some i) (hy : c y = none) :
    2 * ((cell c i).card : ℚ)⁻¹ * cnt G (cell c i) y =
      G.adjMatrix ℚ y x + (G.godsilMcKaySwitch c).adjMatrix ℚ y x := by
  classical
  let S := cell c i
  have mem : x ∈ S := mem_filter.mpr ⟨mem_univ _, hx⟩
  have pos : 0 < S.card := card_pos.mpr ⟨x, mem⟩
  have nz : (S.card : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [adjMatrix_apply, across G hy hx]
  change 2 * (S.card : ℚ)⁻¹ * cnt G S y = _
  by_cases half : 2 * cnt G S y = S.card
  · simp only [show cell c i = S from rfl, half, ite_true]
    have hr : 2 * (cnt G S y : ℚ) = S.card := by exact_mod_cast half
    by_cases edge : G.Adj y x <;> simp [edge] <;> field_simp <;> linarith
  · simp only [show cell c i = S from rfl, half, ite_false]
    rcases h.2 y hy i with zero | eq | full
    · have no := card_filter_eq_zero_iff.mp zero x mem
      simp [no, show cnt G S y = 0 from zero]
    · contradiction
    · have yes := card_filter_eq_iff.mp full x mem
      simp [yes, show cnt G S y = S.card from full]; field_simp; norm_num

open Classical in
private lemma intertwine (G : SimpleGraph V) (c : V → Option I) (h : G.IsGodsilMcKayPartition c) :
    (2 • avg c - 1) * G.adjMatrix ℚ = (G.godsilMcKaySwitch c).adjMatrix ℚ * (2 • avg c - 1) := by
  classical
  let H := G.godsilMcKaySwitch c
  have trans : H.adjMatrix ℚ * avg c = (avg c * H.adjMatrix ℚ)ᵀ := by
    rw [Matrix.transpose_mul, transpose_adjMatrix, avg_symm]
  change _ = H.adjMatrix ℚ * _
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, trans]
  ext x y
  change (2 : ℚ) • (avg c * G.adjMatrix ℚ) x y - _ =
    (2 : ℚ) • (avg c * H.adjMatrix ℚ) y x - _
  simp only [smul_eq_mul]
  cases hx : c x with
  | none =>
    rw [avg_mul, outside c hx]; simp only [card_singleton, Nat.cast_one, inv_one, sum_singleton,
      one_mul]
    cases hy : c y with
    | none =>
      rw [avg_mul, outside c hy]
      simp only [card_singleton, Nat.cast_one, inv_one, sum_singleton, one_mul]
      simp [H, adjMatrix_apply, godsilMcKaySwitch, hx, hy, G.adj_comm]
    | some j =>
      rw [avg_adj, inside c hy, preserve_count]
      have mix := mixed_average G h hy hx
      change 2 * _ * _ = G.adjMatrix ℚ x y + H.adjMatrix ℚ x y at mix
      linarith
  | some i =>
    rw [avg_adj, inside c hx]
    cases hy : c y with
    | none =>
      rw [avg_mul, outside c hy]; simp only [card_singleton, Nat.cast_one, inv_one, sum_singleton,
        one_mul]
      have mix := mixed_average G h hx hy
      have symA := (G.isSymm_adjMatrix (α := ℚ)).apply x y
      have symB := (H.isSymm_adjMatrix (α := ℚ)).apply x y
      change 2 * _ * _ = G.adjMatrix ℚ y x + H.adjMatrix ℚ y x at mix
      linarith
    | some j =>
      rw [avg_adj, inside c hy, preserve_count]
      have d := density_symm G (S := cell c i) (T := cell c j)
        (mem_filter.mpr ⟨mem_univ x, hx⟩) (mem_filter.mpr ⟨mem_univ y, hy⟩)
        (fun u hu => h.1 i j u x (mem_filter.mp hu).2 hx)
        (fun v hv => h.1 j i v y (mem_filter.mp hv).2 hy)
      have same : H.adjMatrix ℚ x y = G.adjMatrix ℚ x y := by
        simp only [adjMatrix_apply, H, fixedInside G hx hy]
      rw [same]; linarith

open Classical in
private lemma reflect_sq [DecidableEq V] (c : V → Option I) :
    (2 • avg c - 1) * (2 • avg c - 1) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, avg_idem]; abel

open Classical in
private lemma reflect_ones [DecidableEq V] (c : V → Option I) :
    (2 • avg c - 1) * (Matrix.of 1) = (Matrix.of 1) * (2 • avg c - 1) := by
  have left : avg c * Matrix.of 1 = Matrix.of 1 := by
    ext x y
    rw [avg_mul]; simp [show (block c x).card ≠ 0 from (card_pos.mpr ⟨x, own c x⟩).ne']
  have right := congrArg Matrix.transpose left
  rw [Matrix.transpose_mul, avg_symm] at right
  change Matrix.of 1 * avg c = Matrix.of 1 at right
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, left, right]

private lemma charpoly_of_involution {A B Q : Matrix V V ℚ} [DecidableEq V]
    (inv : Q * Q = 1) (inter : Q * A = B * Q) : A.charpoly = B.charpoly := by
  exact (Matrix.charpoly_eq_of_mul_eq_mul (Matrix.isUnit_det_of_left_inverse inv).ne_zero
    inter.symm).symm

open Classical in
/-- **Godsil–McKay switching preserves adjacency spectra and complementary spectra.** For any
finite simple graph with a Godsil–McKay switching partition, the switched graph has the same
adjacency characteristic polynomial as the original. Their complementary graphs also have
equal adjacency characteristic polynomials.

Sources:
- C. D. Godsil and B. D. McKay, *Constructing cospectral graphs* (1982),
  [Construction 2.1 and Theorem 2.2, pp. 258–259](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf#page=2),
  for cospectrality of the graphs and of their complements.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
  [§1.8.3, p. 24](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=24), which also states both
  conclusions. -/
public theorem IsGodsilMcKayPartition.charpoly_eq {G : SimpleGraph V} {c : V → Option I}
    (h : G.IsGodsilMcKayPartition c) :
    (G.adjMatrix ℚ).charpoly = ((G.godsilMcKaySwitch c).adjMatrix ℚ).charpoly ∧
      (Gᶜ.adjMatrix ℚ).charpoly = ((G.godsilMcKaySwitch c)ᶜ.adjMatrix ℚ).charpoly := by
  classical
  let H := G.godsilMcKaySwitch c
  let Q := 2 • avg c - 1
  have inv : Q * Q = 1 := reflect_sq c
  have inter : Q * G.adjMatrix ℚ = H.adjMatrix ℚ * Q := intertwine G c h
  refine ⟨charpoly_of_involution inv inter, charpoly_of_involution inv ?_⟩
  have compl (F : SimpleGraph V) : Fᶜ.adjMatrix ℚ = Matrix.of 1 - 1 - F.adjMatrix ℚ := by
    rw [← F.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℚ,
      F.compl_adjMatrix_eq_adjMatrix_compl ℚ]; abel
  change Q * Gᶜ.adjMatrix ℚ = Hᶜ.adjMatrix ℚ * Q
  rw [compl, compl, Matrix.mul_sub Q _ _, Matrix.mul_sub Q _ _,
    Matrix.sub_mul _ _ Q, Matrix.sub_mul _ _ Q, Matrix.mul_one, Matrix.one_mul, inter,
    show Q * Matrix.of 1 = Matrix.of 1 * Q from reflect_ones c]

open Classical in
/-- **Godsil–McKay switching preserves closed-walk counts.** For a finite simple graph with a
Godsil–McKay switching partition, switching preserves the total number of closed walks of each
length, summed over all starting vertices. A walk and its cyclic rotations are not identified.

Sources:
- C. D. Godsil and B. D. McKay, *Constructing cospectral graphs* (1982),
  [Theorem 2.2, pp. 258–259](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf#page=2),
  for the switching theorem.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
  [§1.3.3, Proposition 1.3.1, p. 14](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=14),
  identifies entries of adjacency matrix powers with walk counts; [§1.8.3, p. 24](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=24)
  gives the switching theorem. The closed-walk conclusion for this switch is proved here by
  combining these results. -/
public theorem IsGodsilMcKayPartition.closedWalks_eq {G : SimpleGraph V} {c : V → Option I}
    (h : G.IsGodsilMcKayPartition c) (k : ℕ) :
    (∑ v, Nat.card {w : G.Walk v v // w.length = k}) =
      ∑ v, Nat.card {w : (G.godsilMcKaySwitch c).Walk v v // w.length = k} := by
  classical
  let H := G.godsilMcKaySwitch c
  let Q := 2 • avg c - 1
  have he : SemiconjBy Q (G.adjMatrix ℚ) (H.adjMatrix ℚ) := intertwine G c h
  have hi : Q * Q = 1 := reflect_sq c
  let U : (Matrix V V ℚ)ˣ := ⟨Q, Q, hi, hi⟩
  have hc : (U : Matrix V V ℚ) * G.adjMatrix ℚ ^ k * (↑U⁻¹ : Matrix V V ℚ) = H.adjMatrix ℚ ^ k :=
    (Units.mul_inv_eq_iff_eq_mul U).mpr (he.pow_right k).eq
  have tr := (Matrix.trace_units_conj U (G.adjMatrix ℚ ^ k)).symm.trans (congrArg Matrix.trace hc)
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_pow_apply_eq_card_walk] at tr
  simpa only [Nat.card_eq_fintype_card] using (by exact_mod_cast tr :
    (∑ v, Fintype.card {w : G.Walk v v // w.length = k}) =
      ∑ v, Fintype.card {w : H.Walk v v // w.length = k})

end SimpleGraph
