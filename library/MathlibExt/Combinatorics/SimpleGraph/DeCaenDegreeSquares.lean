/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify

/-!
# De Caen's degree-square bound

The squared norm of a centered edge-weight array gives the slack in de Caen's inequality.
At equality the off-diagonal adjacency entries are additive in their two vertex labels.
The fact that those entries are zero or one then determines the four possible graph shapes.
-/
namespace SimpleGraph.DeCaen
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev n (V : Type*) [Fintype V] : ℤ := Fintype.card V

private abbrev scale (V : Type*) [Fintype V] : ℤ := (n V - 1) * (n V - 2)

private def row (w : V → V → ℤ) (i : V) := ∑ j, w i j

private def total (w : V → V → ℤ) := ∑ i, row w i

/-- **Centered residual on a pair of vertices.** Subtract the additive vertex contributions
from a symmetric loopless integer edge array, with denominators cleared. Put zero on the
diagonal. The grand total counts each unordered pair twice.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006), [*The sum of the squares of degrees: an
overdue assignement*, Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); residual
refinement derived here. -/
@[expose] public def residual (w : V → V → ℤ) (i j : V) : ℤ :=
  if i = j then 0 else ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) * w i j -
    ((Fintype.card V : ℤ) - 1) * ((∑ x, w i x) + (∑ x, w j x)) + ∑ x, ∑ y, w x y

private lemma off {w : V → V → ℤ} {i j : V} (ne : i ≠ j) : residual w i j = scale V * w i j -
    (n V - 1) * (row w i + row w j) + total w := by
  simp [residual, ne, row, total, scale, n]

private lemma diag (w : V → V → ℤ) (i : V) : residual w i i = 0 := by simp [residual]

private lemma sym {w : V → V → ℤ} (s : ∀ i j, w i j = w j i) (i j : V) :
    residual w i j = residual w j i := by
  by_cases e : i = j
  · subst j; rfl
  · rw [off e, off (Ne.symm e), s i j, add_comm (row w i)]

/-- **The residual has zero row sums.** For symmetric edge weights it consequently also
has zero column sums. The row assertion itself only needs a zero diagonal.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); degree-square proof by centering the complete graph's edge array. -/
public theorem residual_row (w : V → V → ℤ) (loopless : ∀ i, w i i = 0) (i : V) :
    (∑ j, residual w i j) = 0 := by
  let F : Finset V := univ.erase i
  have card : (F.card : ℤ) = n V - 1 := by
    have h := card_erase_add_one (s := univ) (mem_univ i); dsimp [F, n]; rw [card_univ] at h; omega
  have degree : (∑ j ∈ F, w i j) = row w i := by simp [F, row, loopless]
  have rows : (∑ j ∈ F, row w j) = total w - row w i :=
    eq_sub_of_add_eq (sum_erase_add univ (row w) (mem_univ i))
  have erase := sum_erase_add univ (residual w i) (mem_univ i)
  rw [diag, add_zero] at erase; rw [← erase]
  change (∑ j ∈ F, residual w i j) = 0
  have expand := sum_congr (s₁ := F) rfl (fun j m => off (w := w) (Ne.symm (mem_erase.mp m).1))
  rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, degree, rows]
  simp only [sum_const, nsmul_eq_mul, card]; dsimp [scale]; ring

/-- **Squared-residual identity for symmetric loopless weights.** Over ordered pairs, the
residual is orthogonal to both constant arrays and additive vertex arrays. Its squared norm
is therefore a multiple of an expression involving only the edge, row and grand totals.
This is an identity for signed integer weights, not a graph equality classification for weights.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); weighted sum-of-squares refinement derived here. -/
public theorem weighted_identity (w : V → V → ℤ) (s : ∀ i j, w i j = w j i) (z : ∀ i, w i i = 0) :
    let N : ℤ := Fintype.card V
    let C := (N - 1) * (N - 2)
    (∑ i, ∑ j, (residual w i j) ^ 2) = C * (C * (∑ i, ∑ j, (w i j) ^ 2) - 2 * (N - 1) * (∑ i,
      (∑ j, w i j) ^ 2) + (∑ i, ∑ j, w i j) ^ 2) := by
  let c := scale V; let a := n V - 1; let d := row w; let t := total w; let R := residual w
  -- The constant and vertex-additive terms vanish against the centered residual.
  have rd : (∑ i, ∑ j, d i * R i j) = 0 := by
    simp only [← mul_sum, R, residual_row w z, mul_zero, sum_const_zero]
  have dr : (∑ i, ∑ j, d j * R i j) = 0 := by rw [sum_comm]; simpa only [R, sym s] using rd
  have edge (i j : V) : R i j ^ 2 = c * (w i j * R i j) - a * (d i * R i j) - a *
    (d j * R i j) + t * R i j := by
    by_cases e : i = j
    · subst j; simp [R, diag]
    · have h := off (w := w) e
      change R i j = c * w i j - a * (d i + d j) + t at h; linear_combination R i j * h
  have wd : (∑ i, ∑ j, d i * w i j) = ∑ i, d i ^ 2 := by
    simp only [← mul_sum]; apply sum_congr rfl; intro i _; change d i * d i = _; ring
  have dw : (∑ i, ∑ j, d j * w i j) = ∑ i, d i ^ 2 := by rw [sum_comm]; simpa only [s] using wd
  have ww : (∑ i, ∑ j, w i j) = t := rfl
  have dot (i j : V) : w i j * R i j = c * (w i j) ^ 2 - a * (d i * w i j) - a *
    (d j * w i j) + t * w i j := by
    by_cases e : i = j
    · subst j; simp [z]
    · have h := off (w := w) e
      change R i j = c * w i j - a * (d i + d j) + t at h; linear_combination w i j * h
  change (∑ i, ∑ j, R i j ^ 2) = c * (c * (∑ i, ∑ j, (w i j) ^ 2) - 2 * a * (∑ i, d i ^ 2) + t ^ 2)
  have rz (i : V) : (∑ j, R i j) = 0 := residual_row w z i
  have wz (i : V) : (∑ j, w i j) = d i := rfl
  simp_rw [edge]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, dr, rz, mul_zero, sub_zero, add_zero]
  simp_rw [dot]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, dw, ww]
  simp only [wz]
  ring_nf

/-- **Sum of squared vertex degrees.** Equivalently this counts the walks of length two
with ordered endpoints: at a middle vertex each of its two incident steps has `degree`
choices independently, including the backtracking choice.

Source: Nikiforov, [§1, pp. 1–2](https://arxiv.org/pdf/math/0608660v2#page=1), the objective defining `f(n,m)`. -/
@[expose] public def squares (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := ∑ i, G.degree i ^ 2

/-- **De Caen slack with denominators cleared.** The right side of the bound minus its
left side is computed in the integers, so nonnegativity is substantive rather than a
consequence of truncated natural subtraction. Here `m` counts unordered edges.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2). -/
@[expose] public def defect (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  let N : ℤ := Fintype.card V
  let m : ℤ := G.edgeFinset.card
  m * (2 * m + (N - 1) * (N - 2)) - (N - 1) * squares G

private def bit (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℤ := if G.Adj i j then 1 else 0

omit [DecidableEq V] in
private lemma bit_row (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : row
    (bit G) i = G.degree i := by
  simp [row, bit, SimpleGraph.degree, neighborFinset_eq_filter]

omit [Fintype V] [DecidableEq V] in
private lemma bit_sym (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    bit G i j = bit G j i := by
  simp only [bit, G.adj_comm i j]

omit [Fintype V] [DecidableEq V] in
private lemma bit_z (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : bit G i i = 0 := by
  simp [bit]

omit [Fintype V] [DecidableEq V] in
private lemma bit_sq (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    bit G i j ^ 2 = bit G i j := by
  by_cases e : G.Adj i j <;> simp [bit, e]

omit [DecidableEq V] in
private lemma bit_total (G : SimpleGraph V) [DecidableRel G.Adj] : total (bit G) = 2 *
    (G.edgeFinset.card : ℤ) := by
  unfold total; simp_rw [bit_row]; exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma bit_energy (G : SimpleGraph V) [DecidableRel G.Adj] : (∑ i, ∑ j, residual
    (bit G) i j ^ 2) = 2 * scale V * defect G := by
  have h := weighted_identity (bit G) (bit_sym G) (bit_z G); simp only [bit_sq] at h
  change _ = scale V * (scale V * total (bit G) - 2 * (n V - 1) * (∑ i, row (bit G) i ^ 2) + total
    (bit G) ^ 2) at h
  rw [h, bit_total]; simp_rw [bit_row]; dsimp [defect, squares, scale, n]; push_cast; ring

private lemma energy_z {G : SimpleGraph V} [DecidableRel G.Adj] : (∑ i, ∑ j, residual
    (bit G) i j ^ 2) = 0 ↔ ∀ i j, residual (bit G) i j = 0 := by
  constructor
  · intro h i j
    have rowz := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg (residual
      (bit G) i j)))).mp h i (mem_univ i)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (residual (bit G) i j))).mp rowz j
      (mem_univ j)
    exact (by simpa using z)
  · intro h; simp [h]

omit [DecidableEq V] in
private lemma scale_pos (large : 2 < Fintype.card V) : 0 < scale V := by
  apply mul_pos <;> dsimp [n] <;> omega

omit [DecidableEq V] in
private lemma small_defect (G : SimpleGraph V) [DecidableRel G.Adj] (size : Fintype.card V = 2) :
    defect G = 0 := by
  have d (i : V) : G.degree i ^ 2 = G.degree i := by
    have bd := G.degree_lt_card_verts i; rw [size] at bd; interval_cases G.degree i <;> decide
  have sq : squares G = 2 * G.edgeFinset.card := by
    simp only [squares, d, G.sum_degrees_eq_twice_card_edges]
  have edge := G.card_edgeFinset_le_card_choose_two
  rw [size] at edge; change G.edgeFinset.card ≤ 1 at edge
  unfold defect; rw [sq, size]; interval_cases G.edgeFinset.card <;> decide

/-- **Exact residual certificate for de Caen's inequality.** For each ordered pair,
evaluate the residual on the zero-one adjacency array. The sum of its squares is exactly
`2(n−1)(n−2)` times the integer slack. For `n>2` it detects equality vertex pair by vertex
pair; the multiplier is zero when `n=2`.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); exact decomposition derived here. -/
public theorem defect_identity (G : SimpleGraph V) [DecidableRel G.Adj] : (∑ i, ∑ j, residual
    (fun a b => if G.Adj a b then 1 else 0) i j ^ 2) =
      2 * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 2) * defect G := by
  change (∑ i, ∑ j, residual (bit G) i j ^ 2) = _; rw [bit_energy]; dsimp [scale, n]; ring

omit [DecidableEq V] in
/-- **Nonnegativity of de Caen's integer slack.** A finite simple graph of order at least
two satisfies the bound. The two-vertex case is checked independently of the vanishing
scale in the residual identity.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2). -/
public theorem defect_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (size :
    2 ≤ Fintype.card V) : 0 ≤ defect G := by
  classical
  rcases size.eq_or_lt with e | lt; · rw [small_defect G e.symm]
  have pos := scale_pos lt
  have sum := sum_nonneg (s := univ) (fun i (_ : i ∈ univ) => sum_nonneg (s :=
    univ) (fun j _ => sq_nonneg (residual (bit G) i j)))
  rw [bit_energy G] at sum; exact nonneg_of_mul_nonneg_right sum (by positivity)

omit [DecidableEq V] in
/-- **De Caen's degree-square inequality.** For an `n`-vertex, `m`-edge simple graph of
order at least two, `(n−1)∑d(v)² ≤ m(2m+(n−1)(n−2))`. All quantities in this statement
are natural counts, with no division, orientation, or regularity assumptions.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2). -/
public theorem degree_square_bound (G : SimpleGraph V) [DecidableRel G.Adj] (size :
    2 ≤ Fintype.card V) :
    (Fintype.card V - 1) * squares G ≤ G.edgeFinset.card * (2 * G.edgeFinset.card +
      (Fintype.card V - 1) * (Fintype.card V - 2)) := by
  classical
  have h := defect_nonneg G size; unfold defect at h; have s1 : 1 ≤ Fintype.card V := by omega
  zify [s1, size]; change _ ≤ _; dsimp only at h; linarith

/-- **Four-point balance of the adjacency bits.** Re-pairing four distinct labels does not
change the number of edges in the two pairs. Quantifying over all orders compares all three
pairings. Isolated vertices count as labels just like all other vertices.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); equality test derived here from the residual identity. -/
@[expose] public def FourPoint (G : SimpleGraph V) [DecidableRel G.Adj] := ∀ a b c d :
    V, [a, b, c, d].Nodup → ((if G.Adj a b then 1 else 0) : ℤ) + (if G.Adj c d then 1 else 0) =
      (if G.Adj a c then 1 else 0) + (if G.Adj b d then 1 else 0)

private lemma zero_four {G : SimpleGraph V} [DecidableRel G.Adj] (big : 2 < Fintype.card V)
    (zero : ∀ i j, residual (bit G) i j = 0) : FourPoint G := by
  intro a b c d nd
  have eqn {u v : V} (ne : u ≠ v) : scale V * bit G u v =
    (n V - 1) * (row (bit G) u + row (bit G) v) - total (bit G) := by
    have h := zero u v; rw [off ne] at h; linarith
  have nd' := nd; simp only [List.nodup_cons, List.mem_cons, not_or] at nd'
  change bit G a b + bit G c d = bit G a c + bit G b d
  apply mul_left_cancel₀ (scale_pos big).ne'
  rw [mul_add, mul_add, eqn _, eqn _, eqn _, eqn _] <;> first | ring | tauto

omit [Fintype V] [DecidableEq V] in
private lemma wedge {G : SimpleGraph V} (live : G ≠ ⊥) (incomplete : G ≠ ⊤) : ∃ a b c :
    V, G.Adj a c ∧ ¬G.Adj b c ∧ b ≠ c := by
  classical
  by_contra! none
  have spread {u v : V} (e : G.Adj u v) {b : V} (ne : b ≠ v) : G.Adj b v := by
    by_contra no; exact ne (none u b v e no)
  obtain ⟨x, y, ed⟩ : ∃ x y, G.Adj x y := by by_contra! no; exact live (by ext x y; simp [no])
  apply incomplete; ext u v; change G.Adj u v ↔ u ≠ v; refine ⟨fun e => e.ne, ?_⟩; intro uv
  by_cases vy : v = y; · subst v; exact spread ed uv
  exact spread (spread ed vy).symm uv

omit [Fintype V] [DecidableEq V] in
private lemma bit_one {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    bit G x y = 1 ↔ G.Adj x y := by
  simp [bit]

omit [Fintype V] [DecidableEq V] in
private lemma bit_zero {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    bit G x y = 0 ↔ ¬G.Adj x y := by
  simp [bit]

omit [Fintype V] [DecidableEq V] in
private lemma bit_bounds (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0 ≤ bit G x y ∧ bit G x y ≤ 1 := by
  by_cases e : G.Adj x y <;> simp [bit, e]

/-- **Extremal shapes on the given labels.** The graph is empty, complete, a spanning
star centered at some vertex, or the complement of such a star (a clique with one isolated
vertex). These alternatives need not be distinct for small vertex sets.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); equality classification derived here,
not the fixed-edge-count maximum. -/
@[expose] public def Extremal (G : SimpleGraph V) := G = ⊥ ∨ G = ⊤ ∨ ∃ v :
    V, G = starGraph v ∨ G = (starGraph v)ᶜ

omit [Fintype V] [DecidableEq V] in
private lemma shape_of_four {G : SimpleGraph V} [DecidableRel G.Adj] (four : FourPoint G) :
    Extremal G := by
  classical
  by_cases empty : G = ⊥; · exact Or.inl empty
  by_cases full : G = ⊤; · exact Or.inr (Or.inl full)
  obtain ⟨a, b, c, ac, bc, bne⟩ := wedge empty full; have ab : a ≠ b := fun eq => bc (eq ▸ ac)
  -- A single mismatch at c propagates to every vertex outside the pair a, b.
  have outside (z : V) (za : z ≠ a) (zb : z ≠ b) : G.Adj a z ∧ ¬G.Adj b z := by
    by_cases zc : z = c; · simpa [zc] using And.intro ac bc
    have h := four a c z b (by simp [ab, ac.ne, za.symm, zb, Ne.symm zc, bne.symm])
    change bit G a c + bit G z b = bit G a z + bit G c b at h
    rw [bit_one.mpr ac, bit_sym G z b, bit_sym G c b, bit_zero.mpr bc] at h
    have bound := bit_bounds G a z; have bound' := bit_bounds G b z
    exact ⟨bit_one.mp (by omega), bit_zero.mp (by omega)⟩
  -- Every remaining pair has the bit opposite to the bit on a, b.
  have pair {x y : V} (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (xy : x ≠ y) : bit G x y + bit G a b = 1 := by
    have h := four x y a b (by simp [xa, xb, ya, yb, xy, ab])
    change bit G x y + bit G a b = bit G x a + bit G y b at h
    rw [bit_sym G x a, bit_sym G y b, bit_one.mpr (outside x xa xb).1, bit_zero.mpr
      (outside y ya yb).2] at h
    simpa using h
  have edges {x y : V} (xy : x ≠ y) : G.Adj x y ↔ (if G.Adj a b then x = a ∨ y = a else x ≠ b ∧
    y ≠ b) := by
    by_cases xa : x = a <;> by_cases xb : x = b <;> by_cases ya : y = a <;> by_cases yb : y = b
    all_goals
      try subst x
      try subst y
      simp_all only [or_true, and_true, ne_eq, not_true_eq_false, and_false, or_false,
        not_false_eq_true]
    all_goals first
      | split_ifs <;> grind [G.adj_comm]
      | have k := pair xa xb ya yb xy
        split_ifs <;> simp_all [bit]
  right; right; by_cases e : G.Adj a b
  · refine ⟨a, Or.inl ?_⟩; ext x y; by_cases ne : x = y; · subst y; simp
    rw [edges ne, starGraph_adj]; simp [e, ne]
  · refine ⟨b, Or.inr ?_⟩; ext x y; by_cases ne : x = y; · subst y; simp
    rw [edges ne, compl_adj, starGraph_adj]; simp [e, ne, not_or]

private lemma residual_additive {w : V → V → ℤ} (z : ∀ i, w i i = 0) (f : V → ℤ) (add :
    ∀ i j, i ≠ j → 2 * w i j = f i + f j) (i j : V) : residual w i j = 0 := by
  let t := ∑ x, f x
  have rowEq (i : V) : 2 * row w i = (n V - 2) * f i + t := by
    have card := card_erase_add_one (s := univ) (mem_univ i); rw [card_univ] at card
    have val : ((univ.erase i).card : ℤ) = n V - 1 := by dsimp [n]; omega
    have sr := sum_erase_add univ (w i) (mem_univ i); rw [z, add_zero] at sr
    have fs := sum_erase_add univ f (mem_univ i); change _ + _ = t at fs
    change 2 * (∑ j, w i j) = _; rw [← sr, mul_sum]; calc
      (∑ j ∈ univ.erase i, 2 * w i j) = ∑ j ∈ univ.erase i, (f i + f j) :=
        sum_congr rfl (fun j h => add i j (Ne.symm (mem_erase.mp h).1))
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, val]; linear_combination fs
  have totalEq : 2 * total w = 2 * (n V - 1) * t := by
    unfold total
    rw [mul_sum]
    simp_rw [rowEq]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
    change (n V - 2) * t + n V * t = _; ring
  by_cases e : i = j; · subst j; exact diag ..
  rw [off e]; dsimp [scale]
  have v : 2 * ((n V - 1) * (n V - 2) * w i j - (n V - 1) * (row w i + row w j) + total w) = 0 := by
    linear_combination (n V - 1) * (n V - 2) * (add i j e) - (n V - 1) * (rowEq i) - (n V - 1) *
      (rowEq j) + totalEq
  omega

omit [Fintype V] [DecidableEq V] in
private lemma extremal_additive {G : SimpleGraph V} [DecidableRel G.Adj] (shape : Extremal G) :
    ∃ f : V → ℤ, ∀ i j, i ≠ j → 2 * bit G i j = f i + f j := by
  classical
  obtain em | fu | ⟨v, st | co⟩ := shape
  · exact ⟨fun _ => 0, fun i j _ => by simp [bit, em]⟩
  · exact ⟨fun _ => 1, fun i j ne => by simp [bit, fu, ne]⟩
  · refine ⟨fun i => if i = v then 2 else 0, ?_⟩
    intro i j ne; by_cases a : i = v <;> by_cases b : j = v <;> simp_all [bit, starGraph_adj]
  · refine ⟨fun i => if i = v then - 1 else 1, ?_⟩
    intro i j ne
    by_cases a : i = v <;> by_cases b : j = v <;> simp_all [bit, starGraph_adj, compl_adj]

omit [DecidableEq V] in
private lemma small_four (G : SimpleGraph V) [DecidableRel G.Adj] (small : Fintype.card V < 4) :
    FourPoint G := by
  intro a b c d nd
  have size := nd.length_le_card
  change 4 ≤ Fintype.card V at size
  omega

omit [DecidableEq V] in
/-- **Equality in de Caen's bound.** For every graph on at least two vertices the slack
vanishes exactly for an empty graph, a complete graph, a spanning star, or a clique on all
but one vertex with that vertex isolated. The center or isolated vertex is a label of the
original graph: no choice of a relabeling is required.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); equality cases derived here. -/
public theorem equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (size :
    2 ≤ Fintype.card V) : defect G = 0 ↔ Extremal G := by
  classical
  rcases size.eq_or_lt with eq | big
  · exact ⟨fun _ => shape_of_four (small_four G (by omega)), fun _ => small_defect G eq.symm⟩
  constructor
  · intro h
    apply shape_of_four; apply zero_four big; apply energy_z.mp; rw [bit_energy, h, mul_zero]
  · intro sh; obtain ⟨f, hf⟩ := extremal_additive sh
    have zero := energy_z.mpr (residual_additive (bit_z G) f hf)
    rw [bit_energy] at zero
    exact (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by decide) (scale_pos big).ne')

omit [DecidableEq V] in
/-- **Four-vertex certificate for strict inequality.** Equality is equivalent to balance
on every four distinct vertices. Thus a failed balance test witnesses a strict bound. At
orders two and three the four-vertex condition is vacuous and every graph attains equality.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); local equality criterion derived here. -/
public theorem equality_iff_four (G : SimpleGraph V) [DecidableRel G.Adj] (size :
    2 ≤ Fintype.card V) : defect G = 0 ↔ FourPoint G := by
  classical
  refine ⟨?_, fun four => (equality_iff G size).mpr (shape_of_four four)⟩
  intro h; rcases size.eq_or_lt with eq | big
  · exact small_four G (by omega)
  · apply zero_four big; apply energy_z.mp; rw [bit_energy, h, mul_zero]

/-- **Complement invariance of the slack.** Graph complementation preserves the entire
integer difference between the two sides, not just whether it is zero. In particular a
strict example and its complement miss the bound by the same amount. Since a complement
degree is $n-1-d(v)$, its degree-square sum minus the original sum is
$n(n-1)^2-4m(n-1)$, where $m$ counts edges of the original graph.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2), for the bound.
The display after Eq. (7) prints the opposite sign for the change in the maximum when passing
to the complementary edge count. The identity here follows directly from complement degrees. -/
public theorem defect_compl (G : SimpleGraph V) [DecidableRel G.Adj] : defect Gᶜ = defect G := by
  let N := n V; let k := N - 1; let m : ℤ := G.edgeFinset.card; let mc : ℤ := Gᶜ.edgeFinset.card
  let d (i : V) : ℤ := G.degree i; let dc (i : V) : ℤ := Gᶜ.degree i
  have comp (i : V) : dc i = k - d i := by
    have lt := G.degree_lt_card_verts i; dsimp [dc, k, N, n, d]; rw [degree_compl]; omega
  have hsum : (∑ i, d i) = 2 * m := by
    dsimp [d, m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have csum : (∑ i, dc i) = 2 * mc := by
    dsimp [dc, mc]; exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
  have counts : 2 * mc = N * k - 2 * m := by
    rw [← csum]; simp only [comp, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hsum]; rfl
  have sq (i : V) : dc i ^ 2 = k ^ 2 - 2 * k * d i + d i ^ 2 := by rw [comp]; ring
  have sqc : (squares Gᶜ : ℤ) = N * k ^ 2 - 2 * k * (2 * m) + squares G := by
    unfold squares
    push_cast
    change (∑ i, dc i ^ 2) = _
    simp only [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul,
      card_univ]
    rfl
  -- Eliminate both complement counts without dividing the handshake identities by two.
  change mc * (2 * mc + k * (N - 2)) - k * squares Gᶜ = m * (2 * m + k * (N - 2)) - k * squares G
  dsimp only [k] at counts sqc ⊢
  linear_combination (mc - m + (N - 1) ^ 2) * counts - (N - 1) * sqc

omit [DecidableEq V] in
/-- **Sharp cases of the natural counting inequality.** Equality between the two explicit
edge-count expressions holds precisely for the four extremal shapes. Thus the universal
bound is attained, without asserting it is the optimum for every prescribed edge count.

Source: D. de Caen, *An upper bound on the sum of squares of degrees in a graph*, Discrete Math. 185
(1998), 245–248 (not read; unverified); Nikiforov (2006),
[Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); equality classification derived
here. -/
public theorem degree_square_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (size : 2 ≤ Fintype.card V) :
    (Fintype.card V - 1) * squares G = G.edgeFinset.card *
      (2 * G.edgeFinset.card + (Fintype.card V - 1) * (Fintype.card V - 2)) ↔ Extremal G := by
  rw [← equality_iff G size]; unfold defect; dsimp only
  have one : 1 ≤ Fintype.card V := by omega
  zify [one, size]; omega

omit [DecidableEq V] in
/-- **A four-label witness of a strict bound.** A positive slack is equivalent to the
existence of four distinct labels for which two ways of pairing them give different edge
counts. This tests the failure of equality, not the size of the slack.

Source: Nikiforov, [Eq. (5), p. 2](https://arxiv.org/pdf/math/0608660v2#page=2); obstruction derived here. -/
public theorem strict_iff_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (size : 2 ≤ Fintype.card V) : 0 < defect G ↔ ∃ a b c d : V, [a, b, c, d].Nodup ∧
      ((if G.Adj a b then 1 else 0) : ℤ) + (if G.Adj c d then 1 else 0) ≠
        (if G.Adj a c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
  classical
  have pos : 0 < defect G ↔ defect G ≠ 0 := (defect_nonneg G size).lt_iff_ne.trans ne_comm
  rw [pos, ne_eq, equality_iff_four G size]; simp only [FourPoint, not_forall, exists_prop]

end SimpleGraph.DeCaen
