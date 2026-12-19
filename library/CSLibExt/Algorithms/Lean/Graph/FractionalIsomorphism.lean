/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
import all CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional isomorphism and color refinement

The matrix support respects every refinement round: neighbor counts are averages of one
another in both directions, so their squared difference has zero mass. Conversely, a common
equitable coloring gives a witness uniform on the corresponding pairs of color classes.
We use the existing exact 1-WL colors and common equitable colorings, on graphs indexed by
the same finite vertex type so that Mathlib's doubly stochastic matrices apply directly.
-/

namespace SimpleGraph

open Matrix Finset
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u
variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {C : Type u} (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Color-preserving fractional isomorphism.** For two finite simple graphs on a common
vertex index type, a witness is a nonnegative matrix with row and column sums one that
intertwines their adjacency matrices. Its nonzero entries pair vertices of matching initial
colors. Giving both graphs the same constant initial color yields the ordinary notion.

Sources:
- [G. Tinhofer, *Computing* 36 (1986) (abstract, p. 285)][tinhofer1986computing], for the
  uncolored doubly stochastic intertwining condition.
- [V. Arvind, J. Köbler, G. Rattan and O. Verbitsky, arXiv:1502.01255v3
  (§6, p. 13)][arvind2015arxiv150201255] give the initial-color restriction for real matrices.
  Here the field may be any linearly ordered field. -/
@[expose] public def IsFractionalIsomorphism (g h : V → C) (X : Matrix V V K) : Prop :=
  X ∈ doublyStochastic K V ∧ G.adjMatrix K * X = X * H.adjMatrix K ∧
    ∀ i j, X i j ≠ 0 → g i = h j

variable {G H} {X : Matrix V V K}

-- For a doubly stochastic coupling, mutually averaged vectors are equal wherever
-- the coupling is positive: sum Xᵢⱼ(aᵢ-bⱼ)², and use both averaging identities.
private lemma agree_of_averages (ds : X ∈ doublyStochastic K V) (a b : V → K)
    (ha : X *ᵥ b = a) (hb : Xᵀ *ᵥ a = b) {i j} (nonzero : X i j ≠ 0) : a i = b j := by
  have avg (x) : ∑ y, X x y * b y = a x := congrFun ha x
  have avg' (y) : ∑ x, X x y * a x = b y := congrFun hb y
  have row : ∑ x, ∑ y, X x y * (a x)^2 = ∑ x, (a x)^2 := by
    simp only [← sum_mul, sum_row_of_mem_doublyStochastic ds, one_mul]
  have col : ∑ x, ∑ y, X x y * (b y)^2 = ∑ y, (b y)^2 := by
    rw [sum_comm]; simp only [← sum_mul, sum_col_of_mem_doublyStochastic ds, one_mul]
  let mid := ∑ x, ∑ y, X x y * a x * b y
  have left : mid = ∑ x, (a x)^2 := by
    dsimp [mid]; apply sum_congr rfl; intro x _
    simp_rw [mul_right_comm (X x _) (a x), ← sum_mul, avg, pow_two]
  have right : mid = ∑ y, (b y)^2 := by
    dsimp [mid]; rw [sum_comm]; simp_rw [← sum_mul, avg', pow_two]
  have cost : ∑ x, ∑ y, X x y * (a x - b y)^2 = 0 := by
    simp_rw [show ∀ x y, X x y * (a x - b y)^2 = X x y * (a x)^2 + X x y * (b y)^2 -
      (X x y * a x * b y + X x y * a x * b y) from fun x y => by ring,
      sum_sub_distrib, sum_add_distrib]
    rw [row, col]; change _ + _ - (mid + mid) = 0; rw [← left, ← right, sub_self]
  have nn (x y) := mul_nonneg (nonneg_of_mem_doublyStochastic ds (i := x) (j := y))
    (sq_nonneg (a x - b y))
  have zero := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg (fun y _ => nn x y))).mp
    cost i (mem_univ _)
  have entry := (sum_eq_zero_iff_of_nonneg (fun y _ => nn i y)).mp zero j (mem_univ _)
  have sq := (mul_eq_zero.mp entry).resolve_left nonzero
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp sq)

private abbrev flag {α : Type*} [DecidableEq α] (c : V → α) (z : α) (i : V) : K :=
  if c i = z then 1 else 0

private lemma transport {α : Type*} [DecidableEq α] {g h : V → α} (ds : X ∈ doublyStochastic K V)
    (respect : ∀ i j, X i j ≠ 0 → g i = h j) (z : α) : X *ᵥ flag h z = flag g z := by
  ext i; change ∑ j, X i j * flag (K := K) h z j = flag g z i
  have swap (j) : X i j * flag (K := K) h z j = X i j * flag g z i := by
    by_cases zero : X i j = 0
    · simp [zero]
    · simp only [flag, respect i j zero]
  simp_rw [swap]; rw [← sum_mul, sum_row_of_mem_doublyStochastic ds, one_mul]

omit [Fintype V] [DecidableEq V] [LinearOrder K] [IsStrictOrderedRing K] in
private lemma count_flag {α : Type*} [DecidableEq α] (s : Finset V) (f : V → α) (z : α) :
    ∑ v ∈ s, flag (K := K) f z v = ((s.val.map f).count z : K) := by
  simp [flag, Multiset.count_map, ← filter_val, eq_comm]

private lemma hist {α : Type*} {g h : V → α} (ds : X ∈ doublyStochastic K V)
    (respect : ∀ i j, X i j ≠ 0 → g i = h j) : univ.val.map g = univ.val.map h := by
  classical
  apply Multiset.ext.mpr; intro z
  have sums := congrArg (fun f : V → K => ∑ i, f i) (transport ds respect z)
  rw [sum_mulVec_of_mem_doublyStochastic ds] at sums
  rw [count_flag, count_flag] at sums; exact_mod_cast sums.symm

omit [DecidableEq V] [LinearOrder K] [IsStrictOrderedRing K] in
private lemma adj_counts {α : Type*} [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → α) (z : α) (i : V) : (G.adjMatrix K *ᵥ flag g z) i =
      ((neighborFeatures G g i).count z : K) := by rw [adjMatrix_mulVec_apply, count_flag]; rfl

/-- **Positive fractional matches survive every round of color refinement.** In a finite
pair of initially colored simple graphs a nonzero entry of a fractional isomorphism can
only match vertices whose exact 1-WL colors agree at every iteration.

Source: [V. Arvind, J. Köbler, G. Rattan and O. Verbitsky, arXiv:1502.01255v3
(§7, Lemma 15, pp. 14–15)][arvind2015arxiv150201255] credit Ramana,
Scheinerman and Ullman for stable-cell support of real fractional automorphisms of colored
graphs. The two-graph, every-round statement over ordered fields is proved here. -/
public theorem IsFractionalIsomorphism.wlColor_eq {g h : V → C}
    (iso : G.IsFractionalIsomorphism H g h X) (k : ℕ) (i j : V) (nz : X i j ≠ 0) :
    wlColor G g k i = wlColor H h k j := by
  classical
  induction k generalizing i j with
  | zero => exact iso.2.2 _ _ nz
  | succ k ih =>
    let l := wlColor G g k; let r := wlColor H h k
    change (l i, neighborFeatures G l i) = (r j, neighborFeatures H r j)
    congr 1
    · exact ih i j nz
    apply Multiset.ext.mpr; intro z
    have xt := transport iso.1 ih z
    have yt := transport (transpose_mem_doublyStochastic_iff.mpr iso.1)
      (fun y x h => (ih x y h).symm) z
    have tr := congrArg Matrix.transpose iso.2.1
    simp only [transpose_mul, transpose_adjMatrix] at tr
    have le : X *ᵥ (H.adjMatrix K *ᵥ flag r z) = G.adjMatrix K *ᵥ flag l z := by
      rw [mulVec_mulVec, ← iso.2.1, ← mulVec_mulVec, xt]
    have re : Xᵀ *ᵥ (G.adjMatrix K *ᵥ flag l z) = H.adjMatrix K *ᵥ flag r z := by
      rw [mulVec_mulVec, tr, ← mulVec_mulVec, yt]
    have eq := agree_of_averages iso.1 _ _ le re nz
    rw [adj_counts, adj_counts] at eq; exact_mod_cast eq

private abbrev mass {α : Type*} [DecidableEq α] (f : V → α) (z : α) := (univ.val.map f).count z

omit [DecidableEq V] in
private lemma mass_pos {α : Type*} [DecidableEq α] (f : V → α) (v : V) : 0 < mass f (f v) :=
  Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨v, mem_univ _, rfl⟩)

-- Count adjacency across two classes using symmetry. The endpoints may lie in the
-- same class too; both sides then count the same ordered incidences.
omit [DecidableEq V] [LinearOrder K] [IsStrictOrderedRing K] in
private lemma class_total {α : Type*} [DecidableEq α] (H : SimpleGraph V) [DecidableRel H.Adj]
    (r : V → α) (a b : α) (d : ℕ) (hd : ∀ x, r x = a → (neighborFeatures H r x).count b = d) :
    flag (K := K) r a ⬝ᵥ (H.adjMatrix K *ᵥ flag r b) = (mass r a : K) * d := by
  rw [dotProduct]; simp_rw [adj_counts (K := K)]
  have same (x) : flag (K := K) r a x * ((neighborFeatures H r x).count b : K) =
      flag r a x * d := by
    by_cases h : r x = a
    · rw [hd x h]
    · simp [flag, h]
  simp_rw [same]; rw [← sum_mul, count_flag]

variable {α : Type*}

/-- **Uniform fractional isomorphism from common equitable colors.** In finite simple graphs,
match a vertex only with vertices of its class in the other graph, assigning each of them the
reciprocal of the class size. A common equitable coloring makes this matrix doubly stochastic
and makes it intertwine adjacency. A color absent from both graphs receives no entries.

Source: [M. Grohe, K. Kersting, M. Mladenov and E. Selman, *Dimension Reduction via Colour
Refinement* (§4, Theorem 4.1(1), p. 8)][grohe2013dimension], for averaging on equitable classes;
[M. Grohe, K. Kersting, M. Mladenov and E. Selman, *Dimension Reduction via Colour Refinement*
(§5, proof of Theorem 5.8, p. 12)][grohe2013dimension] constructs a two-matrix
reciprocal-class-size witness under connectedness. Here a common equitable coloring suffices,
without connectedness, over any linearly ordered field. -/
public theorem fractionalIsomorphism_of_commonEquitable [DecidableEq α] {g h : V → C}
    {l r : V → α} (common : IsCommonEquitableColoring G H g h l r) :
    G.IsFractionalIsomorphism H g h (Matrix.of fun i j => if l i = r j then
      (((univ.val.map r).count (r j) : K))⁻¹ else 0) := by
  let X : Matrix V V K := Matrix.of fun i j => if l i = r j then (mass r (r j) : K)⁻¹ else 0
  change G.IsFractionalIsomorphism H g h X
  have counts (a) : mass l a = mass r a := congrArg (Multiset.count a) common.1
  have row (i j) : X i j = flag r (l i) j * (mass l (l i) : K)⁻¹ := by
    by_cases e : l i = r j <;> simp [X, flag, counts, e, eq_comm]
  have col (i j) : X i j = flag l (r j) i * (mass r (r j) : K)⁻¹ := by simp [X, flag, ite_mul]
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
  · dsimp [X]; split <;> positivity
  · simp_rw [row i]; rw [← sum_mul, count_flag, ← common.1, mul_inv_cancel₀]
    exact_mod_cast (mass_pos l i).ne'
  · simp_rw [fun i => col i j]; rw [← sum_mul, count_flag, common.1, mul_inv_cancel₀]
    exact_mod_cast (mass_pos r j).ne'
  · ext i j; rw [adjMatrix_mul_apply, mul_adjMatrix_apply]; simp_rw [fun v => col v j, row i]
    simp only [← sum_mul, count_flag]; change ((neighborFeatures G l i).count (r j) : K) * _ =
      ((neighborFeatures H r j).count (l i) : K) * _
    have equitable := IsCommonEquitableColoring.isEquitableColoring_right G H common
    have balance := dotProduct_transpose_mulVec (H.adjMatrix K) (flag r (l i)) (flag r (r j))
    rw [transpose_adjMatrix, class_total H r (l i) (r j) ((neighborFeatures G l i).count (r j))
      (fun x ex => congrArg (Multiset.count _) (common.2.2 i x ex.symm).symm),
      class_total H r (r j) (l i) ((neighborFeatures H r j).count (l i))
      (fun x ex => congrArg (Multiset.count _) (equitable x j ex))] at balance
    rw [← counts (l i)] at balance
    have a : (mass l (l i) : K) ≠ 0 := by exact_mod_cast (mass_pos l i).ne'
    have b : (mass r (r j) : K) ≠ 0 := by exact_mod_cast (mass_pos r j).ne'
    field_simp; simpa only [mul_comm] using balance
  · intro i j nz; apply common.2.1 i j; by_contra bad; exact nz (by simp [X, bad])

/-- **Tinhofer's fractional-isomorphism characterization of color refinement.** On two
finite simple graphs indexed by the same $n$ vertices, a color-preserving fractional
isomorphism exists if and only if the two multisets of 1-WL colors agree at round $k$,
for any $k\ge\max(n-1,0)$. The entries may be taken in any linearly ordered field.

Source: [H. Dell, M. Grohe and G. Rattan, *Lovász Meets Weisfeiler and Leman*
(§1, Theorem 1(ii)–(iii), p. 3)][dell2018lovasz], attributing the
uncolored real-matrix equivalence to Tinhofer. The paragraph following the theorem also
bounds the height of tree tests by $n-1$. This formulation combines the color-preserving
matrix condition with the finite-round cutoff over any linearly ordered field. -/
public theorem exists_fractionalIsomorphism_iff_wlColors (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g h : V → C) {k : ℕ} (late : Fintype.card V - 1 ≤ k) :
    (∃ X : Matrix V V K, G.IsFractionalIsomorphism H g h X) ↔ wlColors G g k = wlColors H h k := by
  classical
  constructor
  · rintro ⟨X, iso⟩; exact hist iso.1 (iso.wlColor_eq k)
  · intro same
    obtain ⟨α, l, r, common⟩ := (wlColors_eq_of_le_iff_exists_isCommonEquitableColoring G H g h
      (by simpa using late)).mp same
    exact ⟨_, fractionalIsomorphism_of_commonEquitable common⟩

/-- **Largest possible support of a fractional isomorphism.** Let two finite colored simple
graphs share a common index set of $n$ vertices, and suppose their multisets of 1-WL colors
agree at a round $k\ge\max(n-1,0)$. Then there is a rational color-preserving fractional
isomorphism $X$ with $X_{ij}>0$ exactly when vertex $i$ of the first graph and vertex $j$ of
the second have the same 1-WL color at round $k$, and $X_{ij}=0$ otherwise. Every entry at
which some real color-preserving fractional isomorphism is nonzero is also nonzero in $X$.

Sources:
- [M. Grohe, K. Kersting, M. Mladenov and E. Selman, *Dimension Reduction via Colour
  Refinement* (§4, Theorem 4.1, p. 8 and §5, proof of Theorem 5.8, p. 12)][grohe2013dimension],
  for block averaging.
- [V. Arvind, J. Köbler, G. Rattan and O. Verbitsky, arXiv:1502.01255v3 (§7, Lemma 15,
  pp. 14–15)][arvind2015arxiv150201255], for stable-cell support of fractional automorphisms,
  crediting Ramana, Scheinerman and Ullman. The single rational witness containing every real
  support is derived here. -/
public theorem exists_max_support_fractionalIsomorphism (g h : V → C) {k : ℕ}
    (late : Fintype.card V - 1 ≤ k) (same : wlColors G g k = wlColors H h k) :
    ∃ X : Matrix V V ℚ, G.IsFractionalIsomorphism H g h X ∧
      (∀ i j, 0 < X i j ↔ wlColor G g k i = wlColor H h k j) ∧
      ∀ Y : Matrix V V ℝ, G.IsFractionalIsomorphism H g h Y → ∀ i j, Y i j ≠ 0 → X i j ≠ 0 := by
  classical
  obtain ⟨Y, yiso⟩ := (exists_fractionalIsomorphism_iff_wlColors ℚ g h late).mpr same
  let l := wlColor G g k; let r := wlColor H h k
  have next : wlColors G g (k+1) = wlColors H h (k+1) := hist yiso.1 (yiso.wlColor_eq _)
  have common : IsCommonEquitableColoring G H g h l r := by
    refine ⟨same, fun _ _ eq => wlColor_eq_of_le G H g h (Nat.zero_le k) eq, ?_⟩
    intro i j eq
    obtain ⟨w, hit⟩ := exists_right_match next i
    change (r w, neighborFeatures H r w) = (l i, neighborFeatures G l i) at hit
    have rwj : r w = r j := (congrArg Prod.fst hit).trans eq
    exact (congrArg Prod.snd hit).symm.trans ((isEquitableColoring_wlColor_of_le H h late) w j rwj)
  let X : Matrix V V ℚ := Matrix.of fun i j => if l i = r j then (mass r (r j) : ℚ)⁻¹ else 0
  have support (i j) : 0 < X i j ↔ l i = r j := by
    have pos : (0 : ℚ) < mass r (r j) := by exact_mod_cast mass_pos r j
    by_cases e : l i = r j <;> simp [X, e, pos]
  exact ⟨X, fractionalIsomorphism_of_commonEquitable common, support,
    fun _ iso i j nz => ((support ..).mpr (iso.wlColor_eq k i j nz)).ne'⟩

/-- **Discrete refinement forces an ordinary isomorphism.** Suppose that at some round of
1-WL the vertices of the first of two finite colored graphs all have distinct colors. Any
color-preserving fractional isomorphism must then be the permutation matrix of a genuine
color-preserving graph isomorphism. The refinement round need not be a designated last round.

Source: [H. Dell, M. Grohe and G. Rattan, *Lovász Meets Weisfeiler and Leman*
(§1, equations (F1)–(F3), p. 3)][dell2018lovasz], for permutation
solutions as isomorphisms. The discrete-round criterion is not stated there and is proved here. -/
public theorem IsFractionalIsomorphism.exists_iso_of_injective_wlColor {g h : V → C}
    (iso : G.IsFractionalIsomorphism H g h X) {k : ℕ} (disc : Function.Injective (wlColor G g k)) :
    ∃ e : G ≃g H, (∀ i, g i = h (e i)) ∧ ∀ i j, X i j = if e i = j then 1 else 0 := by
  classical
  have col (j) : ∃ i, X i j ≠ 0 := by
    by_contra! no; have hj := sum_col_of_mem_doublyStochastic iso.1 j; simp [no] at hj
  choose p nz using col
  have unique (i j) (nonzero : X i j ≠ 0) : i = p j := disc
    ((iso.wlColor_eq k i j nonzero).trans (iso.wlColor_eq k _ j (nz j)).symm)
  have entry (i j) : X i j = if i = p j then 1 else 0 := by
    by_cases eq : i = p j
    · subst i; simp only [↓reduceIte]; rw [← sum_col_of_mem_doublyStochastic iso.1 j]
      symm; apply sum_eq_single (p j)
      · exact fun _ _ diff => by_contra (fun nonzero => diff (unique _ _ nonzero))
      · simp
    · simp [eq, show X i j = 0 from by_contra (fun nonzero => eq (unique _ _ nonzero))]
  have surj : Function.Surjective p := by
    intro i; by_contra! no
    have hr := sum_row_of_mem_doublyStochastic iso.1 i
    simp [entry, fun j => Ne.symm (no j)] at hr
  let e := (Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr surj, surj⟩).symm
  have ep (i j) : e i = j ↔ i = p j := e.eq_symm_apply.symm
  have perm (i j) : X i j = if e i = j then 1 else 0 := by simp only [entry, ep]
  have intertwine (i j) := congrFun (congrFun iso.2.1 i) j
  have reflect (i a) : H.Adj (e i) (e a) ↔ G.Adj i a := by
    have ij := intertwine i (e a)
    simp only [Matrix.mul_apply, perm, e.injective.eq_iff, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at ij
    by_cases hg : G.Adj i a <;> by_cases hh : H.Adj (e i) (e a) <;> simp_all [adjMatrix_apply]
  refine ⟨⟨e, reflect _ _⟩, fun i => iso.2.2 _ _ ?_, perm⟩
  rw [perm]; simp

end SimpleGraph
