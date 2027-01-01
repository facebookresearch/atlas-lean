/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import MathlibExt.Probability.MarkovChain.AdditiveDrift
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed forests and absorption probabilities

Write the states as a disjoint union of interior states and boundary states. A random map
chooses one outgoing edge independently at each interior state. Conditional on these choices
forming a forest, its root as seen from a given state has the boundary hitting distribution.
The determinant and column-replacement identities below also allow signed and formal weights.
-/

namespace MarkovForest

open Finset Matrix Filter
open scoped Topology

variable {I B K : Type*}

/-- **Root reached by an outgoing-edge assignment.** Each interior vertex chooses a successor
in the interior or on the boundary. A vertex leads to $b$ if its chosen edges give a finite
path ending at the boundary vertex $b$.

Source: J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant
of a Markov chain*, [§1, pp. 2–4, (1.6), (1.9)](https://arxiv.org/pdf/1603.09017v3#page=3). -/
public inductive FlowsTo (f : I → I ⊕ B) (b : B) : I → Prop where
  | exit {i} : f i = .inr b → FlowsTo f b i
  | step {i j} : f i = .inl j → FlowsTo f b j → FlowsTo f b i

/-- **Forest rooted on the boundary.** Every interior vertex reaches a boundary vertex;
there is no outgoing edge to choose at a boundary vertex. On a finite state space this
excludes every directed cycle in the interior, including loops.

Source: Pitman and Tang, [§1, pp. 2–3, Theorem 1.2](https://arxiv.org/pdf/1603.09017v3#page=3). -/
@[expose] public def IsRooted (f : I → I ⊕ B) : Prop := ∀ i, ∃ b, FlowsTo f b i

private lemma flows_left {f : I → I ⊕ B} {b : B} {i j : I} (e : f i = .inl j) :
    FlowsTo f b i ↔ FlowsTo f b j := by
  refine ⟨fun h ↦ ?_, .step e⟩
  cases h with
  | exit h => simp [e] at h
  | step h t => rw [e] at h; exact (Sum.inl.inj h).symm ▸ t

private lemma flows_right {f : I → I ⊕ B} {b c : B} {i : I} (e : f i = .inr c) :
    FlowsTo f b i ↔ c = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ .exit (h ▸ e)⟩
  cases h with
  | exit h => simpa [e] using h
  | step h _ => simp [e] at h

private lemma no_escape {f : I → I ⊕ B} {C : I → Prop}
    (closed : ∀ i, C i → ∃ j, f i = .inl j ∧ C j) {b i} (h : FlowsTo f b i) : ¬ C i := by
  induction h with
  | exit e => intro hi; obtain ⟨_, hj, _⟩ := closed _ hi; simp [e] at hj
  | step e _ ih =>
    intro hi; obtain ⟨j, hj, cj⟩ := closed _ hi; rw [e] at hj
    exact ih ((Sum.inl.inj hj).symm ▸ cj)

variable [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B] [CommRing K]

/-- **Weight of a successor assignment.** Multiply the weights of its chosen edges, one
for each interior vertex. For independent stochastic rows this is the probability of the map.

Source: Pitman and Tang, [§1, pp. 2–3, (1.4)](https://arxiv.org/pdf/1603.09017v3#page=3). -/
@[expose] public def mapWeight (w : I → I ⊕ B → K) (f : I → I ⊕ B) : K := ∏ i, w i (f i)

/-- **Grounded outgoing Laplacian.** Its diagonal counts the total outgoing edge weight,
then the entire interior-to-interior weight matrix is subtracted. Thus loops cancel; for
stochastic rows the matrix is $I-P_{II}$.

Source: Pitman and Tang, [§1, p. 3, Theorem 1.2](https://arxiv.org/pdf/1603.09017v3#page=3),
for stochastic weights. This definition also allows weights in any commutative ring. -/
@[expose] public def grounded (w : I → I ⊕ B → K) : Matrix I I K :=
  diagonal (fun i ↦ ∑ s, w i s) - of (fun i j ↦ w i (.inl j))

private def edgeRow (i : I) (s : I ⊕ B) (j : I) : K :=
  (if i = j then 1 else 0) - (if s = .inl j then 1 else 0)

private abbrev rows (f : I → I ⊕ B) : Matrix I I K := of fun i ↦ edgeRow i (f i)

omit [Fintype B] in
private lemma row_action (f : I → I ⊕ B) (v : I → K) (i : I) :
    (rows f *ᵥ v) i = v i - (f i).elim v (fun _ ↦ 0) := by
  classical
  cases h : f i with
  | inl j => simp [rows, edgeRow, mulVec, dotProduct, h, sub_mul, sum_sub_distrib, ite_mul]
  | inr b => simp [rows, edgeRow, mulVec, dotProduct, h, ite_mul]

omit [Fintype B] in
open Classical in
private lemma det_rows (f : I → I ⊕ B) : (rows f : Matrix I I K).det =
    if IsRooted f then 1 else 0 := by
  classical
  by_cases forest : IsRooted f
  · rw [ite_eq_left forest, ← Matrix.det_transpose, Matrix.det_apply', sum_eq_single 1]
    · have noLoop (i : I) : f i ≠ .inl i := by
        intro e; obtain ⟨b, hb⟩ := forest i
        exact no_escape (C := fun j ↦ j = i) (fun j hj ↦ ⟨j, by simpa [hj] using e, hj⟩) hb rfl
      simp [rows, edgeRow, noLoop]
    · intro σ _ ne
      suffices bad : ∃ i, (rows f : Matrix I I K) i (σ i) = 0 by
        obtain ⟨i, hi⟩ := bad
        rw [Finset.prod_eq_zero (mem_univ i) (by exact hi), mul_zero]
      by_contra! nz
      have closed (i : I) (hi : σ i ≠ i) : ∃ j, f i = .inl j ∧ σ j ≠ j := by
        refine ⟨σ i, ?_, fun eq ↦ hi (σ.injective eq)⟩
        by_contra notEdge
        exact nz i (by simp [rows, edgeRow, Ne.symm hi, notEdge])
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by simpa [Equiv.ext_iff] using ne
      obtain ⟨_, hb⟩ := forest i
      exact no_escape closed hb hi
    · simp
  · rw [ite_eq_right forest]
    obtain ⟨i, hi⟩ := not_forall.mp forest
    let v (j : I) : K := if ∃ b, FlowsTo f b j then 0 else 1
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := i)
    · ext j; rw [row_action]; cases e : f j with
      | inl k => simp [v, flows_left e]
      | inr b => simp [v, show ∃ c, FlowsTo f c j from ⟨b, .exit e⟩]
    · simp [v, hi]

omit [DecidableEq B] in
private lemma row_expand (w : I → I ⊕ B → K) (g : I → I ⊕ B → I → K) :
    (of fun i ↦ ∑ s, w i s • g i s).det =
      ∑ f : I → I ⊕ B, mapWeight w f * (of fun i ↦ g i (f i)).det := by
  let D := (Matrix.detRowAlternating (n := I) (R := K)).toMultilinearMap
  change D (fun i ↦ ∑ s, w i s • g i s) = _
  rw [D.map_sum]; apply sum_congr rfl; intro f _
  exact D.map_smul_univ _ _

private lemma weighted_row (w : I → I ⊕ B → K) (i j : I) :
    (∑ s, w i s * edgeRow i s j) = grounded w i j := by
  simp [edgeRow, grounded, mul_sub, mul_ite, sum_sub_distrib, Matrix.diagonal_apply]

omit [DecidableEq B] in
open Classical in
/-- **Directed matrix-forest determinant.** The determinant of the grounded outgoing
Laplacian is the sum of the weights of all forests whose roots are the boundary. Both the
interior and the boundary may be empty; no positivity or connectivity is required.

Sources:
- Chebotarev and Shamis, [*Matrix-Forest Theorems*, Appendix, Lemma 3, p. 7](https://arxiv.org/pdf/math/0602575v2#page=7), credit Fiedler and Sedláček for the prescribed-root minor. Their forests point away from the roots; reversing the edges gives the outgoing convention.
- Pitman and Tang, [Theorem 1.2, (1.4)](https://arxiv.org/pdf/1603.09017v3#page=3) and [Theorem 4.1, (4.1)](https://arxiv.org/pdf/1603.09017v3#page=14), state the stochastic and nonnegative weighted versions. The determinant identity here is over a commutative ring. -/
public theorem det_grounded_eq_forest_sum (w : I → I ⊕ B → K) : (grounded w).det =
    ∑ f : I → I ⊕ B, if IsRooted f then mapWeight w f else 0 := by
  classical
  have e : grounded w = of (fun i ↦ ∑ s, w i s • edgeRow i s) := by
    ext i j; simpa only [of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (weighted_row w i j).symm
  rw [e, row_expand]; apply sum_congr rfl; intro f _
  change mapWeight w f * (rows f).det = _
  rw [det_rows]; split <;> simp_all

private lemma cramer_on_image (A : Matrix I I K) (x : I → K) (i : I) :
    A.cramer (A *ᵥ x) i = A.det * x i := by
  rw [Matrix.cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl

open Classical in
/-- **Weight of forests connecting a vertex to a given root.** Sum the products of edge weights
only over assignments for which all interior vertices terminate and the path from $i$ ends
at $b$.

Source: Pitman and Tang, [§1, (1.6), (1.9), pp. 3–4](https://arxiv.org/pdf/1603.09017v3#page=3). -/
@[expose] public noncomputable def rootMass (w : I → I ⊕ B → K) (i : I) (b : B) : K :=
  ∑ f : I → I ⊕ B, if IsRooted f ∧ FlowsTo f b i then mapWeight w f else 0

omit [DecidableEq B] in
/-- **Forest sum for a specified root.** Replacing column $i$ of the grounded Laplacian
by the incoming weights to boundary vertex $b$ gives the total forest weight for which
$i$ leads to $b$. This identity does not require a nonsingular Laplacian.

Sources:
- Pitman and Tang, [§1, (1.9)–(1.10), p. 4](https://arxiv.org/pdf/1603.09017v3#page=4), give the harmonic ratio and the first-step equations.
- Sahi, [*Harmonic vectors and matrix tree theorems*, §4.2, Theorem 6](https://ow3.math.rutgers.edu/~sahi/Reprints/14harmonic.pdf#page=6), gives Chaiken's signed all-minors expansion with symbolic edge weights. The displayed identity uses a replaced column and requires no division. -/
public theorem cramer_grounded_eq_root_sum (w : I → I ⊕ B → K) (b : B) (i : I) :
    (grounded w).cramer (fun k ↦ w k (.inr b)) i = rootMass w i b := by
  classical
  unfold rootMass
  let g (k : I) (s : I ⊕ B) (j : I) : K :=
    if j = i then (if s = .inr b then 1 else 0) else edgeRow k s j
  have expand : (grounded w).updateCol i (fun k ↦ w k (.inr b)) =
      of (fun k ↦ ∑ s, w k s • g k s) := by
    ext k j; by_cases e : j = i
    · subst j; simp [g, Finset.sum_apply, mul_ite]
    · simpa [g, e, Finset.sum_apply] using (weighted_row w k j).symm
  rw [Matrix.cramer_apply, expand, row_expand]
  apply sum_congr rfl; intro f _
  let v (k : I) : K := if FlowsTo f b k then 1 else 0
  have dirichlet (k : I) : (rows f *ᵥ v) k = if f k = .inr b then 1 else 0 := by
    rw [row_action]; cases e : f k with
    | inl j => simp [v, flows_left e]
    | inr c => simp [v, flows_right e]
  have each : (of fun k ↦ g k (f k)) = (rows f).updateCol i (rows f *ᵥ v) := by
    ext k j; by_cases e : j = i <;> simp [g, e, dirichlet, rows]
  rw [each, ← Matrix.cramer_apply, cramer_on_image, det_rows]
  by_cases h : IsRooted f <;> simp [h, v, mul_ite]

omit [DecidableEq B] in
/-- **Mass of the rooted-forest event.** With independent nonnegative outgoing rows of
mass one, the grounded determinant is in $[0,1]$. It is positive exactly when there is
a boundary-rooted assignment using only edges of positive weight.

Source: Pitman and Tang, [remark after (1.6), p. 3](https://arxiv.org/pdf/1603.09017v3#page=3), credit Theodore Zhu for the random-map observation. For nonnegative weights, the support criterion is equivalent to positivity of the finite forest sum. -/
public theorem grounded_det_probability (w : I → I ⊕ B → ℝ) (hn : ∀ i s, 0 ≤ w i s)
    (hs : ∀ i, ∑ s, w i s = 1) : (grounded w).det ∈ Set.Icc 0 1 ∧
      (0 < (grounded w).det ↔ ∃ f : I → I ⊕ B, IsRooted f ∧ ∀ i, 0 < w i (f i)) := by
  classical
  rw [det_grounded_eq_forest_sum]
  have non (f) : 0 ≤ mapWeight w f := prod_nonneg (fun i _ ↦ hn i _)
  have good (f) : 0 ≤ (if IsRooted f then mapWeight w f else 0) := by split <;> simp [non]
  have total : ∑ f : I → I ⊕ B, mapWeight w f = 1 := by
    simpa [mapWeight, hs] using (Fintype.prod_sum w).symm
  refine ⟨⟨sum_nonneg (fun f _ ↦ good f), ?_⟩, ?_⟩
  · rw [← total]; exact sum_le_sum (fun f _ ↦ by split <;> simp [non])
  · rw [sum_pos_iff_of_nonneg (fun f _ ↦ good f)]; simp only [mem_univ, true_and]
    apply exists_congr; intro f
    by_cases h : IsRooted f
    · simp only [h, ite_true, true_and]; constructor
      · intro hp i; by_contra! nz
        have z := le_antisymm nz (hn i _)
        exact hp.ne' (Finset.prod_eq_zero (mem_univ i) z)
      · intro hp; exact Finset.prod_pos (fun i _ ↦ hp i)
    · simp [h]

/-- **Absorption distribution from a random directed forest.** In a finite stochastic
chain whose boundary vertices are absorbing, suppose the rooted-forest event has positive
mass. The probability of absorption at $b$ from $i$ is the conditional probability that
the successor map sends $i$ along a path to $b$, given that it forms a boundary-rooted forest.

Sources:
- Pokarowski, [Theorem 1.2(2), p. 400](https://matwbn.icm.edu.pl/ksiazki/zm/zm26/zm2643.pdf#page=6), gives the forest ratio for the first boundary hit.
- Pitman and Tang, [§1, (1.9), p. 4](https://arxiv.org/pdf/1603.09017v3#page=4). The chain in the limit of matrix powers is stopped at the boundary. -/
public theorem absorption_eq_root_sum_div_det (P : Matrix (I ⊕ B) (I ⊕ B) ℝ)
    (hP : P ∈ rowStochastic ℝ (I ⊕ B)) (ha : ∀ b : B, P (.inr b) (.inr b) = 1)
    (b : B) (i : I) (hp : 0 < (grounded (fun k ↦ P (.inl k))).det) :
    (limUnder atTop fun n : ℕ ↦ (P ^ n) (.inl i) (.inr b)) =
      rootMass (fun k ↦ P (.inl k)) i b / (grounded (fun k ↦ P (.inl k))).det := by
  classical
  let w (k : I) := P (.inl k)
  let u (x : I ⊕ B) := limUnder atTop fun n : ℕ ↦ (P ^ n) x (.inr b)
  have boundary (c : B) : u (.inr c) = if c = b then 1 else 0 := by
    by_cases e : c = b
    · subst c; simp [u, P.limUnder_pow_apply_self_of_absorbing hP (ha b)]
    · simp [u, e, Matrix.limUnder_pow_apply_eq_zero_of_absorbing hP (ha c) (by simpa using e :
        (Sum.inr c : I ⊕ B) ≠ .inr b)]
  have eq : grounded w *ᵥ (fun k ↦ u (.inl k)) = fun k ↦ w k (.inr b) := by
    ext k
    have h : u (.inl k) = ∑ s, w k s * u s :=
      Matrix.limUnder_pow_apply_eq_sum_of_absorbing hP (ha b) _
    rw [Fintype.sum_sum_type] at h
    simp only [boundary, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    rw [grounded, sub_mulVec, Pi.sub_apply, mulVec_diagonal]; change
      (∑ s, w k s) * u (.inl k) - (∑ j, w k (.inl j) * u (.inl j)) = _
    rw [show ∑ s, w k s = 1 from sum_row_of_mem_rowStochastic hP _, one_mul]; linarith
  rw [← cramer_grounded_eq_root_sum, eq_div_iff hp.ne']
  change u (.inl i) * (grounded w).det = (grounded w).cramer (fun k ↦ w k (.inr b)) i
  rw [← eq, cramer_on_image, mul_comm]

/-- **Marking an interior vertex as a new root.** At $j$, replace all choices by a single
unit-weight edge to a fresh absorbing vertex. Elsewhere keep the old edge weights and give
edges to that fresh vertex weight zero. The new vertex therefore records termination at $j$.

Source: Pitman and Tang, [§1, Theorem 1.2, (1.5)–(1.6)](https://arxiv.org/pdf/1603.09017v3#page=3),
use the enlarged root set. A separate boundary label represents its new root here. -/
@[expose] public def mark (w : I → I ⊕ B → K) (j i : I) (s : I ⊕ Option B) : K :=
  if i = j then (if s = .inr none then 1 else 0) else
    match s with
    | .inl k => w i (.inl k)
    | .inr (some b) => w i (.inr b)
    | .inr none => 0

private lemma grounded_mark (w : I → I ⊕ B → K) (j : I) :
    grounded (mark w j) = (grounded w).updateRow j (Pi.single j 1) := by
  ext i k
  by_cases e : i = j
  · subst i; simp [grounded, mark, diagonal_apply, Pi.single_apply, eq_comm]
  · simp [grounded, mark, e, Fintype.sum_sum_type, Fintype.sum_option, diagonal_apply]

/-- **Forest cofactor for visits to an interior vertex.** The $(i,j)$ entry of the adjugate
of the grounded Laplacian is the forest mass in which $i$ reaches the newly marked root $j$.
The forced edge recording that root contributes weight one. The identity includes $i=j$ and
remains valid when the original grounded determinant vanishes.

Sources:
- P. Pokarowski, [*Directed forests with application to algorithms related to Markov chains*, Lemma 1.1(2), p. 398](https://matwbn.icm.edu.pl/ksiazki/zm/zm26/zm2643.pdf#page=4), gives the undivided cofactor formula for complex Laplacians, including singular ones.
- Pitman and Tang, [Theorem 1.2, (1.5)–(1.6), p. 3](https://arxiv.org/pdf/1603.09017v3#page=3), give the normalized inverse entry. Here an extra boundary label records the new root over any commutative ring. -/
public theorem adjugate_grounded_eq_marked_root_mass (w : I → I ⊕ B → K) (i j : I) :
    (grounded w).adjugate i j = rootMass (mark w j) i none := by
  classical
  rw [← cramer_grounded_eq_root_sum, Matrix.cramer_eq_adjugate_mulVec]
  have vec : (fun k ↦ mark w j k (.inr none)) = Pi.single j 1 := by
    ext k; simp [mark, Pi.single_apply, eq_comm]
  rw [vec, Matrix.mulVec_single_one, grounded_mark]
  change _ = ((grounded w).updateRow j (Pi.single j 1)).adjugate i j
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]

private lemma green_ratio (w : I → I ⊕ B → ℝ) (i j : I) :
    (grounded w)⁻¹ i j = rootMass (mark w j) i none / (grounded w).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    adjugate_grounded_eq_marked_root_mass, div_eq_inv_mul]

/-- **Green forest formula for a killed chain.** Let $Q$ be the matrix of transitions within
the interior. If the grounded determinant is positive, the expected number of visits to $j$
from $i$ before absorption is the forest mass connecting $i$ to the newly marked $j$, divided
by the original forest mass. The sum of the probabilities $(Q^n)_{ij}$ includes time zero.

Sources:
- Pokarowski, [Theorem 1.2(1), p. 400](https://matwbn.icm.edu.pl/ksiazki/zm/zm26/zm2643.pdf#page=6), gives the forest ratio for the number of visits before the first boundary hit.
- Pitman and Tang, [§1, (1.7), p. 4](https://arxiv.org/pdf/1603.09017v3#page=4). The sum includes the initial visit. -/
public theorem hasSum_visits_eq_forest_ratio (w : I → I ⊕ B → ℝ) (hn : ∀ i s, 0 ≤ w i s)
    (hs : ∀ i, ∑ s, w i s = 1) (hp : 0 < (grounded w).det) (i j : I) :
    HasSum (fun n : ℕ ↦ ((of fun k l ↦ w k (.inl l)) ^ n) i j)
      (rootMass (mark w j) i none / (grounded w).det) := by
  classical
  let Q : Matrix I I ℝ := of fun k l ↦ w k (.inl l)
  let G := (grounded w)⁻¹
  have gnon (a b : I) : 0 ≤ G a b := by
    rw [show G a b = _ from green_ratio w a b]; apply div_nonneg _ hp.le
    apply sum_nonneg; intro f _; split
    · apply prod_nonneg; intro k _; unfold mark; split
      · split <;> norm_num
      · cases e : f k with
        | inl l => exact hn _ _
        | inr c => cases c <;> simp [hn]
    · exact le_rfl
  have eq : grounded w = 1 - Q := by
    ext a b; simp [grounded, hs, Matrix.one_apply, Q]
  have sys := Matrix.mul_nonsing_inv (grounded w) (isUnit_iff_ne_zero.mpr hp.ne')
  change grounded w * G = 1 at sys
  rw [eq] at sys
  have tel (n : ℕ) : ∑ k ∈ range n, Q ^ k + Q ^ n * G = G := by
    have h := congrArg (· * G) (geom_sum_mul_neg Q n)
    rw [Matrix.mul_assoc, sys, Matrix.mul_one, sub_mul, one_mul] at h
    exact eq_sub_iff_add_eq.mp h
  have nnon (n : ℕ) (a b : I) : 0 ≤ (Q ^ n) a b := by
    exact Matrix.pow_apply_nonneg (fun _ _ ↦ hn _ _) n a b
  have sumble (a b : I) : Summable (fun n : ℕ ↦ (Q ^ n) a b) := by
    apply summable_of_sum_range_le (fun n ↦ nnon n a b) (c := G a b); intro n
    have e := congrFun (congrFun (tel n) a) b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply] at e
    linarith [show 0 ≤ ∑ k, (Q ^ n) a k * G k b from
      sum_nonneg (fun k _ ↦ mul_nonneg (nnon ..) (gnon ..))]
  have allTerms : Summable (fun n : ℕ ↦ Q ^ n) :=
    Pi.summable.mpr fun a ↦ Pi.summable.mpr (sumble a)
  have inv : (1 - Q)⁻¹ = ∑' n : ℕ, Q ^ n := Matrix.inv_eq_left_inv allTerms.tsum_pow_mul_one_sub
  rw [← green_ratio w i j, eq, inv]
  exact Pi.hasSum.mp (Pi.hasSum.mp allTerms.hasSum i) j

/-- **Mean time to hit the boundary from forest weights.** Add the marked-root forest
masses over all interior vertices and divide by the original forest mass. When the latter
is positive, the result is the finite expected time to hit the boundary. Transitions out
of boundary vertices are unrestricted.

Sources:
- Pokarowski, [Theorem 1.2(3), p. 400](https://matwbn.icm.edu.pl/ksiazki/zm/zm26/zm2643.pdf#page=6), gives the forest ratio for the mean first hitting time.
- Pitman and Tang, [§1, (1.8), p. 4](https://arxiv.org/pdf/1603.09017v3#page=4). Transitions after the first hit are unrestricted. -/
public theorem expectedHittingTime_eq_forest_ratio (P : Matrix (I ⊕ B) (I ⊕ B) ℝ)
    (hP : P ∈ rowStochastic ℝ (I ⊕ B)) (i : I)
    (hp : 0 < (grounded (fun k ↦ P (.inl k))).det) :
    P.expectedHittingTime (Set.range (Sum.inr : B → I ⊕ B)) (.inl i) =
      ENNReal.ofReal ((∑ j, rootMass (mark (fun k ↦ P (.inl k)) j) i none) /
        (grounded (fun k ↦ P (.inl k))).det) := by
  let A := Set.range (Sum.inr : B → I ⊕ B)
  let w (k : I) := P (.inl k)
  let Q : Matrix I I ℝ := of fun k l ↦ w k (.inl l)
  have outside (k : I) : Sum.inl k ∉ A := by simp [A]
  have survival (n : ℕ) (k : I) : P.hittingSurvival A n (.inl k) = ∑ l, (Q ^ n) k l := by
    induction n generalizing k with
    | zero => simp [Matrix.hittingSurvival_zero_of_notMem (outside k), Matrix.one_apply]
    | succ n ih =>
      rw [Matrix.hittingSurvival_succ_of_notMem (outside k), Fintype.sum_sum_type, pow_succ']
      have root (b : B) : P.hittingSurvival A n (.inr b) = 0 :=
        Matrix.hittingSurvival_of_mem (Set.mem_range_self b) n
      simp only [root, mul_zero, sum_const_zero, add_zero, ih, mul_sum, Matrix.mul_apply]
      exact Finset.sum_comm
  have green (j : I) := hasSum_visits_eq_forest_ratio w (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)
    (fun _ ↦ sum_row_of_mem_rowStochastic hP _) hp i j
  have H : HasSum (fun n ↦ P.hittingSurvival A n (.inl i))
      ((∑ j, rootMass (mark w j) i none) / (grounded w).det) := by
    rw [sum_div]; simpa only [survival] using (hasSum_sum (s := univ) fun j _ ↦ green j)
  rw [Matrix.expectedHittingTime, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦
    Matrix.hittingSurvival_nonneg (fun _ _ ↦ nonneg_of_mem_rowStochastic hP) n _) H.summable]
  exact congrArg ENNReal.ofReal H.tsum_eq

end MarkovForest
