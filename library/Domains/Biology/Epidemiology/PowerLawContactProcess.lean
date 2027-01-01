/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Combinatorics.PerfectMatchingSimple
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# The contact process on power-law random graphs has critical value zero

Chatterjee and Durrett (2009) consider the random graph of Newman, Strogatz and Watts on `n`
vertices: the degrees `d_1, …, d_n` are i.i.d. with law `P(d_i = k) = p_k`, conditioned on an
even sum; vertex `i` gets `d_i` half-edges, the half-edges are paired uniformly at random, and the
resulting multigraph is conditioned to be simple. On it runs the contact process: an infected
vertex recovers at rate `1`, and a healthy vertex becomes infected at rate `λ` times its number
of infected neighbours. Their Theorem 1, proved here (`exists_pos_forall_annealedProb`): if
`p_k ~ C k^(-α)` with `α > 3` and every degree is at least `3`, then for every `λ > 0` there is
`q > 0` such that, started from all vertices infected, for every `δ > 0` the infected fraction is
at least `q` with probability tending to `1`, uniformly in the times `t ≤ exp(n^(1-δ))`
(probability over the graph and the process together).

Given the degree sequence `d` of a simple graph `G`, the uniform pairing produces `G` in exactly
`∏ d_i!` of the `(2m - 1)!!` pairings of the `2m = ∑ d_i` half-edges, so the law above gives a
simple graph `G` mass proportional to `∏_i p_{d_i} d_i! / (2m - 1)!!` (`nswWeight`). The contact
process is the continuous-time Markov chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`.

## Proof outline

The proof does not follow that of the source; it works with the transition semigroup only.

* **Stars.** Delete the edges at the vertices of degree more than a constant `D`, and lower `λ` to
  at most `1`; this lowers the rates of infection. On a star with many leaves an explicit function
  of the state has small drift, so an infected centre is infected at each later time, up to a long
  time `T`, with probability close to `1` (`star_alive`). For any fixed target star within a
  distance small compared to the number of leaves and any fixed time `τ` in `[j * k, T]`,
  `trials_bound` bounds the probability that the target is healthy at time `τ`.
* **Occupation times.** Let `Φ` be the expected time, up to `T`, that the centres of the stars
  spend infected, summed over the centres. If from any twentieth of the stars most of the stars are
  within reach, then `Φ` has drift at least a multiple of `n` while it is in a window of width of
  order `n`, and one infection or recovery changes `Φ` by at most a constant. So a truncated
  exponential of `-Φ` has exponentially small drift, and the infection survives, at positive
  density, for a time exponential in `n` (`survival_core`).
* **Typical graphs.** An induction that deletes one edge at a time bounds the weighted number of
  simple graphs with given degrees and a given number of edges in a cut (`cutClaim`). By a union
  bound, all sets whose volume is between a given proportion and one half of the total have a large
  edge boundary, except on a set of graphs of exponentially small weight (`sum_not_expands_le`).
  The total weight is bounded below because a positive proportion of the pairings is simple
  (`exp_le_withDeg`).

## References

* S. Chatterjee and R. Durrett, "Contact processes on random graphs with power law degree
  distributions have critical value 0", Ann. Probab. 37 (2009) 2332–2356, Section 1 and Theorem 1.
* M. E. J. Newman, S. H. Strogatz and D. J. Watts, "Random graphs with arbitrary degree
  distributions and their applications", Phys. Rev. E 64 (2001) 026118.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PowerLawContactProcessWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

section Model

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The total rate of a single transition `S → T` of the contact process on `G` with infection
rate `λ` and recovery rate `1`: `1` if `T = S \ {i}` for some `i ∈ S`, and
`λ · #{j ∈ S | j ~ i}` if `T = S ∪ {i}` for some `i ∉ S`. -/
noncomputable def jumpRate (G : SimpleGraph V) (lam : ℝ) (S T : Finset V) : ℝ :=
  ∑ i, ((if i ∈ S ∧ T = S.erase i then 1 else 0) +
    (if i ∉ S ∧ T = insert i S then lam * ((S.filter (G.Adj i)).card : ℝ) else 0))

/-- The rate matrix of the contact process on `G`: off the diagonal the single-transition rates,
and on the diagonal minus the total rate out of the state. It is a rate matrix
(`IsRateMatrix`) whenever `λ ≥ 0`. -/
noncomputable def contactRateMatrix (G : SimpleGraph V) (lam : ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  fun S T => if T = S then -∑ U ∈ univ.erase S, jumpRate G lam S U else jumpRate G lam S T

open Classical in
/-- The unnormalized mass `∏_i p_{d_i} d_i! / (2m - 1)!!` that the Newman–Strogatz–Watts
construction gives a simple graph `G` with degrees `d_i` and `2m = ∑ d_i`. -/
noncomputable def nswWeight (p : ℕ → ℝ) (G : SimpleGraph V) : ℝ :=
  (∏ i, p (G.degree i) * ((G.degree i).factorial : ℝ)) /
    ((∑ i, G.degree i) - 1).doubleFactorial

/-- The normalized weight `nswWeight p G / ∑ H, nswWeight p H` of a simple graph `G` on `Fin n`
under the Newman–Strogatz–Watts model with degree law `p`. When the total weight
`∑ H : SimpleGraph (Fin n), nswWeight p H` is positive (i.e. admissible simple graphs exist for
`n` and `p`), this defines a probability law on `SimpleGraph (Fin n)` (otherwise Lean's `x / 0 = 0`
convention makes it identically zero). -/
noncomputable def nswLaw (p : ℕ → ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  nswWeight p G / ∑ H : SimpleGraph (Fin n), nswWeight p H

/-- The probability, over the random graph and the contact process together, that at time `t`
the contact process started from all `n` vertices infected has at least `q n` infected vertices.
When the total weight `∑ H, nswWeight p H` is `0` (for a degree law `p`, when no simple graph on
`Fin n` has all its degrees in the support of `p`), Lean's `x / 0 = 0` convention makes
`nswLaw p n` identically `0`, and then the value is `0` for every `t` and `q`. (`hQ` records that
each contact-process rate matrix is a rate matrix.) -/
noncomputable def annealedProb (p : ℕ → ℝ) (lam : ℝ)
    (hQ : ∀ n (G : SimpleGraph (Fin n)), IsRateMatrix (contactRateMatrix G lam)) (n : ℕ)
    (t : ℝ≥0) (q : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), nswLaw p n G *
    (ctmcInputMeasure (hQ n G)).real
      {ω | q * (n : ℝ) ≤ ((ctmcPath (contactRateMatrix G lam) univ ω t).card : ℝ)}

end Model

/-! ### The semigroup of a finite chain on functions, and the generator of the contact process -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Semigroup

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

/-- The transition semigroup on functions: for a rate matrix `Q` and `t ≥ 0`, `semi Q t f i` is the
expectation of `f` at time `t` for the chain with generator `Q` started at `i`. -/
private noncomputable def semi (Q : Matrix ι ι ℝ) (t : ℝ) (f : ι → ℝ) : ι → ℝ :=
  ctmcTransition Q t *ᵥ f

private lemma semi_apply (t : ℝ) (f : ι → ℝ) (i : ι) :
    semi Q t f i = ∑ j, ctmcTransition Q t i j * f j := rfl

private lemma semi_zero (f : ι → ℝ) : semi Q 0 f = f := by simp [semi]

private lemma semi_add (s t : ℝ) (f : ι → ℝ) : semi Q (s + t) f = semi Q s (semi Q t f) := by
  simp [semi, ctmcTransition_add, Matrix.mulVec_mulVec]

private lemma semi_mono (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t) {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i)
    (i : ι) : semi Q t f i ≤ semi Q t g i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hQ.ctmcTransition_nonneg ht i j)

private lemma semi_const (hQ : IsRateMatrix Q) (t c : ℝ) (i : ι) : semi Q t (fun _ => c) i = c := by
  rw [semi_apply, ← sum_mul, hQ.sum_ctmcTransition, one_mul]

private lemma semi_lin (t a b : ℝ) (f g : ι → ℝ) (i : ι) :
    semi Q t (fun j => a * f j + b * g j) i = a * semi Q t f i + b * semi Q t g i := by
  simp only [semi_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

private lemma hasDerivAt_transition_apply (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => ctmcTransition Q s i j) ((ctmcTransition Q t * Q) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_forward Q t) i) j

private lemma sum_transition_mul (t : ℝ) (f : ι → ℝ) (i : ι) :
    ∑ j, (ctmcTransition Q t * Q) i j * f j = semi Q t (Q *ᵥ f) i := by
  have := congrFun (Matrix.mulVec_mulVec f (ctmcTransition Q t) Q) i
  exact this.symm

private lemma hasDerivAt_semi (t : ℝ) (f : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => semi Q s f i) (semi Q t (Q *ᵥ f) i) t := by
  rw [← sum_transition_mul]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_transition_apply t i j).mul_const (f j)

private lemma hasDerivAt_semi' (t : ℝ) (f : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => semi Q s f i) ((Q *ᵥ semi Q t f) i) t := by
  have h : semi Q t (Q *ᵥ f) i = (Q *ᵥ semi Q t f) i := by
    simp only [semi, Matrix.mulVec_mulVec, (commute_ctmcTransition Q t).eq]
  exact h ▸ hasDerivAt_semi t f i

/-- A comparison principle: if `Q w(s) ≤ w'(s)` for `s` in `[0, u]`, then the semigroup at time `u`,
applied to `w(0)`, is at most `w(u)`. -/
private lemma semi_comparison (hQ : IsRateMatrix Q) {u : ℝ} (hu : 0 ≤ u) (w w' : ℝ → ι → ℝ)
    (hw : ∀ s ∈ Set.Icc 0 u, ∀ j, HasDerivAt (fun r => w r j) (w' s j) s)
    (hle : ∀ s ∈ Set.Icc 0 u, ∀ j, (Q *ᵥ w s) j ≤ w' s j) (i : ι) :
    semi Q u (w 0) i ≤ w u i := by
  have hd : ∀ s ∈ Set.Icc 0 u, HasDerivAt (fun r => semi Q (u - r) (w r) i)
      (semi Q (u - s) (w' s) i - semi Q (u - s) (Q *ᵥ w s) i) s := by
    intro s hs
    have h1 : ∀ j, HasDerivAt (fun r => ctmcTransition Q (u - r) i j * w r j)
        (-(ctmcTransition Q (u - s) * Q) i j * w s j + ctmcTransition Q (u - s) i j * w' s j)
        s := by
      intro j
      have h2 := (hasDerivAt_transition_apply (Q := Q) (u - s) i j).comp_const_sub u s
      exact h2.mul (hw s hs j)
    have h3 := HasDerivAt.fun_sum (u := univ) fun j _ => h1 j
    refine h3.congr_deriv ?_
    rw [← sum_transition_mul, semi_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hmono : MonotoneOn (fun r => semi Q (u - r) (w r) i) (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(hd s hs').deriv, sub_nonneg]
    exact semi_mono hQ (sub_nonneg.2 hs'.2) (hle s hs') i
  have h := hmono (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu) hu
  simpa [semi_zero] using h

/-- If `Q f ≤ κ`, then the expectation of `f` grows by at most `u * κ` up to time `u`. -/
private lemma semi_le_add_mul (hQ : IsRateMatrix Q) {u κ : ℝ} (hu : 0 ≤ u) {f : ι → ℝ}
    (hf : ∀ j, (Q *ᵥ f) j ≤ κ) (i : ι) : semi Q u f i ≤ f i + u * κ := by
  have hconst : ∀ (c : ℝ) (j : ι), (Q *ᵥ fun k => f k + c) j = (Q *ᵥ f) j := by
    intro c j
    simp only [mulVec, dotProduct, mul_add, sum_add_distrib, ← sum_mul, hQ.sum_row j]
    ring
  have h := semi_comparison hQ hu (fun s j => f j + s * κ) (fun _ _ => κ)
    (fun s _ j => by simpa using ((hasDerivAt_id s).mul_const κ).const_add (f j))
    (fun s _ j => by rw [hconst]; exact hf j) i
  simpa using h

end Semigroup

section Generator

open Matrix

open Classical in
/-- The number of neighbours of `i` in the set `S`. -/
private noncomputable def nb (G : SimpleGraph V) (S : Finset V) (i : V) : ℕ :=
  (S.filter (G.Adj i)).card

/-- The generator of the contact process on `G` with infection rate `lam`, applied to `f`. -/
private noncomputable def gen (G : SimpleGraph V) (lam : ℝ) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ i, if i ∈ S then f (S.erase i) - f S
    else lam * (nb G S i : ℝ) * (f (insert i S) - f S)

/-- The rate matrix of the contact process acts on functions as `gen`. -/
private lemma contact_mulVec (G : SimpleGraph V) (lam : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    (contactRateMatrix G lam *ᵥ f) S = gen G lam f S := by
  classical
  have h1 : (contactRateMatrix G lam *ᵥ f) S = ∑ T, jumpRate G lam S T * (f T - f S) := by
    simp only [mulVec, dotProduct, contactRateMatrix]
    rw [← add_sum_erase _ _ (mem_univ S),
      ← add_sum_erase univ (fun T => jumpRate G lam S T * (f T - f S)) (mem_univ S)]
    have h2 : ∑ T ∈ univ.erase S, (if T = S then -∑ U ∈ univ.erase S, jumpRate G lam S U
        else jumpRate G lam S T) * f T = ∑ T ∈ univ.erase S, jumpRate G lam S T * f T :=
      sum_congr rfl fun T hT => by rw [ite_eq_right (ne_of_mem_erase hT)]
    rw [h2]
    simp only [ite_true, sub_self, mul_zero, zero_add, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [h1]
  unfold gen jumpRate nb
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi, sum_ite_eq']
  · simp [hi, sum_ite_eq']

private lemma isRateMatrix_contact (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsRateMatrix (contactRateMatrix G lam) := by
  constructor
  · intro S T h
    unfold contactRateMatrix
    rw [ite_eq_right h.symm]
    unfold jumpRate
    refine sum_nonneg fun i _ => add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  · intro S
    have h := contact_mulVec G lam (fun _ => 1) S
    simpa [mulVec, dotProduct, gen] using h

end Generator

end

/-! ### Weighted counts of simple graphs with given degrees and their cuts -/

section

section CutCount

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The number of edges of `G` between `U` and its complement. -/
private noncomputable def cut (G : SimpleGraph V) (U : Finset V) : ℕ :=
  #(univ.filter fun e : V × V => e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2)

open Classical in
/-- The degree of `i` in `G`, for any instances. -/
private noncomputable def deg (G : SimpleGraph V) (i : V) : ℕ := #(univ.filter fun j => G.Adj i j)

omit [DecidableEq V] in
private lemma degree_eq_deg (G : SimpleGraph V) (i : V) [Fintype (G.neighborSet i)] :
    G.degree i = deg G i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, deg]
  congr 1
  ext j
  simp

open Classical in
/-- The simple graphs with degrees `d`. -/
private noncomputable def withDeg (d : V → ℕ) : Finset (SimpleGraph V) :=
  univ.filter fun G => ∀ i, deg G i = d i

/-- The sum of `∏ dᵢ! * θ ^ cut G U` over the simple graphs `G` with degrees `d`. -/
private noncomputable def cutSum (θ : ℝ) (U : Finset V) (d : V → ℕ) : ℝ :=
  ∑ G ∈ withDeg d, (∏ i, ((d i).factorial : ℝ)) * θ ^ cut G U

private lemma cut_compl (G : SimpleGraph V) (U : Finset V) : cut G Uᶜ = cut G U := by
  classical
  unfold cut
  refine card_bij' (fun e _ => (e.2, e.1)) (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and, mem_compl, not_not] at he ⊢
    exact ⟨he.2.1, he.1, he.2.2.symm⟩
  · intro e he
    simp only [mem_filter, mem_univ, true_and, mem_compl, not_not] at he ⊢
    exact ⟨he.2.1, he.1, he.2.2.symm⟩
  · intro e _; rfl
  · intro e _; rfl

private lemma cutSum_compl (θ : ℝ) (U : Finset V) (d : V → ℕ) : cutSum θ Uᶜ d = cutSum θ U d := by
  simp only [cutSum, cut_compl]

private lemma cutSum_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (U : Finset V) (d : V → ℕ) : 0 ≤ cutSum θ U d :=
  sum_nonneg fun _ _ => by positivity

/-- The sequence `d` with the entries at `i` and `j` lowered by one. -/
private def drop (d : V → ℕ) (i j : V) : V → ℕ := fun k => if k = i ∨ k = j then d k - 1 else d k

/-- The graph `G` without the edge `ij`. -/
private noncomputable def del (G : SimpleGraph V) (i j : V) : SimpleGraph V := G.deleteEdges
    {s(i, j)}

omit [Fintype V] [DecidableEq V] in
private lemma del_adj (G : SimpleGraph V) (i j a b : V) :
    (del G i j).Adj a b ↔ G.Adj a b ∧ ¬ (a = i ∧ b = j ∨ a = j ∧ b = i) := by
  simp [del, SimpleGraph.deleteEdges_adj]

private lemma deg_del (G : SimpleGraph V) {i j : V} (h : G.Adj i j) (k : V) :
    deg (del G i j) k = if k = i ∨ k = j then deg G k - 1 else deg G k := by
  classical
  have hij : i ≠ j := h.ne
  unfold deg
  split_ifs with hk
  · have key : ∀ l : V, G.Adj k l → (∀ b, G.Adj k b → ((k = i ∧ b = j ∨ k = j ∧ b = i) ↔ b = l)) →
        #(univ.filter fun b => (del G i j).Adj k b) = #(univ.filter fun b => G.Adj k b) - 1 := by
      intro l hl hb
      rw [← card_erase_of_mem (a := l) (by simpa using hl)]
      congr 1
      ext b
      simp only [mem_filter, mem_univ, true_and, del_adj, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h3 => h2 ((hb b h1).2 h3), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun h3 => h1 ((hb b h2).1 h3)⟩
    rcases hk with hk | hk
    · refine key j (hk ▸ h) fun b _ => ⟨?_, fun hb => Or.inl ⟨hk, hb⟩⟩
      rintro (⟨_, h1⟩ | ⟨h1, _⟩)
      · exact h1
      · exact absurd (hk.symm.trans h1) hij
    · refine key i (hk ▸ h.symm) fun b _ => ⟨?_, fun hb => Or.inr ⟨hk, hb⟩⟩
      rintro (⟨h1, _⟩ | ⟨_, h1⟩)
      · exact absurd (h1.symm.trans hk) hij
      · exact h1
  · push Not at hk
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, del_adj]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, by rintro (⟨h3, _⟩ | ⟨h3, _⟩); exacts [hk.1 h3, hk.2 h3]⟩⟩

private lemma cut_del (G : SimpleGraph V) {i j : V} (h : G.Adj i j) (U : Finset V) :
    cut G U = cut (del G i j) U + if (i ∈ U ↔ j ∈ U) then 0 else 1 := by
  classical
  unfold cut
  split_ifs with hc
  · rw [Nat.add_zero]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, del_adj]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3, ?_⟩
      rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
      · rw [h4] at h1; rw [h5] at h2; exact h2 (hc.1 h1)
      · rw [h4] at h1; rw [h5] at h2; exact h2 (hc.2 h1)
    · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  · have key : ∀ a b : V, a ∈ U → b ∉ U → G.Adj a b → (∀ x y : V, x ∈ U → y ∉ U →
        ((x = i ∧ y = j ∨ x = j ∧ y = i) ↔ (x, y) = (a, b))) →
        #(univ.filter fun e : V × V => e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2) =
        #(univ.filter fun e : V × V => e.1 ∈ U ∧ e.2 ∉ U ∧ (del G i j).Adj e.1 e.2) + 1 := by
      intro a b ha hb hab hx
      rw [← card_erase_add_one (a := (a, b)) (by simp [ha, hb, hab])]
      congr 2
      ext e
      simp only [mem_erase, mem_filter, mem_univ, true_and, del_adj]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨h1, h2, h3, fun h4 => h0 ((hx _ _ h1 h2).1 h4)⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨fun h0 => h4 ((hx _ _ h1 h2).2 h0), h1, h2, h3⟩
    by_cases hi : i ∈ U
    · have hj : j ∉ U := fun hj => hc ⟨fun _ => hj, fun _ => hi⟩
      refine key i j hi hj h fun x y hx hy => ?_
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact absurd hx hj
      · intro h1; exact Or.inl (Prod.mk.inj h1)
    · have hj : j ∈ U := by
        by_contra hj; exact hc ⟨fun h1 => absurd h1 hi, fun h1 => absurd h1 hj⟩
      refine key j i hj hi h.symm fun x y hx hy => ?_
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact absurd hx hi
        · rfl
      · intro h1; exact Or.inr (Prod.mk.inj h1)

private lemma prod_factorial_drop (d : V → ℕ) {i j : V} (hij : i ≠ j) (hi : 1 ≤ d i)
    (hj : 1 ≤ d j) :
    ∏ k, ((d k).factorial : ℝ) =
      (d i : ℝ) * (d j : ℝ) * ∏ k, ((drop d i j k).factorial : ℝ) := by
  have h : ∀ f : V → ℝ, ∏ k, f k = f i * (f j * ∏ k ∈ (univ.erase i).erase j, f k) := by
    intro f
    rw [mul_prod_erase (univ.erase i) f (by simp [hij.symm]), mul_prod_erase univ f (mem_univ i)]
  rw [h, h (fun k => ((drop d i j k).factorial : ℝ))]
  have h1 : ∏ k ∈ (univ.erase i).erase j, ((drop d i j k).factorial : ℝ) =
      ∏ k ∈ (univ.erase i).erase j, ((d k).factorial : ℝ) := by
    refine prod_congr rfl fun k hk => ?_
    simp only [mem_erase, mem_univ, and_true] at hk
    simp [drop, hk.1, hk.2]
  have h2 : ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) = n * ((n - 1).factorial : ℝ) := by
    intro n hn
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  rw [h1, h2 _ hi, h2 _ hj]
  simp only [drop, true_or, or_true, ite_true]
  ring

private lemma sum_withDeg_adj_le {θ : ℝ} (hθ : 0 ≤ θ) (U : Finset V) (d : V → ℕ) {i j : V}
    (g : ℝ) (hg : 0 ≤ g) [DecidablePred fun G : SimpleGraph V => G.Adj i j] :
    ∑ G ∈ (withDeg d).filter (fun G => G.Adj i j), g * θ ^ cut (del G i j) U ≤
      ∑ G ∈ withDeg (drop d i j), g * θ ^ cut G U := by
  classical
  have hinj : Set.InjOn (fun G : SimpleGraph V => del G i j)
      ((withDeg d).filter (fun G => G.Adj i j) : Finset (SimpleGraph V)) := by
    intro G hG G' hG' he
    have hG1 := (mem_filter.1 (mem_coe.1 hG)).2
    have hG1' := (mem_filter.1 (mem_coe.1 hG')).2
    ext a b
    by_cases hab : a = i ∧ b = j ∨ a = j ∧ b = i
    · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨fun _ => hG1', fun _ => hG1⟩
      · rw [h1, h2]; exact ⟨fun _ => hG1'.symm, fun _ => hG1.symm⟩
    · have h4 := del_adj G i j a b
      have h5 := del_adj G' i j a b
      have h6 : (del G i j).Adj a b ↔ (del G' i j).Adj a b := by
        have : del G i j = del G' i j := he
        rw [this]
      exact ⟨fun h => (h5.1 (h6.1 (h4.2 ⟨h, hab⟩))).1, fun h => (h4.1 (h6.2 (h5.2 ⟨h, hab⟩))).1⟩
  have h1 := sum_image (f := fun G : SimpleGraph V => g * θ ^ cut G U) hinj
  refine h1.symm.le.trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
  intro G' hG'
  obtain ⟨G, hG, rfl⟩ := mem_image.1 hG'
  rw [mem_filter] at hG
  have h3 := (mem_filter.1 hG.1).2
  refine mem_filter.2 ⟨mem_univ _, fun k => ?_⟩
  rw [deg_del G hG.2 k, drop, h3 k]

private lemma mul_cutSum_eq (θ : ℝ) (U : Finset V) (d : V → ℕ) (i : V)
    [∀ j, DecidablePred fun G : SimpleGraph V => G.Adj i j] :
    (d i : ℝ) * cutSum θ U d = ∑ j ∈ univ.erase i, ∑ G ∈ (withDeg d).filter
      (fun G => G.Adj i j), (∏ k, ((d k).factorial : ℝ)) * θ ^ cut G U := by
  classical
  simp only [cutSum, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun G hG => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [← (mem_filter.1 hG).2 i, deg]
  congr 1
  ext j
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  exact ⟨fun h => ⟨h.ne', h⟩, fun h => h.2⟩

/-- The recursion obtained by deleting an edge at `i`. -/
private lemma cutSum_le_sum {θ : ℝ} (hθ : 0 ≤ θ) (U : Finset V) (d : V → ℕ) (i : V) (hi : 1 ≤ d i) :
    cutSum θ U d ≤ ∑ j ∈ univ.erase i, (d j : ℝ) * θ ^ (if (i ∈ U ↔ j ∈ U) then 0 else 1) *
      cutSum θ U (drop d i j) := by
  classical
  have hdi : (0 : ℝ) < d i := by exact_mod_cast hi
  refine le_of_mul_le_mul_left ?_ hdi
  rw [mul_cutSum_eq, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  by_cases hdj : 1 ≤ d j
  · have h2 : ∀ G ∈ (withDeg d).filter (fun G => G.Adj i j),
        (∏ k, ((d k).factorial : ℝ)) * θ ^ cut G U =
        (d i : ℝ) * ((d j : ℝ) * θ ^ (if (i ∈ U ↔ j ∈ U) then 0 else 1)) *
          ((∏ k, ((drop d i j k).factorial : ℝ)) * θ ^ cut (del G i j) U) := by
      intro G hG
      rw [prod_factorial_drop d hij hi hdj, cut_del G (mem_filter.1 hG).2 U, pow_add]
      ring
    rw [sum_congr rfl h2, ← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hdi.le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_withDeg_adj_le hθ U d _ (by positivity)
  · have h2 : (withDeg d).filter (fun G => G.Adj i j) = ∅ := by
      refine filter_eq_empty_iff.2 fun G hG hadj => hdj ?_
      rw [← (mem_filter.1 hG).2 j, deg, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact ⟨i, by simpa using hadj.symm⟩
    rw [h2, sum_empty]
    have := cutSum_nonneg hθ U (drop d i j)
    positivity

end CutCount

end

/-! ### An inductive bound on the weighted counts -/

section

section CutBound

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma sum_drop (d : V → ℕ) {i j : V} (hij : i ≠ j) (hi : 1 ≤ d i) (hj : 1 ≤ d j)
    (W : Finset V) :
    ∑ k ∈ W, d k = ∑ k ∈ W, drop d i j k + (if i ∈ W then 1 else 0) + (if j ∈ W then 1 else 0) := by
  have h : ∀ k, d k = drop d i j k + (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    intro k
    unfold drop
    by_cases h1 : k = i
    · subst h1; simp [hij]; omega
    · by_cases h2 : k = j
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']

/-- The bound on `cutSum` that is proved by induction on the number `m` of edges, with free
parameters `x` and `y`. -/
private def CutClaim (m : ℕ) (θ x y : ℝ) (U : Finset V) (d : V → ℕ) : Prop :=
  x ^ (∑ i ∈ U, d i) * y ^ (∑ i ∈ Uᶜ, d i) * (2 ^ m * (m.factorial : ℝ)) * cutSum θ U d ≤
    ((∑ i ∈ U, d i).factorial : ℝ) * ((∑ i ∈ Uᶜ, d i).factorial : ℝ) *
      (x ^ 2 + y ^ 2 + 2 * θ * x * y) ^ m

private lemma cutClaim_compl {m : ℕ} {θ x y : ℝ} {U : Finset V} {d : V → ℕ}
    (h : CutClaim m θ y x Uᶜ d) : CutClaim m θ x y U d := by
  unfold CutClaim at h ⊢
  rw [compl_compl, cutSum_compl] at h
  have e1 : y ^ 2 + x ^ 2 + 2 * θ * y * x = x ^ 2 + y ^ 2 + 2 * θ * x * y := by ring
  rw [e1] at h
  linarith

private lemma cutClaim_term {m : ℕ} {θ x y : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (IH : ∀ (U : Finset V) (d : V → ℕ), ∑ i, d i = 2 * m → CutClaim m θ x y U d)
    {U : Finset V} {d : V → ℕ} (hd : ∑ i, d i = 2 * (m + 1)) {i j : V} (hij : i ≠ j) (hiU : i ∈ U)
    (hi : 1 ≤ d i) :
    x ^ (∑ i ∈ U, d i) * y ^ (∑ i ∈ Uᶜ, d i) * (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) *
      ((d j : ℝ) * θ ^ (if (i ∈ U ↔ j ∈ U) then 0 else 1) * cutSum θ U (drop d i j)) ≤
    (d j : ℝ) * (if j ∈ U then 2 * (m + 1) * (x ^ 2 + y ^ 2 + 2 * θ * x * y) ^ m * (x ^ 2 *
        (((∑ i ∈ U, d i - 2).factorial : ℝ) * ((∑ i ∈ Uᶜ, d i).factorial : ℝ)))
      else 2 * (m + 1) * (x ^ 2 + y ^ 2 + 2 * θ * x * y) ^ m * (θ * x * y *
        (((∑ i ∈ U, d i - 1).factorial : ℝ) * ((∑ i ∈ Uᶜ, d i - 1).factorial : ℝ)))) := by
  rcases Nat.eq_zero_or_pos (d j) with h0 | hj
  · simp [h0]
  have hs := sum_drop d hij hi hj U
  have ht := sum_drop d hij hi hj Uᶜ
  have hu := sum_drop d hij hi hj univ
  have hm : ∑ k, drop d i j k = 2 * m := by
    simp only [mem_univ, ite_true] at hu
    omega
  have h1 := IH U (drop d i j) hm
  unfold CutClaim at h1
  have hdj : (0 : ℝ) ≤ d j := Nat.cast_nonneg _
  have hf : ((m + 1).factorial : ℝ) = (m + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hΛ : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
  by_cases hjU : j ∈ U
  · have hiff : (i ∈ U ↔ j ∈ U) := ⟨fun _ => hjU, fun _ => hiU⟩
    simp only [hiU, hjU, mem_compl, not_true_eq_false, ite_true, ite_false, add_zero] at hs ht
    have hs2 : ∑ i ∈ U, d i - 2 = ∑ k ∈ U, drop d i j k := by omega
    rw [ite_eq_left hiff, ite_eq_left hjU, hs2, hs, ht, hf]
    set s' := ∑ k ∈ U, drop d i j k
    set t' := ∑ k ∈ Uᶜ, drop d i j k
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg hdj hΛ) (sq_nonneg x))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring
  · have hiff : ¬ (i ∈ U ↔ j ∈ U) := fun h => hjU (h.1 hiU)
    simp only [hiU, hjU, mem_compl, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      add_zero] at hs ht
    have hs2 : ∑ i ∈ U, d i - 1 = ∑ k ∈ U, drop d i j k := by omega
    have ht2 : ∑ i ∈ Uᶜ, d i - 1 = ∑ k ∈ Uᶜ, drop d i j k := by omega
    rw [ite_eq_right hiff, ite_eq_right hjU, hs2, ht2, hs, ht, hf]
    set s' := ∑ k ∈ U, drop d i j k
    set t' := ∑ k ∈ Uᶜ, drop d i j k
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg hdj hΛ) (mul_nonneg (mul_nonneg hθ hx) hy))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

private lemma cutClaim_step {m : ℕ} {θ x y : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (IH : ∀ (U : Finset V) (d : V → ℕ), ∑ i, d i = 2 * m → CutClaim m θ x y U d)
    {U : Finset V} {d : V → ℕ} (hd : ∑ i, d i = 2 * (m + 1)) (hs : 1 ≤ ∑ i ∈ U, d i)
    (hc : 2 * ((m : ℝ) + 1) * (x ^ 2 + θ * x * y) ≤
      ((∑ i ∈ U, d i : ℕ) : ℝ) * (x ^ 2 + y ^ 2 + 2 * θ * x * y)) :
    CutClaim (m + 1) θ x y U d := by
  obtain ⟨i, hiU, hi0⟩ := exists_ne_zero_of_sum_ne_zero (s := U) (f := d) (by omega)
  have hi : 1 ≤ d i := by omega
  have h1 := cutSum_le_sum hθ U d i hi
  unfold CutClaim
  set s := ∑ i ∈ U, d i with hsdef
  set t := ∑ i ∈ Uᶜ, d i with htdef
  set Λ := x ^ 2 + y ^ 2 + 2 * θ * x * y with hΛdef
  have hΛ : 0 ≤ Λ := by positivity
  set A := 2 * ((m : ℝ) + 1) * Λ ^ m * (x ^ 2 * (((s - 2).factorial : ℝ) * (t.factorial : ℝ)))
    with hA
  set B := 2 * ((m : ℝ) + 1) * Λ ^ m *
    (θ * x * y * (((s - 1).factorial : ℝ) * ((t - 1).factorial : ℝ))) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have h2 : ∑ j ∈ univ.erase i, (d j : ℝ) * (if j ∈ U then A else B) = A * (s - d i) + B * t := by
    have h3 : ∑ j, (d j : ℝ) * (if j ∈ U then A else B) = A * s + B * t := by
      rw [← sum_add_sum_compl U, hsdef, htdef]
      push_cast
      rw [mul_sum, mul_sum]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [ite_eq_left hj, mul_comm]
      · exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_compl.1 hj), mul_comm]
    rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left hiU] at h3
    linarith
  have h4 : x ^ s * y ^ t * (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) * cutSum θ U d ≤
      A * (s - d i) + B * t := by
    rw [← h2]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => cutClaim_term hθ hx hy IH hd (ne_of_mem_erase hj).symm hiU hi
  have hsf : ((s : ℝ) - 1) * ((s - 2).factorial : ℝ) ≤ ((s - 1).factorial : ℝ) := by
    obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [hk]
    rcases k with _ | k
    · simp
    · rw [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega, Nat.factorial_succ]
      push_cast
      exact le_of_eq (by ring)
  have htf : (t : ℝ) * ((t - 1).factorial : ℝ) ≤ (t.factorial : ℝ) := by
    rcases t with _ | k
    · simp
    · rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; exact le_rfl
  have hss : (s.factorial : ℝ) = s * ((s - 1).factorial : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  have hdi : (1 : ℝ) ≤ d i := by exact_mod_cast hi
  calc x ^ s * y ^ t * (2 ^ (m + 1) * ((m + 1).factorial : ℝ)) * cutSum θ U d
      ≤ A * (s - d i) + B * t := h4
    _ ≤ A * (s - 1) + B * t := by nlinarith
    _ = 2 * ((m : ℝ) + 1) * Λ ^ m * (x ^ 2 * (t.factorial : ℝ) *
          (((s : ℝ) - 1) * ((s - 2).factorial : ℝ)) + θ * x * y * ((s - 1).factorial : ℝ) *
          ((t : ℝ) * ((t - 1).factorial : ℝ))) := by rw [hA, hB]; ring
    _ ≤ 2 * ((m : ℝ) + 1) * Λ ^ m * (x ^ 2 * (t.factorial : ℝ) * ((s - 1).factorial : ℝ) +
          θ * x * y * ((s - 1).factorial : ℝ) * (t.factorial : ℝ)) := by gcongr
    _ = Λ ^ m * (((s - 1).factorial : ℝ) * (t.factorial : ℝ)) *
          (2 * ((m : ℝ) + 1) * (x ^ 2 + θ * x * y)) := by ring
    _ ≤ Λ ^ m * (((s - 1).factorial : ℝ) * (t.factorial : ℝ)) * ((s : ℝ) * Λ) := by gcongr
    _ = (s.factorial : ℝ) * (t.factorial : ℝ) * Λ ^ (m + 1) := by rw [hss]; ring

private lemma cutSum_zero (θ : ℝ) (U : Finset V) : cutSum θ U (fun _ => 0) ≤ 1 := by
  classical
  unfold cutSum
  have h : withDeg (fun _ : V => 0) ⊆ {⊥} := by
    intro G hG
    rw [mem_singleton]
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hab
    have h1 := (mem_filter.1 hG).2 a
    rw [deg, card_eq_zero] at h1
    exact (Finset.eq_empty_iff_forall_notMem.1 h1 b) (by simpa using hab)
  have hc : cut (⊥ : SimpleGraph V) U = 0 := by simp [cut]
  have h2 : ∀ G ∈ withDeg (fun _ : V => 0),
      (∏ _i : V, ((0 : ℕ).factorial : ℝ)) * θ ^ cut G U = 1 := by
    intro G hG
    rw [mem_singleton.1 (h hG), hc]; simp
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_card h).trans (by simp)

/-- The bound `CutClaim` holds for all degree sequences with sum `2m` and all `x, y ≥ 0`. -/
private theorem cutClaim (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
    ∀ (U : Finset V) (d : V → ℕ), ∑ i, d i = 2 * m → CutClaim m θ x y U d := by
  induction m with
  | zero =>
    intro x y _ _ U d hd
    have h0 : d = fun _ => 0 := by
      funext i
      exact (sum_eq_zero_iff.1 (by simpa using hd)) i (mem_univ i)
    subst h0
    have := cutSum_zero θ U
    simpa [CutClaim] using this
  | succ m IH =>
    intro x y hx hy U d hd
    have hst : ∑ i ∈ U, d i + ∑ i ∈ Uᶜ, d i = 2 * (m + 1) := by rw [sum_add_sum_compl, hd]
    have hst' : ((∑ i ∈ U, d i : ℕ) : ℝ) + ((∑ i ∈ Uᶜ, d i : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by
      exact_mod_cast hst
    have hxy : 0 ≤ θ * x * y := by positivity
    by_cases hs : 1 ≤ ∑ i ∈ U, d i ∧ 2 * ((m : ℝ) + 1) * (x ^ 2 + θ * x * y) ≤
        ((∑ i ∈ U, d i : ℕ) : ℝ) * (x ^ 2 + y ^ 2 + 2 * θ * x * y)
    · exact cutClaim_step hθ hx hy (IH hx hy) hd hs.1 hs.2
    · refine cutClaim_compl ?_
      have ht : 2 * ((m : ℝ) + 1) * (y ^ 2 + θ * y * x) ≤
          ((∑ i ∈ Uᶜ, d i : ℕ) : ℝ) * (y ^ 2 + x ^ 2 + 2 * θ * y * x) := by
        by_cases h1 : 1 ≤ ∑ i ∈ U, d i
        · have h2 := not_le.1 fun h => hs ⟨h1, h⟩
          nlinarith
        · have h3 : ((∑ i ∈ U, d i : ℕ) : ℝ) = 0 := by
            exact_mod_cast (by omega : ∑ i ∈ U, d i = 0)
          rw [h3, zero_add] at hst'
          rw [hst']
          have : 0 ≤ 2 * ((m : ℝ) + 1) * (x ^ 2 + θ * x * y) := by positivity
          nlinarith
      refine cutClaim_step hθ hy hx (IH hy hx) hd ?_ ht
      by_contra h1
      have h4 : ∑ i ∈ Uᶜ, d i = 0 := by omega
      refine hs ⟨by omega, ?_⟩
      have h5 : ((∑ i ∈ Uᶜ, d i : ℕ) : ℝ) = 0 := by exact_mod_cast h4
      rw [h5, add_zero] at hst'
      rw [hst']
      have : 0 ≤ 2 * ((m : ℝ) + 1) * (y ^ 2 + θ * x * y) := by positivity
      nlinarith

end CutBound

section Binomial

private lemma pow_mul_factorial_le (s k : ℕ) : s ^ k * s.factorial ≤ s ^ s * k.factorial := by
  rcases le_total s k with h | h
  · calc s ^ k * s.factorial = s ^ s * (s.factorial * s ^ (k - s)) := by
          rw [← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel_left]; ring
      _ ≤ s ^ s * k.factorial := Nat.mul_le_mul_left _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le s k)
    rw [Nat.sub_sub_self h] at h1
    calc s ^ k * s.factorial = s ^ k * (k.factorial * s.descFactorial (s - k)) := by rw [h1]
      _ ≤ s ^ k * (k.factorial * s ^ (s - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
      _ = s ^ s * k.factorial := by
          have h2 : s ^ s = s ^ k * s ^ (s - k) := by rw [← pow_add, Nat.add_sub_cancel' h]
          rw [h2]; ring

/-- The term `(s + t).choose s * s ^ s * t ^ t` is at least a proportion `1 / (s + t + 1)` of the
binomial expansion of `(s + t) ^ (s + t)`. -/
private lemma binomial_mode (s t : ℕ) :
    s.factorial * t.factorial * (s + t) ^ (s + t) ≤
      (s + t + 1) * (s + t).factorial * (s ^ s * t ^ t) := by
  rw [add_pow, mul_sum]
  have h : ∀ k ∈ range (s + t + 1), s.factorial * t.factorial *
      (s ^ k * t ^ (s + t - k) * (s + t).choose k) ≤ (s + t).factorial * (s ^ s * t ^ t) := by
    intro k hk
    have hk' : k ≤ s + t := Nat.lt_succ_iff.1 (mem_range.1 hk)
    calc s.factorial * t.factorial * (s ^ k * t ^ (s + t - k) * (s + t).choose k)
        = (s ^ k * s.factorial) * (t ^ (s + t - k) * t.factorial) * (s + t).choose k := by ring
      _ ≤ (s ^ s * k.factorial) * (t ^ t * (s + t - k).factorial) * (s + t).choose k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow_mul_factorial_le _ _)
            (pow_mul_factorial_le _ _))
      _ = ((s + t).choose k * k.factorial * (s + t - k).factorial) * (s ^ s * t ^ t) := by ring
      _ = (s + t).factorial * (s ^ s * t ^ t) := by rw [Nat.choose_mul_factorial_mul_factorial hk']
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_range, smul_eq_mul, mul_assoc]

private lemma two_pow_mul_factorial_mul (m : ℕ) :
    2 ^ m * m.factorial * (2 * m - 1).doubleFactorial = (2 * m).factorial := by
  rcases m with _ | m
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    have h2 : (2 * m + 1 + 1).doubleFactorial = 2 ^ (m + 1) * (m + 1).factorial :=
      Nat.doubleFactorial_two_mul (m + 1)
    rw [h2] at h
    exact h.symm

end Binomial

end

/-! ### Monotonicity of the contact process and the influence of one vertex -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Attractive

open Matrix

omit [DecidableEq V] in
private lemma nb_le_card (G : SimpleGraph V) (S : Finset V) (i : V) : nb G S i ≤ Fintype.card V :=
  card_le_univ _

omit [Fintype V] [DecidableEq V] in
private lemma nb_mono {G H : SimpleGraph V} (h : H ≤ G) (S : Finset V) (i : V) :
    nb H S i ≤ nb G S i := by
  classical
  unfold nb
  exact card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨hj.1, h hj.2⟩

omit [Fintype V] in
open Classical in
private lemma nb_insert (G : SimpleGraph V) {S : Finset V} {i : V} (hi : i ∉ S) (j : V) :
    nb G (insert i S) j = nb G S j + if G.Adj j i then 1 else 0 := by
  unfold nb
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hi])]
  · rw [Nat.add_zero]

/-- For an increasing function the generator increases with the graph and with the infection rate.
-/
private lemma gen_mono_graph {G H : SimpleGraph V} (hHG : H ≤ G) {lam lam' : ℝ} (h0 : 0 ≤ lam')
    (h1 : lam' ≤ lam) {f : Finset V → ℝ} (hf : ∀ S i, i ∉ S → f S ≤ f (insert i S))
    (S : Finset V) : gen H lam' f S ≤ gen G lam f S := by
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hf S i hi))
    exact mul_le_mul h1 (by exact_mod_cast nb_mono hHG S i) (Nat.cast_nonneg _) (h0.trans h1)

/-- The function `f` is increasing, and one more infected vertex raises it by at most `Λ`. -/
private def LipInc (Λ : ℝ) (f : Finset V → ℝ) : Prop :=
  ∀ S i, i ∉ S → 0 ≤ f (insert i S) - f S ∧ f (insert i S) - f S ≤ Λ

private lemma lipInc_step {H : SimpleGraph V} {lam Λ : ℝ} {D : ℕ} (hlam : 0 ≤ lam) (hΛ : 0 ≤ Λ)
    (hD : ∀ i, deg H i ≤ D) {f : Finset V → ℝ} (hf : LipInc Λ f) :
    LipInc ((Fintype.card V * (1 + lam * Fintype.card V) + lam * D) * Λ)
      (fun S => gen H lam f S + Fintype.card V * (1 + lam * Fintype.card V) * f S) := by
  classical
  set ρ : ℝ := 1 + lam * Fintype.card V with hρ
  intro S i hi
  obtain ⟨hδ0, hδ1⟩ := hf S i hi
  set δ := f (insert i S) - f S with hδ
  have hterm : ∀ j : V,
      0 ≤ ((if j ∈ insert i S then f ((insert i S).erase j) - f (insert i S)
        else lam * (nb H (insert i S) j : ℝ) * (f (insert j (insert i S)) - f (insert i S))) -
        (if j ∈ S then f (S.erase j) - f S else lam * (nb H S j : ℝ) * (f (insert j S) - f S))) +
        ρ * δ ∧
      ((if j ∈ insert i S then f ((insert i S).erase j) - f (insert i S)
        else lam * (nb H (insert i S) j : ℝ) * (f (insert j (insert i S)) - f (insert i S))) -
        (if j ∈ S then f (S.erase j) - f S else lam * (nb H S j : ℝ) * (f (insert j S) - f S))) +
        ρ * δ ≤ ρ * Λ + lam * (if H.Adj j i then 1 else 0) * Λ := by
    intro j
    have hnb : (nb H S j : ℝ) ≤ Fintype.card V := by exact_mod_cast nb_le_card H S j
    have hnb0 : (0 : ℝ) ≤ nb H S j := Nat.cast_nonneg _
    have hq : lam * (nb H S j : ℝ) ≤ ρ - 1 := by
      rw [hρ, add_sub_cancel_left]; exact mul_le_mul_of_nonneg_left hnb hlam
    have hq0 : 0 ≤ lam * (nb H S j : ℝ) := mul_nonneg hlam hnb0
    have hadj : 0 ≤ lam * (if H.Adj j i then (1 : ℝ) else 0) * Λ := by split_ifs <;> positivity
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left (mem_insert_self _ _), ite_eq_right hi, erase_insert hi]
      have e : f S - f (insert j S) - lam * (nb H S j : ℝ) * (f (insert j S) - f S) + ρ * δ =
        (ρ - 1 - lam * (nb H S j : ℝ)) * δ := by rw [hδ]; ring
      rw [e]
      constructor
      · exact mul_nonneg (by linarith) hδ0
      · nlinarith
    · by_cases hj : j ∈ S
      · rw [ite_eq_left (mem_insert_of_mem hj), ite_eq_left hj,
          erase_insert_of_ne (fun h => hji h.symm)]
        obtain ⟨he0, he1⟩ := hf (S.erase j) i (fun h => hi (mem_of_mem_erase h))
        constructor <;> nlinarith
      · have hj' : j ∉ insert i S := by simp [hji, hj]
        rw [ite_eq_right hj', ite_eq_right hj, insert_comm, nb_insert H hi]
        obtain ⟨he0, he1⟩ := hf (insert j S) i (by simp [hi, Ne.symm hji])
        obtain ⟨hg0, hg1⟩ := hf S j hj
        obtain ⟨hk0, hk1⟩ := hf (insert i S) j hj'
        rw [insert_comm] at hk0 hk1
        push_cast
        have ha0 : (0 : ℝ) ≤ if H.Adj j i then 1 else 0 := by split_ifs <;> norm_num
        set a : ℝ := if H.Adj j i then 1 else 0
        have e : lam * ((nb H S j : ℝ) + a) * (f (insert i (insert j S)) - f (insert i S)) -
            lam * (nb H S j : ℝ) * (f (insert j S) - f S) + ρ * δ =
            lam * (nb H S j : ℝ) * (f (insert i (insert j S)) - f (insert j S)) +
            (ρ - lam * (nb H S j : ℝ)) * δ +
            lam * a * (f (insert i (insert j S)) - f (insert i S)) := by rw [hδ]; ring
        have hla : 0 ≤ lam * a := mul_nonneg hlam ha0
        rw [e]
        constructor
        · have h1 := mul_nonneg hq0 he0
          have h2 := mul_nonneg (by linarith : 0 ≤ ρ - lam * (nb H S j : ℝ)) hδ0
          have h3 := mul_nonneg hla hk0
          linarith
        · have h1 := mul_le_mul_of_nonneg_left he1 hq0
          have h2 := mul_le_mul_of_nonneg_left hδ1
            (by linarith : 0 ≤ ρ - lam * (nb H S j : ℝ))
          have h3 := mul_le_mul_of_nonneg_left hk1 hla
          linarith
  have hsum : gen H lam f (insert i S) + Fintype.card V * ρ * f (insert i S) -
      (gen H lam f S + Fintype.card V * ρ * f S) = ∑ j : V,
      (((if j ∈ insert i S then f ((insert i S).erase j) - f (insert i S)
        else lam * (nb H (insert i S) j : ℝ) * (f (insert j (insert i S)) - f (insert i S))) -
        (if j ∈ S then f (S.erase j) - f S else lam * (nb H S j : ℝ) * (f (insert j S) - f S))) +
        ρ * δ) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hδ]
    unfold gen
    ring
  have hdeg : ∑ j : V, (if H.Adj j i then (1 : ℝ) else 0) = deg H i := by
    rw [sum_boole, deg]
    congr 2
    ext j
    simp [H.adj_comm]
  constructor
  · simp only
    rw [hsum]
    exact sum_nonneg fun j _ => (hterm j).1
  · simp only
    rw [hsum]
    refine (sum_le_sum fun j _ => (hterm j).2).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum, hdeg]
    have h1 : (deg H i : ℝ) ≤ D := by exact_mod_cast hD i
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hlam) hΛ
    linarith

/-- The contact process preserves increasing functions, and in a graph with degrees at most `D` the
effect of one infected vertex grows at most by the factor `exp (lam * D * t)`. -/
private lemma semi_lipInc {H : SimpleGraph V} {lam Λ : ℝ} {D : ℕ} (hlam : 0 ≤ lam) (hΛ : 0 ≤ Λ)
    (hD : ∀ i, deg H i ≤ D) {f : Finset V → ℝ} (hf : LipInc Λ f) {t : ℝ} (ht : 0 ≤ t) :
    LipInc (Real.exp (lam * D * t) * Λ) (semi (contactRateMatrix H lam) t f) := by
  let := Matrix.linftyOpNormedRing (n := Finset V) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Finset V) (α := ℝ)
  set c : ℝ := Fintype.card V * (1 + lam * Fintype.card V) with hc
  set A : Matrix (Finset V) (Finset V) ℝ := contactRateMatrix H lam + c • 1 with hA
  have hc0 : 0 ≤ c := by positivity
  have hAf : ∀ g : Finset V → ℝ, A *ᵥ g = fun S => gen H lam g S + c * g S := by
    intro g
    funext S
    rw [hA, add_mulVec, Pi.add_apply, contact_mulVec, smul_mulVec, one_mulVec]
    rfl
  have hpow : ∀ k : ℕ, LipInc ((c + lam * D) ^ k * Λ) (A ^ k *ᵥ f) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ' A, ← Matrix.mulVec_mulVec, hAf, pow_succ', mul_assoc]
      exact lipInc_step hlam (by positivity) hD ih
  have hsum : ∀ S, HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) * (A ^ k *ᵥ f) S)
      (semi A t f S) := by
    intro S
    have h1 : ∀ T, HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) S T)
        (ctmcTransition A t S T) := fun T =>
      Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)) S) T
    have h2 := hasSum_sum fun T (_ : T ∈ univ) => (h1 T).mul_right (f T)
    refine h2.congr_fun ?_ |> fun h => h
    intro k
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  have hexp : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) * ((c + lam * D) ^ k * Λ))
      (Real.exp (t * (c + lam * D)) * Λ) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * (c + lam * D))).mul_right Λ
    rw [← Real.exp_eq_exp_ℝ] at h1
    refine h1.congr_fun ?_ |> fun h => h
    intro k
    simp only [smul_eq_mul, mul_pow]
    ring
  have hsemi : ∀ S, semi (contactRateMatrix H lam) t f S = Real.exp (-(c * t)) * semi A t f S := by
    intro S
    simp only [semi, ctmcTransition_eq_exp_smul_uniformized (contactRateMatrix H lam) c t,
      smul_mulVec, Pi.smul_apply, smul_eq_mul, ← hA]
  intro S i hi
  have hd := (hsum (insert i S)).sub (hsum S)
  have hw : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ)⁻¹ * t ^ k := fun k => by positivity
  have h1 : 0 ≤ semi A t f (insert i S) - semi A t f S := hd.nonneg fun k => by
    rw [← mul_sub]; exact mul_nonneg (hw k) (hpow k S i hi).1
  have h2 : semi A t f (insert i S) - semi A t f S ≤ Real.exp (t * (c + lam * D)) * Λ :=
    hasSum_le (fun k => by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hpow k S i hi).2 (hw k)) hd hexp
  rw [hsemi, hsemi, ← mul_sub]
  refine ⟨mul_nonneg (Real.exp_pos _).le h1, ?_⟩
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end Attractive

end

/-! ### Persistence of the infection on a star -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section StarGen

/-- A function of the state of the centre `x` and of the number of infected leaves in `L`: `A` if
`x` is infected, and `B` if it is healthy. -/
private def starFn (x : V) (L : Finset V) (A B : ℕ → ℝ) (S : Finset V) : ℝ :=
  if x ∈ S then A #(S ∩ L) else B #(S ∩ L)

/-- An upper bound for the generator on `starFn x L A B`, if `A ≤ B` are decreasing and the vertices
of `L` are neighbours of `x`. -/
private lemma gen_starFn_le {H : SimpleGraph V} {lam : ℝ} (hlam : 0 ≤ lam) {x : V} {L : Finset V}
    (hL : ∀ j ∈ L, H.Adj x j) {A B : ℕ → ℝ} (hA : ∀ l, A (l + 1) ≤ A l)
    (hB : ∀ l, B (l + 1) ≤ B l) (hAB : ∀ l, A l ≤ B l) (S : Finset V) :
    gen H lam (starFn x L A B) S ≤
      if x ∈ S then (B #(S ∩ L) - A #(S ∩ L)) + #(S ∩ L) * (A (#(S ∩ L) - 1) - A #(S ∩ L)) +
        lam * ((#L : ℝ) - #(S ∩ L)) * (A (#(S ∩ L) + 1) - A #(S ∩ L))
      else lam * #(S ∩ L) * (A #(S ∩ L) - B #(S ∩ L)) +
        #(S ∩ L) * (B (#(S ∩ L) - 1) - B #(S ∩ L)) := by
  classical
  have hxL : x ∉ L := fun h => (hL x h).ne rfl
  set l := #(S ∩ L) with hl
  -- the contributions of the single vertices
  set X : ℝ := if x ∈ S then B l - A l else lam * l * (A l - B l) with hX
  set P : ℝ := if x ∈ S then A (l - 1) - A l else B (l - 1) - B l with hP
  set N : ℝ := if x ∈ S then lam * (A (l + 1) - A l) else 0 with hN
  have hterm : ∀ i : V, (if i ∈ S then starFn x L A B (S.erase i) - starFn x L A B S
      else lam * (nb H S i : ℝ) * (starFn x L A B (insert i S) - starFn x L A B S)) ≤
      (if i = x then X else 0) + if i ∈ L then (if i ∈ S then P else N) else 0 := by
    intro i
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left rfl, ite_eq_right hxL, add_zero]
      have h1 : S.erase i ∩ L = S ∩ L := by
        rw [erase_inter, erase_eq_of_notMem (by simp [hxL])]
      have h2 : insert i S ∩ L = S ∩ L := insert_inter_of_notMem hxL
      by_cases hi : i ∈ S
      · simp only [starFn, hi, ite_true, notMem_erase, ite_false, h1, hX, ← hl]
        exact le_rfl
      · simp only [starFn, hi, ite_false, mem_insert_self, ite_true, h2, hX, ← hl]
        refine mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left ?_ hlam)
          (sub_nonpos.2 (hAB l))
        have : l ≤ nb H S i := card_le_card fun j hj => by
          rw [mem_inter] at hj
          exact mem_filter.2 ⟨hj.1, hL j hj.2⟩
        exact_mod_cast this
    · rw [ite_eq_right hix, zero_add]
      have hx1 : x ∈ S.erase i ↔ x ∈ S := by simp [Ne.symm hix]
      have hx2 : x ∈ insert i S ↔ x ∈ S := by simp [Ne.symm hix]
      by_cases hiL : i ∈ L
      · rw [ite_eq_left hiL]
        by_cases hi : i ∈ S
        · have h1 : #(S.erase i ∩ L) = l - 1 := by
            rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨hi, hiL⟩)]
          simp only [starFn, hi, ite_true, hx1, h1, ← hl, hP]
          by_cases hx : x ∈ S <;> simp [hx]
        · have h1 : #(insert i S ∩ L) = l + 1 := by
            rw [insert_inter_of_mem hiL, card_insert_of_notMem (by simp [hi])]
          simp only [starFn, hi, ite_false, hx2, h1, ← hl, hN]
          by_cases hx : x ∈ S
          · simp only [hx, ite_true]
            refine mul_le_mul_of_nonpos_right ?_ (sub_nonpos.2 (hA l))
            have h2 : 1 ≤ nb H S i := card_pos.2 ⟨x, mem_filter.2 ⟨hx, (hL i hiL).symm⟩⟩
            have h3 : (1 : ℝ) ≤ nb H S i := by exact_mod_cast h2
            nlinarith
          · simp only [hx, ite_false]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hB l))
      · rw [ite_eq_right hiL]
        have h1 : S.erase i ∩ L = S ∩ L := by
          rw [erase_inter, erase_eq_of_notMem (by simp [hiL])]
        have h2 : insert i S ∩ L = S ∩ L := insert_inter_of_notMem hiL
        by_cases hi : i ∈ S
        · simp [starFn, hi, hx1, h1]
        · simp [starFn, hi, hx2, h2]
  refine (sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq' univ x (fun _ => X), ite_eq_left (mem_univ x), ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← sum_filter_add_sum_filter_not L (fun i => i ∈ S)]
  have h1 : ∑ i ∈ L with i ∈ S, (if i ∈ S then P else N) = l * P := by
    rw [sum_congr rfl fun i hi => ite_eq_left (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, hl,
      filter_mem_eq_inter, inter_comm]
  have h2 : ∑ i ∈ L with i ∉ S, (if i ∈ S then P else N) = ((#L : ℝ) - l) * N := by
    rw [sum_congr rfl fun i hi => ite_eq_right (mem_filter.1 hi).2, sum_const, nsmul_eq_mul]
    have h3 := card_filter_add_card_filter_not (s := L) (fun i => i ∈ S)
    rw [filter_mem_eq_inter, inter_comm, ← hl] at h3
    have h4 : ((l : ℝ)) + #(L.filter fun i => i ∉ S) = #L := by exact_mod_cast h3
    rw [← h4]; ring
  rw [h1, h2, hX, hP, hN]
  by_cases hx : x ∈ S
  · simp only [hx, ite_true]; ring
  · simp only [hx, ite_false]; ring

end StarGen

section StarAlive

variable {H : SimpleGraph V} {lam : ℝ} {x : V} {L : Finset V}

/-- A function of the state of a star that is `1 + ω` if the star is healthy, at most `1` if its
centre is infected, and has small drift. -/
private lemma star_drift (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : ∀ j ∈ L, H.Adj x j) {ω : ℝ}
    (hω : 1 ≤ ω) (hωL : ω ≤ lam ^ 2 * #L / 8) (S : Finset V) :
    gen H lam (starFn x L (fun l => (1 / (1 + lam / 2)) ^ l)
      (fun l => (1 + ω) * (1 / (1 + lam / 2)) ^ l)) S ≤
      #L * (1 / (1 + lam / 2)) ^ ⌈lam * #L / 4⌉₊ := by
  set b : ℝ := 1 / (1 + lam / 2) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  have hbl : b * (1 + lam / 2) = 1 := by rw [hb]; field_simp
  have hb3 : lam / 3 ≤ 1 - b := by nlinarith
  have hstep : ∀ l, b ^ (l + 1) ≤ b ^ l := fun l => pow_le_pow_of_le_one hb0.le hb1 (Nat.le_succ l)
  have h := gen_starFn_le hlam.le hL (A := fun l => b ^ l) (B := fun l => (1 + ω) * b ^ l) hstep
    (fun l => mul_le_mul_of_nonneg_left (hstep l) (by linarith))
    (fun l => by have : 0 ≤ b ^ l := by positivity
                 nlinarith) S
  refine h.trans ?_
  have hlL : #(S ∩ L) ≤ #L := card_le_card inter_subset_right
  set l := #(S ∩ L)
  have hlL' : (l : ℝ) ≤ #L := by exact_mod_cast hlL
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hbl0 : 0 < b ^ l := by positivity
  -- one leaf less
  have hpred : (l : ℝ) * b ^ (l - 1) = l * (b ^ l * (1 + lam / 2)) := by
    rcases l with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc (b ^ k), hbl, mul_one]
  have hR : 0 ≤ (#L : ℝ) * b ^ ⌈lam * #L / 4⌉₊ := by positivity
  split_ifs with hx
  · have e : (1 + ω) * b ^ l - b ^ l + l * (b ^ (l - 1) - b ^ l) +
        lam * ((#L : ℝ) - l) * (b ^ (l + 1) - b ^ l) =
        b ^ l * (ω + l * (lam / 2) - lam * ((#L : ℝ) - l) * (1 - b)) := by
      rw [mul_sub, hpred, pow_succ]; ring
    rw [e]
    have h1 : lam * ((#L : ℝ) - l) * (lam / 3) ≤ lam * ((#L : ℝ) - l) * (1 - b) :=
      mul_le_mul_of_nonneg_left hb3 (mul_nonneg hlam.le (by linarith))
    rcases lt_or_ge l ⌈lam * #L / 4⌉₊ with hlt | hge
    · have h2 : (l : ℝ) < lam * #L / 4 := Nat.lt_ceil.1 hlt
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos hbl0.le ?_) hR
      have h3 : (l : ℝ) * (lam / 2) ≤ lam ^ 2 * #L / 8 := by nlinarith
      have h4 : (l : ℝ) ≤ #L / 4 := by nlinarith
      have h5 : lam ^ 2 * #L / 4 ≤ lam * ((#L : ℝ) - l) * (lam / 3) := by
        have : 0 ≤ lam ^ 2 := by positivity
        nlinarith
      linarith
    · have h2 : b ^ l ≤ b ^ ⌈lam * #L / 4⌉₊ := pow_le_pow_of_le_one hb0.le hb1 hge
      have h3 : 0 ≤ lam * ((#L : ℝ) - l) * (1 - b) :=
        mul_nonneg (mul_nonneg hlam.le (by linarith)) (by linarith)
      have h4 : lam ^ 2 ≤ 1 := by nlinarith
      have h5 : ω + l * (lam / 2) - lam * ((#L : ℝ) - l) * (1 - b) ≤ #L := by nlinarith
      calc b ^ l * (ω + l * (lam / 2) - lam * ((#L : ℝ) - l) * (1 - b)) ≤ b ^ l * #L :=
            mul_le_mul_of_nonneg_left h5 hbl0.le
        _ ≤ b ^ ⌈lam * #L / 4⌉₊ * #L := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = _ := by ring
  · refine le_trans ?_ hR
    have e : lam * l * (b ^ l - (1 + ω) * b ^ l) + l * ((1 + ω) * b ^ (l - 1) - (1 + ω) * b ^ l) =
        l * b ^ l * ((1 + ω) * (lam / 2) - lam * ω) := by
      have : (l : ℝ) * ((1 + ω) * b ^ (l - 1) - (1 + ω) * b ^ l) =
          (1 + ω) * (l * b ^ (l - 1)) - (1 + ω) * (l * b ^ l) := by ring
      rw [this, hpred]; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)

/-- For a short time `u`, the probability that `x` is healthy at time `u` is at most `u` if `x` is
infected at time `0`, and at most `u + exp (-lam * u / 2) ^ l` if `x` has `l` infected leaves. -/
private lemma star_short (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : ∀ j ∈ L, H.Adj x j) {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (S : Finset V) :
    semi (contactRateMatrix H lam) u (fun S' => if x ∈ S' then 0 else 1) S ≤
      u + if x ∈ S then 0 else Real.exp (-(lam / 2 * u)) ^ #(S ∩ L) := by
  have hQ := isRateMatrix_contact H hlam.le
  have h := semi_comparison hQ hu
    (fun s S' => s + if x ∈ S' then 0 else Real.exp (-(lam / 2 * s)) ^ #(S' ∩ L))
    (fun s S' => 1 + if x ∈ S' then 0 else
      #(S' ∩ L) * Real.exp (-(lam / 2 * s)) ^ #(S' ∩ L) * (-(lam / 2))) ?_ ?_ S
  · simpa using h
  · intro s _ S'
    refine (hasDerivAt_id s).add ?_
    split_ifs with hx
    · exact hasDerivAt_const s 0
    · simp only [← Real.exp_nat_mul]
      have h1 : HasDerivAt (fun r : ℝ => (#(S' ∩ L) : ℝ) * -(lam / 2 * r))
          ((#(S' ∩ L) : ℝ) * -(lam / 2 * 1)) s :=
        (((hasDerivAt_id s).const_mul (lam / 2)).neg).const_mul _
      refine h1.exp.congr_deriv ?_
      ring
  · intro s hs S'
    rw [contact_mulVec]
    have hβ0 : 0 ≤ lam / 2 * s := mul_nonneg (by linarith) hs.1
    have hβ1 : lam / 2 * s ≤ 1 / 4 := by nlinarith [hs.2]
    set z : ℝ := Real.exp (-(lam / 2 * s)) with hz
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hzinv : z * Real.exp (lam / 2 * s) = 1 := by rw [hz, ← Real.exp_add]; simp
    have hexp : Real.exp (lam / 2 * s) ≤ 1 + lam / 2 := by
      have h1 := Real.exp_bound' hβ0 (by linarith : lam / 2 * s ≤ 1) (n := 1) (by norm_num)
      norm_num at h1
      nlinarith [hs.2]
    have hstep : ∀ l, z ^ (l + 1) ≤ z ^ l := fun l =>
      pow_le_pow_of_le_one hz0.le hz1 (Nat.le_succ l)
    have h1 := gen_starFn_le hlam.le hL (A := fun _ => s) (B := fun l => s + z ^ l)
      (fun _ => le_rfl) (fun l => by simpa using hstep l)
      (fun l => by have : 0 ≤ z ^ l := by positivity
                   linarith) S'
    have e : (fun S'' : Finset V => s + if x ∈ S'' then 0 else z ^ #(S'' ∩ L)) =
        starFn x L (fun _ => s) (fun l => s + z ^ l) := by
      funext S''
      unfold starFn
      split_ifs <;> simp
    rw [e]
    refine h1.trans ?_
    set l := #(S' ∩ L)
    have hzl : 0 < z ^ l := by positivity
    have hzl1 : z ^ l ≤ 1 := pow_le_one₀ hz0.le hz1
    split_ifs with hx
    · simp only [sub_self, mul_zero, add_zero]
      linarith
    · have hpred : (l : ℝ) * z ^ (l - 1) = l * (z ^ l * Real.exp (lam / 2 * s)) := by
        rcases l with _ | k
        · simp
        · rw [Nat.add_sub_cancel, pow_succ, mul_assoc (z ^ k), hzinv, mul_one]
      have e2 : lam * l * (s - (s + z ^ l)) + l * (s + z ^ (l - 1) - (s + z ^ l)) =
          l * z ^ l * (Real.exp (lam / 2 * s) - 1 - lam) := by
        have : (l : ℝ) * (s + z ^ (l - 1) - (s + z ^ l)) = l * z ^ (l - 1) - l * z ^ l := by ring
        rw [this, hpred]; ring
      rw [e2]
      have h2 : (l : ℝ) * z ^ l * (Real.exp (lam / 2 * s) - 1 - lam) ≤
          l * z ^ l * (-(lam / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith

/-- An infected centre of a star is infected at each time up to `T` with probability close to `1`,
if the star has many leaves and `T` is not too large. -/
private lemma star_alive (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : ∀ j ∈ L, H.Adj x j) {ω : ℝ}
    (hω : 1 ≤ ω) (hωL : ω ≤ lam ^ 2 * #L / 8) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {e' T t : ℝ} (he : 0 < e')
    (ht : 0 ≤ t) (htT : t ≤ T) {S : Finset V} (hx : x ∈ S) :
    semi (contactRateMatrix H lam) t (fun S' => if x ∈ S' then 0 else 1) S ≤
      1 / (m₀ + 1) + e' + (1 + T * (#L * (1 / (1 + lam / 2)) ^ ⌈lam * #L / 4⌉₊)) /
        ((1 + ω) * e' ^ m₀) := by
  have hQ := isRateMatrix_contact H hlam.le
  set b : ℝ := 1 / (1 + lam / 2) with hb
  set κ : ℝ := #L * b ^ ⌈lam * #L / 4⌉₊ with hκ
  have hb0 : 0 < b := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hT : 0 ≤ T := ht.trans htT
  set u : ℝ := 1 / (m₀ + 1) with hu
  have hm₀' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hum : u * ((m₀ : ℝ) + 1) = 1 := by rw [hu]; field_simp
  have hlast : 0 ≤ (1 + T * κ) / ((1 + ω) * e' ^ m₀) := by positivity
  rcases le_or_gt t u with htu | htu
  · have h1 := star_short hlam hlam1 hL ht (htu.trans hu1) S
    rw [ite_eq_left hx] at h1
    linarith
  set F := starFn x L (fun l => b ^ l) (fun l => (1 + ω) * b ^ l) with hF
  have hω0 : (0 : ℝ) < 1 + ω := by linarith
  -- comparison of the short-time bound with `F`
  have hpt : ∀ S', (u + if x ∈ S' then 0 else Real.exp (-(lam / 2 * u)) ^ #(S' ∩ L)) ≤
      (u + e') * 1 + 1 / ((1 + ω) * e' ^ m₀) * F S' := by
    intro S'
    set l := #(S' ∩ L) with hl
    have hF0 : 0 ≤ F S' := by rw [hF]; unfold starFn; split_ifs <;> positivity
    have hF1 : 0 ≤ 1 / ((1 + ω) * e' ^ m₀) * F S' := by positivity
    split_ifs with hx'
    · linarith
    · set z : ℝ := Real.exp (-(lam / 2 * u)) ^ l with hz
      have hz0 : 0 < z := by positivity
      have hzb : z ^ (m₀ + 1) ≤ b ^ l := by
        rw [hz, ← pow_mul, mul_comm l, pow_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ l
        rw [← Real.exp_nat_mul]
        have e1 : ((m₀ + 1 : ℕ) : ℝ) * -(lam / 2 * u) = -(lam / 2) := by
          push_cast; linear_combination (-(lam / 2)) * hum
        rw [e1, Real.exp_neg, hb, one_div]
        refine inv_anti₀ (by positivity) ?_
        linarith [Real.add_one_le_exp (lam / 2)]
      have hFl : F S' = (1 + ω) * b ^ l := by rw [hF]; unfold starFn; rw [ite_eq_right hx']
      have e2 : 1 / ((1 + ω) * e' ^ m₀) * F S' = b ^ l / e' ^ m₀ := by
        rw [hFl]; field_simp
      rw [e2, mul_one]
      have h2 : z ≤ e' + b ^ l / e' ^ m₀ := by
        rcases le_or_gt z e' with h3 | h3
        · have : 0 ≤ b ^ l / e' ^ m₀ := by positivity
          linarith
        · have h4 : z ≤ b ^ l / e' ^ m₀ := by
            rw [le_div_iff₀ (by positivity)]
            refine le_trans ?_ hzb
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h3.le m₀) hz0.le
          linarith
      linarith
  have e3 : t = (t - u) + u := by ring
  have h1 : semi (contactRateMatrix H lam) t (fun S' => if x ∈ S' then 0 else 1) S ≤
      semi (contactRateMatrix H lam) (t - u)
        (fun S' => (u + e') * 1 + 1 / ((1 + ω) * e' ^ m₀) * F S') S := by
    conv_lhs => rw [e3, semi_add]
    exact semi_mono hQ (by linarith)
      (fun S' => (star_short hlam hlam1 hL hu0.le hu1 S').trans (hpt S')) S
  have h2 := semi_le_add_mul hQ (u := t - u) (by linarith) (f := F) (κ := κ)
    (fun S' => by rw [contact_mulVec]; exact star_drift hlam hlam1 hL hω hωL S') S
  have h3 : F S ≤ 1 := by
    rw [hF]; unfold starFn; rw [ite_eq_left hx]
    refine pow_le_one₀ hb0.le ?_
    rw [hb, div_le_one (by positivity)]; linarith
  have h4 : semi (contactRateMatrix H lam) (t - u) F S ≤ 1 + T * κ := by nlinarith
  rw [semi_lin _ _ _ (fun _ => 1) F, semi_const hQ] at h1
  refine h1.trans ?_
  have e4 : (1 + T * κ) / ((1 + ω) * e' ^ m₀) = 1 / ((1 + ω) * e' ^ m₀) * (1 + T * κ) := by ring
  rw [mul_one, e4]
  have : 0 ≤ 1 / ((1 + ω) * e' ^ m₀) := by positivity
  have := mul_le_mul_of_nonneg_left h4 this
  linarith

end StarAlive

end

/-! ### Transmission along paths and repeated trials -/

section

section Trials

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

/-- One trial of length `k`: the expectation of `ψ * f` at time `k`. If `ψ` is the indicator of an
event, the iterates keep the event at the end of each trial. -/
private noncomputable def trial (Q : Matrix ι ι ℝ) (k : ℝ) (ψ : ι → ℝ) (f : ι → ℝ) : ι → ℝ :=
  semi Q k fun i => ψ i * f i

private lemma trial_mono (hQ : IsRateMatrix Q) {k : ℝ} (hk : 0 ≤ k) {ψ : ι → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (n : ℕ) : ∀ {f g : ι → ℝ}, (∀ i, f i ≤ g i) → ∀ i, (trial Q k ψ)^[n] f i ≤
      (trial Q k ψ)^[n] g i := by
  induction n with
  | zero => intro f g h i; exact h i
  | succ n ih =>
    intro f g h i
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fun j => semi_mono hQ hk (fun l => mul_le_mul_of_nonneg_left (h l) (hψ l)) j) i

private lemma trial_lin (k : ℝ) (ψ : ι → ℝ) (n : ℕ) : ∀ (a b : ℝ) (f g : ι → ℝ) (i : ι),
    (trial Q k ψ)^[n] (fun j => a * f j + b * g j) i =
      a * (trial Q k ψ)^[n] f i + b * (trial Q k ψ)^[n] g i := by
  induction n with
  | zero => intro a b f g i; rfl
  | succ n ih =>
    intro a b f g i
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    have e : trial Q k ψ (fun j => a * f j + b * g j) =
        fun j => a * trial Q k ψ f j + b * trial Q k ψ g j := by
      funext j
      rw [trial, trial, trial, ← semi_lin]
      congr 1
      funext l
      ring
    rw [e]

private lemma trial_le_semi (hQ : IsRateMatrix Q) {k : ℝ} (hk : 0 ≤ k) {ψ : ι → ℝ}
    (hψ : ∀ i, 0 ≤ ψ i)
    (hψ1 : ∀ i, ψ i ≤ 1) (n : ℕ) : ∀ {f : ι → ℝ}, (∀ i, 0 ≤ f i) → ∀ i,
      0 ≤ (trial Q k ψ)^[n] f i ∧ (trial Q k ψ)^[n] f i ≤ semi Q (n * k) f i := by
  induction n with
  | zero => intro f h i; simpa [semi_zero] using h i
  | succ n ih =>
    intro f h i
    rw [Function.iterate_succ_apply]
    have h0 : ∀ j, 0 ≤ trial Q k ψ f j := fun j => by
      have := semi_mono hQ hk (f := fun _ => 0) (fun l => mul_nonneg (hψ l) (h l)) j
      rwa [semi_const hQ] at this
    refine ⟨(ih h0 i).1, (ih h0 i).2.trans ?_⟩
    have e : ((n + 1 : ℕ) : ℝ) * k = n * k + k := by push_cast; ring
    rw [e, semi_add]
    exact semi_mono hQ (by positivity) (fun j => semi_mono hQ hk
      (fun l => mul_le_of_le_one_left (h l) (hψ1 l)) j) i

/-- Repeated trials. Let `ψ` be `{0, 1}`-valued and `φ` be nonnegative, with `0 ≤ k`,
`0 ≤ ρ ≤ 1`, and `0 ≤ ε`. Suppose that up to time `T` whenever `ψ i = 0` we have
`semi Q t ψ i ≤ ε`, that `semi Q t φ i₀ ≤ ε` for `0 ≤ t ≤ T`, and that `semi Q k ψ i ≤ 1 - ρ *
(1 - φ i)` for every `i`. Then for every `τ` with `j * k ≤ τ ≤ T`, `semi Q τ ψ i₀ ≤ (1 - ρ) ^ j +
2 * ε`. -/
private lemma trials_bound (hQ : IsRateMatrix Q) {k T τ ρ ε : ℝ} (hk : 0 ≤ k) (hρ1 : ρ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hε : 0 ≤ ε) {ψ φ : ι → ℝ} (hψ : ∀ i, ψ i = 0 ∨ ψ i = 1) (hφ : ∀ i, 0 ≤ φ i)
    (hx : ∀ i, ψ i = 0 → ∀ t, 0 ≤ t → t ≤ T → semi Q t ψ i ≤ ε) {i₀ : ι}
    (hy : ∀ t, 0 ≤ t → t ≤ T → semi Q t φ i₀ ≤ ε)
    (hstep : ∀ i, semi Q k ψ i ≤ 1 - ρ * (1 - φ i)) {j : ℕ} (hjτ : j * k ≤ τ) (hτT : τ ≤ T) :
    semi Q τ ψ i₀ ≤ (1 - ρ) ^ j + 2 * ε := by
  have hψ0 : ∀ i, 0 ≤ ψ i := fun i => by rcases hψ i with h | h <;> rw [h]; norm_num
  have hψ1 : ∀ i, ψ i ≤ 1 := fun i => by rcases hψ i with h | h <;> rw [h]; norm_num
  set M := trial Q k ψ with hM
  have hM1 : M (fun _ => 1) = semi Q k ψ := by rw [hM, trial]; simp
  have hmono : ∀ n : ℕ, n ≤ j → (n : ℝ) * k ≤ j * k := fun n hn =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hk
  have ha0 : ∀ n, 0 ≤ M^[n] (fun _ => 1) i₀ := fun n =>
    (trial_le_semi hQ hk hψ0 hψ1 n (fun _ => zero_le_one) i₀).1
  -- no success in the first `n` trials
  have ha : ∀ n : ℕ, n ≤ j → M^[n] (fun _ => 1) i₀ ≤ (1 - ρ) ^ n + ε := by
    intro n
    induction n with
    | zero => intro _; simp [hε]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply, hM1]
      have h2 := trial_mono hQ hk hψ0 n (f := semi Q k ψ)
        (g := fun i => (1 - ρ) * 1 + ρ * φ i) (fun i => (hstep i).trans (le_of_eq (by ring))) i₀
      rw [trial_lin] at h2
      have h3 := (trial_le_semi hQ hk hψ0 hψ1 n hφ i₀).2.trans
        (hy _ (by positivity) ((hmono n (by omega)).trans (hjτ.trans hτT)))
      have h4 := mul_le_mul_of_nonneg_left h3 hρ0
      have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hρ1)
      rw [pow_succ]
      nlinarith
  have hc : ∀ n : ℕ, n ≤ j → semi Q τ ψ i₀ ≤
      M^[n] (semi Q (τ - n * k) ψ) i₀ + ε * (1 - M^[n] (fun _ => 1) i₀) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      refine (ih (by omega)).trans ?_
      have hnk := (hmono (n + 1) hn).trans hjτ
      push_cast at hnk
      set g := semi Q (τ - (n + 1 : ℕ) * k) ψ with hg
      have hs0 : 0 ≤ τ - ((n + 1 : ℕ) : ℝ) * k := by push_cast; linarith
      have hsT : τ - ((n + 1 : ℕ) : ℝ) * k ≤ T := by
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hk]
      have e1 : semi Q (τ - n * k) ψ = semi Q k g := by
        rw [hg, ← semi_add]; congr 1; push_cast; ring
      have h1 : ∀ i, semi Q k g i ≤ 1 * M g i + 1 * (ε * 1 + (-ε) * M (fun _ => 1) i) := by
        intro i
        have h2 : ∀ l, g l ≤ 1 * (ψ l * g l) + ε * (1 * 1 + (-1) * ψ l) := by
          intro l
          rcases hψ l with h | h
          · rw [h]
            have := hx l h _ hs0 hsT
            rw [← hg] at this
            linarith
          · rw [h]; linarith
        have h3 := semi_mono hQ hk h2 i
        rw [semi_lin, semi_lin, semi_const hQ] at h3
        rw [hM1]
        refine h3.trans (le_of_eq ?_)
        rw [hM, trial]
        ring
      have h4 := trial_mono hQ hk hψ0 n h1 i₀
      rw [trial_lin, trial_lin, ← hM, ← Function.iterate_succ_apply M n g,
        ← Function.iterate_succ_apply M n] at h4
      rw [e1]
      linarith
  have h1 := hc j le_rfl
  have h2 : M^[j] (semi Q (τ - j * k) ψ) i₀ ≤ M^[j] (fun _ => 1) i₀ := by
    refine trial_mono hQ hk hψ0 j (fun i => ?_) i₀
    have := semi_mono hQ (sub_nonneg.2 hjτ) hψ1 i
    rwa [semi_const hQ] at this
  have h3 := ha j le_rfl
  have h4 := mul_nonneg hε (ha0 j)
  linarith

end Trials

section Path

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The indicator that `v` is healthy. -/
private def well (v : V) (S : Finset V) : ℝ := if v ∈ S then 0 else 1

omit [Fintype V] in
private lemma well_or (v : V) (S : Finset V) : well v S = 0 ∨ well v S = 1 := by
  unfold well; split_ifs <;> simp

private lemma gen_lin (H : SimpleGraph V) (lam a b : ℝ) (f g : Finset V → ℝ) (S : Finset V) :
    gen H lam (fun S' => a * f S' + b * g S') S = a * gen H lam f S + b * gen H lam g S := by
  unfold gen
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma gen_well (H : SimpleGraph V) (lam : ℝ) (v : V) (S : Finset V) :
    gen H lam (well v) S = if v ∈ S then 1 else -(lam * nb H S v) := by
  unfold gen
  rw [sum_eq_single v]
  · by_cases h : v ∈ S <;> simp [well, h]
  · intro i _ hi
    have h1 : v ∈ S.erase i ↔ v ∈ S := by simp [Ne.symm hi]
    have h2 : v ∈ insert i S ↔ v ∈ S := by simp [Ne.symm hi]
    simp [well, h2, Ne.symm hi]
  · intro h; exact absurd (mem_univ v) h

/-- A lower bound for the probability that a neighbour of an infected vertex is infected one unit of
time later (`edge_step`). -/
private noncomputable def passProb (lam : ℝ) : ℝ := Real.exp (-1) * (1 - Real.exp (-lam))

private lemma passProb_pos {lam : ℝ} (hlam : 0 < lam) : 0 < passProb lam :=
  mul_pos (Real.exp_pos _) (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))

private lemma passProb_le_one (lam : ℝ) : passProb lam ≤ 1 := by
  unfold passProb
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h2 := Real.exp_pos (-lam)
  have h3 := Real.exp_pos (-1)
  nlinarith

/-- Along an edge `H.Adj v' v`, if `v` is initially infected (`well v S = 0`), then at time `1` the
endpoint `v'` is healthy with probability at most `1 - passProb lam`. -/
private lemma edge_step {H : SimpleGraph V} {lam : ℝ} (hlam : 0 ≤ lam) {v v' : V} (h : H.Adj v' v)
    (S : Finset V) : semi (contactRateMatrix H lam) 1 (well v') S ≤
      1 - passProb lam * (1 - well v S) := by
  have hQ := isRateMatrix_contact H hlam
  have key := semi_comparison hQ zero_le_one
    (fun s S' => 1 - Real.exp (-s) * (1 - Real.exp (-(lam * s))) * (1 - well v S') -
      Real.exp (-s) * Real.exp (-(lam * s)) * (1 - well v' S'))
    (fun s S' => Real.exp (-s) * (1 - Real.exp (-(lam * s))) * (1 - well v S') -
      lam * (Real.exp (-s) * Real.exp (-(lam * s))) * (1 - well v S') +
      (1 + lam) * (Real.exp (-s) * Real.exp (-(lam * s))) * (1 - well v' S')) ?_ ?_ S
  · have h1 : 0 ≤ Real.exp (-1) * Real.exp (-lam) * (1 - well v' S) :=
      mul_nonneg (by positivity) (sub_nonneg.2 (by rcases well_or v' S with h | h <;> rw [h]; simp))
    have h2 : (fun S' : Finset V => well v' S') = well v' := rfl
    simp only [neg_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, sub_zero, one_mul, mul_one,
      sub_sub_cancel, h2] at key
    rw [passProb]
    linarith
  · intro s _ S'
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-s) * -1) s :=
      (hasDerivAt_id s).neg.exp
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(lam * r))) (Real.exp (-(lam * s)) *
        -(lam * 1)) s := ((hasDerivAt_id s).const_mul lam).neg.exp
    refine (((h1.mul (h2.const_sub 1)).mul_const (1 - well v S')).const_sub 1 |>.sub
      ((h1.mul h2).mul_const (1 - well v' S'))).congr_deriv ?_
    ring
  · intro s hs S'
    rw [contact_mulVec]
    set A := Real.exp (-s) * (1 - Real.exp (-(lam * s))) with hA
    set B := Real.exp (-s) * Real.exp (-(lam * s)) with hB
    have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hs.1])))
    have hB0 : 0 ≤ B := by positivity
    have e : (fun S'' : Finset V => 1 - A * (1 - well v S'') - B * (1 - well v' S'')) =
        fun S'' => 1 * (A * well v S'' + B * well v' S'') + (1 - A - B) * 1 := by
      funext S''; ring
    have h0 : gen H lam (fun _ => (1 : ℝ)) S' = 0 := by simp [gen]
    rw [e, gen_lin H lam 1 (1 - A - B) (fun S'' => A * well v S'' + B * well v' S'') (fun _ => 1),
      gen_lin, gen_well, gen_well, h0]
    have hn : (0 : ℝ) ≤ nb H S' v := Nat.cast_nonneg _
    have hn' : (0 : ℝ) ≤ nb H S' v' := Nat.cast_nonneg _
    have hv : v ∈ S' → (1 : ℝ) ≤ nb H S' v' := fun hv => by
      have : 1 ≤ nb H S' v' := card_pos.2 ⟨v, by classical exact mem_filter.2 ⟨hv, h⟩⟩
      exact_mod_cast this
    unfold well
    by_cases h1 : v ∈ S' <;> by_cases h2 : v' ∈ S'
    · simp only [h1, h2, ite_true]; nlinarith [mul_nonneg hlam hB0]
    · simp only [h1, h2, ite_true, ite_false]
      have := mul_le_mul_of_nonneg_left (hv h1) (mul_nonneg hB0 hlam)
      nlinarith
    · simp only [h1, h2, ite_true, ite_false]
      have := mul_nonneg hA0 (mul_nonneg hlam hn)
      have := mul_nonneg hlam hB0
      nlinarith
    · simp only [h1, h2, ite_false]
      have := mul_nonneg hA0 (mul_nonneg hlam hn)
      have := mul_nonneg hB0 (mul_nonneg hlam hn')
      nlinarith

open Classical in
/-- The vertices within distance `r` of `A` in `H`. -/
private noncomputable def ball (H : SimpleGraph V) (A : Finset V) : ℕ → Finset V
  | 0 => A
  | r + 1 => ball H A r ∪ univ.filter fun x => ∃ z ∈ ball H A r, H.Adj x z

/-- For each vertex `x` in the ball of radius `r` around `A` there are `y ∈ A` and `k ≤ r` such
that, if `y` is infected, then `x` is infected at time `k` with probability at least `passProb lam ^
k`. -/
private lemma reach {H : SimpleGraph V} {lam : ℝ} (hlam : 0 ≤ lam) (A : Finset V) (r : ℕ) :
    ∀ x ∈ ball H A r, ∃ y ∈ A, ∃ k ≤ r, ∀ S,
      semi (contactRateMatrix H lam) k (well x) S ≤ 1 - passProb lam ^ k * (1 - well y S) := by
  classical
  have hQ := isRateMatrix_contact H hlam
  have hp0 : 0 ≤ passProb lam := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  induction r with
  | zero =>
    intro x hx
    exact ⟨x, hx, 0, le_rfl, fun S => by simp [semi_zero]⟩
  | succ r ih =>
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨y, hy, k, hk, h⟩ := ih x hx
      exact ⟨y, hy, k, by omega, h⟩
    · obtain ⟨z, hz, hxz⟩ := (mem_filter.1 hx).2
      obtain ⟨y, hy, k, hk, h⟩ := ih z hz
      refine ⟨y, hy, k + 1, by omega, fun S => ?_⟩
      push_cast
      rw [semi_add]
      have h1 := semi_mono hQ (Nat.cast_nonneg k) (f := semi (contactRateMatrix H lam) 1 (well x))
        (g := fun S' => (1 - passProb lam) * 1 + passProb lam * well z S')
        (fun S' => (edge_step hlam hxz S').trans (le_of_eq (by ring))) S
      rw [semi_lin, semi_const hQ] at h1
      have h2 := mul_le_mul_of_nonneg_left (h S) hp0
      rw [pow_succ]
      nlinarith

end Path

end

/-! ### A Lyapunov function with upward drift in a window, and expected occupation times -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Lyapunov

/-- The rate at which the state of the vertex `i` changes, if the set of infected vertices is `S`.
-/
private noncomputable def flipRate (G : SimpleGraph V) (lam : ℝ) (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then 1 else lam * nb G S i

/-- The set of infected vertices after the state of `i` has changed. -/
private def flip (S : Finset V) (i : V) : Finset V := if i ∈ S then S.erase i else insert i S

private lemma gen_eq_flip (G : SimpleGraph V) (lam : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    gen G lam f S = ∑ i, flipRate G lam S i * (f (flip S i) - f S) := by
  refine sum_congr rfl fun i _ => ?_
  unfold flipRate flip
  split_ifs <;> ring

omit [Fintype V] in
private lemma flipRate_nonneg (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V)
    (i : V) :
    0 ≤ flipRate G lam S i := by
  unfold flipRate; split_ifs <;> positivity

omit [DecidableEq V] in
private lemma nb_le_deg (G : SimpleGraph V) (S : Finset V) (i : V) : nb G S i ≤ deg G i := by
  classical
  unfold nb deg
  exact card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢; exact ⟨mem_univ _, hj.2⟩

private lemma sum_flipRate_le (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) :
    ∑ i, flipRate G lam S i ≤ Fintype.card V + lam * ((∑ i, deg G i : ℕ) : ℝ) := by
  have h : ∀ i ∈ univ, flipRate G lam S i ≤ 1 + lam * deg G i := by
    intro i _
    have h1 : lam * (nb G S i : ℝ) ≤ lam * deg G i :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast nb_le_deg G S i) hlam
    have h2 : 0 ≤ lam * (nb G S i : ℝ) := by positivity
    unfold flipRate; split_ifs <;> linarith
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  push_cast; rfl

omit [Fintype V] in
private lemma LipInc.abs_flip {Λ : ℝ} {f : Finset V → ℝ} (hf : LipInc Λ f) (S : Finset V) (i : V) :
    |f (flip S i) - f S| ≤ Λ := by
  unfold flip
  split_ifs with h
  · have h1 := hf (S.erase i) i (notMem_erase i S)
    rw [insert_erase h] at h1
    rw [abs_sub_comm, abs_of_nonneg h1.1]; exact h1.2
  · have h1 := hf S i h
    rw [abs_of_nonneg h1.1]; exact h1.2

/-- If `Φ` has drift at least `κ` while it is between `B` and `A`, then the truncated exponential
`min 1 (exp (-θ (Φ - B)))` has drift at most `R * exp (-θ (A - M - B))` for small `θ`. -/
private lemma gen_window_le {G : SimpleGraph V} {lam : ℝ} (hlam : 0 ≤ lam) {Φ : Finset V → ℝ}
    {M R κ A B θ : ℝ} (hΦ : LipInc M Φ) (hR : ∀ S, ∑ i, flipRate G lam S i ≤ R)
    (hdrift : ∀ S, B ≤ Φ S → Φ S ≤ A → κ ≤ gen G lam Φ S) (hθ : 0 < θ) (hθM : θ * M ≤ 1)
    (hθR : θ * (M ^ 2 * R) ≤ κ) (S : Finset V) :
    gen G lam (fun S' => min 1 (Real.exp (-(θ * (Φ S' - B))))) S ≤
      R * Real.exp (-(θ * (A - M - B))) := by
  have hR0 : 0 ≤ R := (sum_nonneg fun i _ => flipRate_nonneg G hlam S i).trans (hR S)
  have hE : 0 ≤ R * Real.exp (-(θ * (A - M - B))) := by positivity
  rw [gen_eq_flip]
  rcases lt_or_ge (Φ S) B with h1 | h1
  · refine le_trans (sum_nonpos fun i _ => ?_) hE
    refine mul_nonpos_of_nonneg_of_nonpos (flipRate_nonneg G hlam S i) (sub_nonpos.2 ?_)
    have : min 1 (Real.exp (-(θ * (Φ S - B)))) = 1 :=
      min_eq_left (Real.one_le_exp (by nlinarith))
    rw [this]; exact min_le_left _ _
  · rcases le_or_gt (Φ S) A with h2 | h2
    · refine le_trans ?_ hE
      have h3 : min 1 (Real.exp (-(θ * (Φ S - B)))) = Real.exp (-(θ * (Φ S - B))) :=
        min_eq_right (Real.exp_le_one_iff.2 (by nlinarith))
      set E := Real.exp (-(θ * (Φ S - B))) with hEdef
      have hE0 : 0 < E := Real.exp_pos _
      have hterm : ∀ i ∈ univ, flipRate G lam S i *
          (min 1 (Real.exp (-(θ * (Φ (flip S i) - B)))) - min 1 (Real.exp (-(θ * (Φ S - B))))) ≤
          E * (-θ * (flipRate G lam S i * (Φ (flip S i) - Φ S)) +
            θ ^ 2 * M ^ 2 * flipRate G lam S i) := by
        intro i _
        have hr := flipRate_nonneg G hlam S i
        have hd := hΦ.abs_flip S i
        set Δ := Φ (flip S i) - Φ S with hΔ
        have h4 : Real.exp (-(θ * (Φ (flip S i) - B))) = E * Real.exp (-(θ * Δ)) := by
          rw [hEdef, ← Real.exp_add]; congr 1; rw [hΔ]; ring
        have h5 : |(-(θ * Δ))| ≤ 1 := by
          rw [abs_neg, abs_mul, abs_of_pos hθ]
          exact (mul_le_mul_of_nonneg_left hd hθ.le).trans hθM
        have h6 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h5)).2
        have h7 : Δ ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
        rw [h3]
        have h8 : min 1 (Real.exp (-(θ * (Φ (flip S i) - B)))) - E ≤
            E * (-θ * Δ + θ ^ 2 * M ^ 2) := by
          have h9 : min 1 (Real.exp (-(θ * (Φ (flip S i) - B)))) ≤ E * Real.exp (-(θ * Δ)) :=
            h4 ▸ min_le_right _ _
          have h10 : Real.exp (-(θ * Δ)) - 1 ≤ -θ * Δ + θ ^ 2 * M ^ 2 := by
            have := mul_le_mul_of_nonneg_left h7 (sq_nonneg θ)
            nlinarith
          have := mul_le_mul_of_nonneg_left h10 hE0.le
          linarith
        calc _ ≤ flipRate G lam S i * (E * (-θ * Δ + θ ^ 2 * M ^ 2)) :=
              mul_le_mul_of_nonneg_left h8 hr
          _ = _ := by ring
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← gen_eq_flip]
      refine mul_nonpos_of_nonneg_of_nonpos hE0.le ?_
      have h4 := hdrift S h1 h2
      have h5 := mul_le_mul_of_nonneg_left (hR S) (by positivity : 0 ≤ θ ^ 2 * M ^ 2)
      have h6 := mul_le_mul_of_nonneg_left hθR hθ.le
      have h7 := mul_le_mul_of_nonneg_left h4 hθ.le
      nlinarith
    · have hterm : ∀ i ∈ univ, flipRate G lam S i *
          (min 1 (Real.exp (-(θ * (Φ (flip S i) - B)))) - min 1 (Real.exp (-(θ * (Φ S - B))))) ≤
          flipRate G lam S i * Real.exp (-(θ * (A - M - B))) := by
        intro i _
        refine mul_le_mul_of_nonneg_left ?_ (flipRate_nonneg G hlam S i)
        have hd := (abs_le.1 (hΦ.abs_flip S i)).1
        have h3 : 0 ≤ min 1 (Real.exp (-(θ * (Φ S - B)))) := le_min zero_le_one (Real.exp_pos _).le
        have h4 : Real.exp (-(θ * (Φ (flip S i) - B))) ≤ Real.exp (-(θ * (A - M - B))) :=
          Real.exp_le_exp.2 (by nlinarith)
        linarith [min_le_right 1 (Real.exp (-(θ * (Φ (flip S i) - B))))]
      refine (sum_le_sum hterm).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hR S) (Real.exp_pos _).le

end Lyapunov

section Occupation

variable {H : SimpleGraph V} {lam : ℝ}

/-- The integral over `[0, T]` of the expectation of `f` for the contact process on `H` started at
`S`. -/
private noncomputable def occ (H : SimpleGraph V) (lam T : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    ℝ :=
  ∫ s in (0 : ℝ)..T, semi (contactRateMatrix H lam) s f S

private lemma continuous_semi (f : Finset V → ℝ) (S : Finset V) :
    Continuous fun s => semi (contactRateMatrix H lam) s f S :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_semi s f S).continuousAt

private lemma gen_occ (T : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    gen H lam (occ H lam T f) S = semi (contactRateMatrix H lam) T f S - f S := by
  have hint : ∀ S', IntervalIntegrable (fun s => semi (contactRateMatrix H lam) s f S')
      MeasureTheory.volume 0 T := fun S' => (continuous_semi f S').intervalIntegrable _ _
  rw [← contact_mulVec]
  have h1 : (Matrix.mulVec (contactRateMatrix H lam) (occ H lam T f)) S =
      ∫ s in (0 : ℝ)..T, (Matrix.mulVec (contactRateMatrix H lam)
        (semi (contactRateMatrix H lam) s f)) S := by
    simp only [Matrix.mulVec, dotProduct, occ]
    rw [intervalIntegral.integral_finsetSum fun S' _ => (hint S').const_mul _]
    exact sum_congr rfl fun S' _ => (intervalIntegral.integral_const_mul _ _).symm
  have hcont : Continuous fun s => (Matrix.mulVec (contactRateMatrix H lam)
      (semi (contactRateMatrix H lam) s f)) S := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun S' _ => continuous_const.mul (continuous_semi f S')
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_semi' s f S) (hcont.intervalIntegrable _ _), semi_zero]

private lemma occ_lipInc (hlam : 0 ≤ lam) {D : ℕ} (hD : ∀ i, deg H i ≤ D) {T : ℝ} (hT : 0 ≤ T)
    {f : Finset V → ℝ} (hf : LipInc 1 f) :
    LipInc (T * Real.exp (lam * D * T)) (occ H lam T f) := by
  intro S i hi
  have hint : ∀ S', IntervalIntegrable (fun s => semi (contactRateMatrix H lam) s f S')
      MeasureTheory.volume 0 T := fun S' => (continuous_semi f S').intervalIntegrable _ _
  unfold occ
  rw [← intervalIntegral.integral_sub (hint _) (hint _)]
  constructor
  · exact intervalIntegral.integral_nonneg hT fun s hs =>
      (semi_lipInc hlam zero_le_one hD hf hs.1 S i hi).1
  · have h1 := intervalIntegral.integral_mono_on hT ((hint (insert i S)).sub (hint S))
      (intervalIntegrable_const (c := Real.exp (lam * D * T))) fun s hs => by
        refine (semi_lipInc hlam zero_le_one hD hf hs.1 S i hi).2.trans ?_
        rw [mul_one]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    simpa using h1

private lemma occ_empty (T : ℝ) {f : Finset V → ℝ} (hf : f ∅ = 0) : occ H lam T f ∅ = 0 := by
  have h : ∀ s, semi (contactRateMatrix H lam) s f ∅ = 0 := by
    intro s
    have hd : ∀ u, HasDerivAt (fun r => semi (contactRateMatrix H lam) r f ∅) 0 u := by
      intro u
      refine (hasDerivAt_semi' u f ∅).congr_deriv ?_
      rw [contact_mulVec]
      simp [gen, nb]
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
      s 0
    simpa [semi_zero, hf] using this
  simp [occ, h]

omit [Fintype V] in
private lemma LipInc.le_card {M : ℝ} {Φ : Finset V → ℝ} (h : LipInc M Φ) (h0 : Φ ∅ = 0)
    (S : Finset V) :
    Φ S ≤ M * #S := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi]
    push_cast
    linarith [(h S i hi).2]

end Occupation

end

/-! ### The deterministic survival estimate -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Count

/-- The number of infected vertices in `Z`. -/
private def countIn (Z : Finset V) (S : Finset V) : ℝ := #(S ∩ Z)

omit [Fintype V] in
private lemma countIn_eq_sum (Z S : Finset V) : countIn Z S = ∑ x ∈ Z, (1 - well x S) := by
  unfold countIn well
  rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  push_cast
  exact sum_congr rfl fun x _ => by split_ifs <;> norm_num

omit [Fintype V] in
private lemma countIn_lipInc (Z : Finset V) : LipInc 1 (countIn Z) := by
  intro S i hi
  unfold countIn
  by_cases h : i ∈ Z
  · rw [insert_inter_of_mem h, card_insert_of_notMem (by simp [hi])]
    push_cast
    constructor <;> linarith
  · rw [insert_inter_of_notMem h]; simp

omit [Fintype V] in
private lemma countIn_nonneg (Z S : Finset V) : 0 ≤ countIn Z S := Nat.cast_nonneg _

omit [Fintype V] in
private lemma countIn_le (Z S : Finset V) : countIn Z S ≤ #Z := by
  unfold countIn
  exact_mod_cast card_le_card inter_subset_right

variable {H : SimpleGraph V} {lam : ℝ}

private lemma semi_countIn (Z : Finset V) (hlam : 0 ≤ lam) (t : ℝ) (S : Finset V) :
    semi (contactRateMatrix H lam) t (countIn Z) S =
      ∑ x ∈ Z, (1 - semi (contactRateMatrix H lam) t (well x) S) := by
  have hQ := isRateMatrix_contact H hlam
  have h1 : ∀ x ∈ Z, 1 - semi (contactRateMatrix H lam) t (well x) S =
      ∑ S', ctmcTransition (contactRateMatrix H lam) t S S' * (1 - well x S') := by
    intro x _
    simp only [mul_sub, mul_one, sum_sub_distrib, hQ.sum_ctmcTransition, semi_apply]
  rw [sum_congr rfl h1, sum_comm, semi_apply]
  exact sum_congr rfl fun S' _ => by rw [countIn_eq_sum, mul_sum]

/-- Under the single-vertex persistence bound `hZ`, the trial bound `hj` with `j * R ≤ T₁`, and the
radius-`R` covering property `hcov`, if at least a twentieth of `Z` is initially infected, then at
each time `τ ∈ [T₁, T]` the expected number of infected vertices in `Z` is at least `2 / 3` of
`#Z`. -/
private lemma semi_countIn_ge (hlam : 0 < lam) {Z : Finset V} {T₁ T : ℝ} {R j : ℕ}
    (hZ : ∀ x ∈ Z, ∀ S, x ∈ S → ∀ t, 0 ≤ t → t ≤ T →
      semi (contactRateMatrix H lam) t (well x) S ≤ 3 / 40)
    (hj : (1 - passProb lam ^ R) ^ j ≤ 3 / 40) (hjT : (j : ℝ) * R ≤ T₁)
    (hcov : ∀ A ⊆ Z, (#Z : ℝ) / 20 ≤ #A → 19 / 20 * (#Z : ℝ) ≤ #(Z ∩ ball H A R))
    {S : Finset V} (hS : (#Z : ℝ) / 20 ≤ countIn Z S) {τ : ℝ} (hτ1 : T₁ ≤ τ) (hτ2 : τ ≤ T) :
    2 / 3 * (#Z : ℝ) ≤ semi (contactRateMatrix H lam) τ (countIn Z) S := by
  have hQ := isRateMatrix_contact H hlam.le
  have hp0 := passProb_pos hlam
  have hp1 := passProb_le_one lam
  have hτ0 : 0 ≤ τ := le_trans (by positivity) (hjT.trans hτ1)
  have hw1 : ∀ (x : V) (S' : Finset V), well x S' ≤ 1 := fun x S' => by
    rcases well_or x S' with h | h <;> rw [h]; norm_num
  have hw0 : ∀ (x : V) (S' : Finset V), 0 ≤ well x S' := fun x S' => by
    rcases well_or x S' with h | h <;> rw [h]; norm_num
  have h1 := hcov (S ∩ Z) inter_subset_right hS
  have h2 : ∀ x ∈ Z ∩ ball H (S ∩ Z) R,
      31 / 40 ≤ 1 - semi (contactRateMatrix H lam) τ (well x) S := by
    intro x hx
    obtain ⟨hxZ, hxb⟩ := mem_inter.1 hx
    obtain ⟨y, hy, k, hk, hstep⟩ := reach hlam.le (S ∩ Z) R x hxb
    obtain ⟨hyS, hyZ⟩ := mem_inter.1 hy
    have hpk : passProb lam ^ R ≤ passProb lam ^ k := pow_le_pow_of_le_one hp0.le hp1 hk
    have hjk : (j : ℝ) * (k : ℝ) ≤ τ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (Nat.cast_nonneg _)).trans (hjT.trans hτ1)
    have h3 := trials_bound hQ (k := (k : ℝ)) (T := T) (τ := τ) (ρ := passProb lam ^ k)
      (ε := 3 / 40) (ψ := well x) (φ := well y) (i₀ := S) (j := j) (Nat.cast_nonneg _)
      (pow_le_one₀ hp0.le hp1) (by positivity) (by norm_num) (well_or x) (hw0 y)
      (fun S' hS' t ht0 htT => hZ x hxZ S' (by
        by_contra h; unfold well at hS'; rw [ite_eq_right h] at hS'; norm_num at hS') t ht0 htT)
      (fun t ht0 htT => hZ y hyZ S hyS t ht0 htT) hstep hjk hτ2
    have h4 : (1 - passProb lam ^ k) ^ j ≤ (1 - passProb lam ^ R) ^ j :=
      pow_le_pow_left₀ (sub_nonneg.2 (pow_le_one₀ hp0.le hp1)) (by linarith) j
    linarith
  rw [semi_countIn Z hlam.le]
  have h5 : ∑ x ∈ Z ∩ ball H (S ∩ Z) R, (1 - semi (contactRateMatrix H lam) τ (well x) S) ≤
      ∑ x ∈ Z, (1 - semi (contactRateMatrix H lam) τ (well x) S) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => by
      have := semi_mono hQ hτ0 (hw1 x) S
      rw [semi_const hQ] at this
      linarith
  refine le_trans ?_ h5
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ h2)
  rw [nsmul_eq_mul]
  have h6 : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
  linarith

end Count

section Region

variable {H : SimpleGraph V} {lam : ℝ}

private lemma occ_split {T₁ T : ℝ} (f : Finset V → ℝ) (S : Finset V) :
    occ H lam T f S = (∫ s in (0 : ℝ)..T₁, semi (contactRateMatrix H lam) s f S) +
      ∫ s in T₁..T, semi (contactRateMatrix H lam) s f S :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_semi f S).intervalIntegrable _ _)
    ((continuous_semi f S).intervalIntegrable _ _)).symm

/-- A lower bound for the expected occupation time, from one for the expectation in `[T₁, T]`. -/
private lemma occ_ge (hlam : 0 ≤ lam) {Z : Finset V} {T₁ T : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T)
    {S : Finset V}
    (h : ∀ τ, T₁ ≤ τ → τ ≤ T → 2 / 3 * (#Z : ℝ) ≤
      semi (contactRateMatrix H lam) τ (countIn Z) S) :
    (T - T₁) * (2 / 3 * (#Z : ℝ)) ≤ occ H lam T (countIn Z) S := by
  have hQ := isRateMatrix_contact H hlam
  rw [occ_split (T₁ := T₁)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..T₁, semi (contactRateMatrix H lam) s (countIn Z) S :=
    intervalIntegral.integral_nonneg hT₁ fun s hs => by
      have := semi_mono hQ hs.1 (f := fun _ => 0) (countIn_nonneg Z) S
      rwa [semi_const hQ] at this
  have h2 := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 2 / 3 * (#Z : ℝ)))
    ((continuous_semi (H := H) (lam := lam) (countIn Z) S).intervalIntegrable T₁ T)
    fun s hs => h s hs.1 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-- Assuming the uniform time-window lower bound `h` on `[T₁, T]` (where `T = 11 * T₁` and
`0 < T₁`), if the expected occupation time of `Z` up to `T` is at least `3 T₁ #Z`, then the
expected number of infected vertices in `Z` at time `T` is at least `#Z / 10`. -/
private lemma semi_ge_of_occ (hlam : 0 ≤ lam) {Z : Finset V} {T₁ T : ℝ} (hT₁ : 0 < T₁)
    (hT : T = 11 * T₁)
    (h : ∀ S, (#Z : ℝ) / 20 ≤ countIn Z S → ∀ τ, T₁ ≤ τ → τ ≤ T → 2 / 3 * (#Z : ℝ) ≤
      semi (contactRateMatrix H lam) τ (countIn Z) S) {S : Finset V}
    (hS : 3 * T₁ * #Z ≤ occ H lam T (countIn Z) S) :
    (#Z : ℝ) / 10 ≤ semi (contactRateMatrix H lam) T (countIn Z) S := by
  have hQ := isRateMatrix_contact H hlam
  have hN : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
  set Y := semi (contactRateMatrix H lam) T (countIn Z) S with hY
  have h1 : ∀ s ∈ Set.Icc 0 (T - T₁),
      semi (contactRateMatrix H lam) s (countIn Z) S ≤ 3 / 2 * Y + #Z / 20 := by
    intro s hs
    have h2 : ∀ S', 2 / 3 * countIn Z S' + (-(2 / 3) * (#Z / 20)) * 1 ≤
        semi (contactRateMatrix H lam) (T - s) (countIn Z) S' := by
      intro S'
      have hs' : T₁ ≤ T - s := by linarith [hs.2]
      rcases le_or_gt ((#Z : ℝ) / 20) (countIn Z S') with h3 | h3
      · have := h S' h3 (T - s) hs' (by linarith [hs.1])
        have := countIn_le Z S'
        linarith
      · have := semi_mono hQ (by linarith : 0 ≤ T - s) (f := fun _ => 0) (countIn_nonneg Z) S'
        rw [semi_const hQ] at this
        linarith
    have h3 := semi_mono hQ hs.1 h2 S
    rw [semi_lin, semi_const hQ, ← semi_add, add_sub_cancel, ← hY] at h3
    linarith
  have h4 : occ H lam T (countIn Z) S ≤ (T - T₁) * (3 / 2 * Y + #Z / 20) + T₁ * #Z := by
    rw [occ_split (T₁ := T - T₁)]
    have h5 := intervalIntegral.integral_mono_on (by linarith : 0 ≤ T - T₁)
      ((continuous_semi (H := H) (lam := lam) (countIn Z) S).intervalIntegrable 0 (T - T₁))
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 3 / 2 * Y + #Z / 20)) h1
    have h6 := intervalIntegral.integral_mono_on (by linarith : T - T₁ ≤ T)
      ((continuous_semi (H := H) (lam := lam) (countIn Z) S).intervalIntegrable (T - T₁) T)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (#Z : ℝ))) fun s hs => by
        have := semi_mono hQ (by linarith [hs.1] : 0 ≤ s) (countIn_le Z) S
        rwa [semi_const hQ] at this
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5 h6
    linarith
  have h7 : 3 * T₁ * #Z ≤ T₁ * (10 * (3 / 2 * Y + #Z / 20) + #Z) := by
    refine hS.trans (h4.trans (le_of_eq ?_))
    rw [hT]; ring
  have h8 : 3 * (#Z : ℝ) ≤ 10 * (3 / 2 * Y + #Z / 20) + #Z :=
    le_of_mul_le_mul_left (by linarith) hT₁
  linarith

/-- **The deterministic survival estimate.** Let `H ≤ G` have degrees at most `D`, `0 < lam ≤ lam₀`,
`0 < #Z`, `T = 11 * T₁` (`0 < T₁`), `M = T * exp (lam * D * T)`, `Rt` bounding `|V| + lam₀ ∑ deg G`,
and `0 < θ` with `θ * M ≤ 1` and `θ * M² * Rt ≤ #Z / 20`. Under the `[T₁, T]` expectation lower
bound `h` on `H`, for the contact process on `G` started from `univ` and any `t ≥ 0`, the
probability that `M * #S < 3 T₁ #Z` at time `t` is at most `(1 + t * Rt) * exp (-θ (3 T₁ #Z - M))`.
-/
private theorem survival_core {G : SimpleGraph V} {lam₀ : ℝ} (hHG : H ≤ G) (hlam : 0 < lam)
    (hlam₀ : lam ≤ lam₀) {D : ℕ} (hD : ∀ i, deg H i ≤ D) {Z : Finset V} (hZ0 : 0 < #Z)
    {T₁ T : ℝ} (hT₁ : 0 < T₁) (hT : T = 11 * T₁)
    (h : ∀ S, (#Z : ℝ) / 20 ≤ countIn Z S → ∀ τ, T₁ ≤ τ → τ ≤ T → 2 / 3 * (#Z : ℝ) ≤
      semi (contactRateMatrix H lam) τ (countIn Z) S) {M Rt θ : ℝ}
    (hM : M = T * Real.exp (lam * D * T))
    (hRt : Fintype.card V + lam₀ * ((∑ i, deg G i : ℕ) : ℝ) ≤ Rt) (hθ : 0 < θ)
    (hθM : θ * M ≤ 1) (hθR : θ * (M ^ 2 * Rt) ≤ #Z / 20) {t : ℝ} (ht : 0 ≤ t) :
    semi (contactRateMatrix G lam₀) t
      (fun S => if M * #S < 3 * T₁ * #Z then 1 else 0) univ ≤
      (1 + t * Rt) * Real.exp (-(θ * (3 * T₁ * #Z - M))) := by
  have hN : (0 : ℝ) < #Z := by exact_mod_cast hZ0
  have hlam₀' : 0 ≤ lam₀ := hlam.le.trans hlam₀
  have hQ := isRateMatrix_contact G hlam₀'
  have hT0 : 0 < T := by rw [hT]; positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  have hRt0 : 0 ≤ Rt := le_trans (by positivity) hRt
  set Φ := occ H lam T (countIn Z) with hΦ
  have hLip : LipInc M Φ := hM ▸ occ_lipInc hlam.le hD hT0.le (countIn_lipInc Z)
  have hbig : ∀ S, (#Z : ℝ) / 20 ≤ countIn Z S → 6 * T₁ * #Z < Φ S := by
    intro S hS
    have h1 := occ_ge hlam.le hT₁.le (by linarith) (h S hS)
    refine lt_of_lt_of_le ?_ h1
    rw [hT]
    have : 0 < T₁ * (#Z : ℝ) := by positivity
    linarith
  have hdrift : ∀ S, 3 * T₁ * #Z ≤ Φ S → Φ S ≤ 6 * T₁ * #Z →
      (#Z : ℝ) / 20 ≤ gen G lam₀ Φ S := by
    intro S h1 h2
    have h3 : countIn Z S < #Z / 20 := by
      by_contra h4; exact absurd (hbig S (not_lt.1 h4)) (not_lt.2 h2)
    refine le_trans ?_ (gen_mono_graph hHG hlam.le hlam₀
      (fun S' i hi => sub_nonneg.1 (hLip S' i hi).1) S)
    rw [hΦ, gen_occ]
    have := semi_ge_of_occ hlam.le hT₁ hT h h1
    linarith
  have hwin := gen_window_le (A := 6 * T₁ * #Z) (B := 3 * T₁ * #Z) hlam₀' hLip
    (fun S => (sum_flipRate_le G hlam₀' S).trans hRt) hdrift hθ hθM hθR
  have h1 : ∀ S : Finset V, (if M * #S < 3 * T₁ * #Z then (1 : ℝ) else 0) ≤
      min 1 (Real.exp (-(θ * (Φ S - 3 * T₁ * #Z)))) := by
    intro S
    split_ifs with h2
    · have h3 : Φ S ≤ M * #S := hLip.le_card (occ_empty T (by simp [countIn])) S
      refine le_min le_rfl (Real.one_le_exp ?_)
      have := mul_nonneg hθ.le (by linarith : 0 ≤ 3 * T₁ * #Z - Φ S)
      linarith
    · exact le_min zero_le_one (Real.exp_pos _).le
  refine (semi_mono hQ ht h1 univ).trans ?_
  have h2 := semi_le_add_mul hQ ht (κ := Rt * Real.exp (-(θ * (6 * T₁ * #Z - M - 3 * T₁ * #Z))))
    (fun S => by rw [contact_mulVec]; exact hwin S) univ
  refine h2.trans ?_
  have h3 : min 1 (Real.exp (-(θ * (Φ univ - 3 * T₁ * #Z)))) ≤
      Real.exp (-(θ * (3 * T₁ * #Z - M))) := by
    refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
    have h4 := hbig univ (by unfold countIn; rw [univ_inter]; linarith)
    have := mul_nonneg hθ.le (by linarith : 0 ≤ Φ univ - 6 * T₁ * #Z)
    have := mul_nonneg hθ.le hM0.le
    linarith
  have e : 6 * T₁ * (#Z : ℝ) - M - 3 * T₁ * #Z = 3 * T₁ * #Z - M := by ring
  rw [e]
  linarith

end Region

end

/-! ### Expansion of random graphs with given degrees, by a union bound -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cutSum_le {θ : ℝ} (hθ : 0 ≤ θ) {m : ℕ} (hm : 1 ≤ m) (U : Finset V) {d : V → ℕ}
    (hd : ∑ i, d i = 2 * m) :
    cutSum θ U d ≤ ((2 * m - 1).doubleFactorial : ℝ) * ((2 * m + 1) * (1 + θ) ^ m *
      (√((∑ i ∈ U, d i : ℕ) / (2 * m)) ^ (∑ i ∈ U, d i) *
        √((∑ i ∈ Uᶜ, d i : ℕ) / (2 * m)) ^ (∑ i ∈ Uᶜ, d i))) := by
  have hst : ∑ i ∈ U, d i + ∑ i ∈ Uᶜ, d i = 2 * m := by rw [sum_add_sum_compl, hd]
  set s := ∑ i ∈ U, d i with hs
  set t := ∑ i ∈ Uᶜ, d i with ht
  have hm' : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hst' : (s : ℝ) + t = 2 * m := by exact_mod_cast hst
  set x := √((s : ℝ) / (2 * m)) with hx
  set y := √((t : ℝ) / (2 * m)) with hy
  have hx2 : x ^ 2 = s / (2 * m) := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = t / (2 * m) := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hxy : x ^ 2 + y ^ 2 = 1 := by rw [hx2, hy2, ← add_div, hst', div_self hm'.ne']
  have h1 := cutClaim m hθ hx0 hy0 U d hd
  unfold CutClaim at h1
  rw [← hs, ← ht] at h1
  have hΛ : (x ^ 2 + y ^ 2 + 2 * θ * x * y) ^ m ≤ (1 + θ) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [hxy]
    have : 2 * x * y ≤ 1 := by nlinarith [sq_nonneg (x - y)]
    nlinarith
  have hxs : 0 < x ^ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h]; norm_num
    · have : (0 : ℝ) < s := by exact_mod_cast h
      exact pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hyt : 0 < y ^ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; norm_num
    · have : (0 : ℝ) < t := by exact_mod_cast h
      exact pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have h2 : (s.factorial : ℝ) * t.factorial * (2 * m) ^ (2 * m) ≤
      (2 * m + 1) * ((2 * m).factorial : ℝ) * ((s : ℝ) ^ s * (t : ℝ) ^ t) := by
    have := binomial_mode s t
    rw [hst] at this
    exact_mod_cast this
  have h3 : (s.factorial : ℝ) * t.factorial ≤
      (2 * m + 1) * ((2 * m).factorial : ℝ) * ((x ^ s) ^ 2 * (y ^ t) ^ 2) := by
    have e1 : (x ^ s) ^ 2 * (y ^ t) ^ 2 = (s : ℝ) ^ s * (t : ℝ) ^ t / (2 * m) ^ (2 * m) := by
      rw [← pow_mul, ← pow_mul, mul_comm s, mul_comm t, pow_mul, pow_mul, hx2, hy2, div_pow,
        div_pow, ← hst, pow_add, div_mul_div_comm]
    rw [e1, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h2
  have h4 : ((2 * m).factorial : ℝ) = 2 ^ m * (m.factorial : ℝ) *
      ((2 * m - 1).doubleFactorial : ℝ) := by
    exact_mod_cast (two_pow_mul_factorial_mul m).symm
  have hC : (0 : ℝ) < 2 ^ m * (m.factorial : ℝ) := by positivity
  have hP : 0 < x ^ s * y ^ t := mul_pos hxs hyt
  refine le_of_mul_le_mul_left ?_ (mul_pos hP hC)
  calc x ^ s * y ^ t * (2 ^ m * (m.factorial : ℝ)) * cutSum θ U d
      ≤ (s.factorial : ℝ) * (t.factorial : ℝ) * (1 + θ) ^ m :=
        h1.trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
    _ ≤ (2 * m + 1) * ((2 * m).factorial : ℝ) * ((x ^ s) ^ 2 * (y ^ t) ^ 2) * (1 + θ) ^ m :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by rw [h4]; ring

/-- The weighted number `#(withDeg d) * ∏ dᵢ!` of simple graphs with degrees `d` is at most `(2m -
1)!!`, where `2m` is the sum of the degrees. -/
private lemma card_withDeg_le {m : ℕ} {d : V → ℕ} (hd : ∑ i, d i = 2 * m) :
    (#(withDeg d) : ℝ) * ∏ i, ((d i).factorial : ℝ) ≤ ((2 * m - 1).doubleFactorial : ℝ) := by
  have h1 := cutClaim m (θ := 1) (x := 1) (y := 0) zero_le_one zero_le_one le_rfl univ d hd
  unfold CutClaim at h1
  have h2 : cutSum 1 univ d = (#(withDeg d) : ℝ) * ∏ i, ((d i).factorial : ℝ) := by
    simp [cutSum]
  have h4 : ((2 * m).factorial : ℝ) = 2 ^ m * (m.factorial : ℝ) *
      ((2 * m - 1).doubleFactorial : ℝ) := by
    exact_mod_cast (two_pow_mul_factorial_mul m).symm
  rw [h2, hd, compl_univ, sum_empty, h4] at h1
  have hC : (0 : ℝ) < 2 ^ m * (m.factorial : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hC
  simpa using h1

/-- Every set `U` whose volume is at least the proportion `a` and at most one half of the total
volume has at least `γ` times its volume of edges to its complement. -/
private def Expands (a γ : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ U : Finset V, a * ((∑ i, deg G i : ℕ) : ℝ) ≤ ((∑ i ∈ U, deg G i : ℕ) : ℝ) →
    2 * ∑ i ∈ U, deg G i ≤ ∑ i, deg G i → γ * ((∑ i ∈ U, deg G i : ℕ) : ℝ) ≤ cut G U

private lemma cube_add_cube_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    √p ^ 3 + √(1 - p) ^ 3 ≤ 1 - p / 4 := by
  have hx2 : √p ^ 2 = p := Real.sq_sqrt hp0
  have hy2 : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hx0 : 0 ≤ √p := Real.sqrt_nonneg _
  have hy0 : 0 ≤ √(1 - p) := Real.sqrt_nonneg _
  have hx1 : √p ≤ 3 / 4 := by nlinarith
  have hy1 : √(1 - p) ≤ 1 := by nlinarith
  have e1 : √p ^ 3 = p * √p := by rw [pow_succ, hx2]
  have e2 : √(1 - p) ^ 3 = (1 - p) * √(1 - p) := by rw [pow_succ, hy2]
  rw [e1, e2]
  nlinarith

private lemma sum_powerset_pow_le {d : V → ℕ} (h3 : ∀ i, 3 ≤ d i) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) :
    ∑ U : Finset V, √p ^ (∑ i ∈ U, d i) * √(1 - p) ^ (∑ i ∈ Uᶜ, d i) ≤
      Real.exp (-(p * Fintype.card V / 4)) := by
  have hx0 : 0 ≤ √p := Real.sqrt_nonneg _
  have hy0 : 0 ≤ √(1 - p) := Real.sqrt_nonneg _
  have hx1 : √p ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hy1 : √(1 - p) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h1 : ∑ U : Finset V, √p ^ (∑ i ∈ U, d i) * √(1 - p) ^ (∑ i ∈ Uᶜ, d i) =
      ∏ i, (√p ^ d i + √(1 - p) ^ d i) := by
    rw [Fintype.prod_add]
    exact sum_congr rfl fun U _ => by rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  rw [h1]
  calc ∏ i, (√p ^ d i + √(1 - p) ^ d i) ≤ ∏ _i : V, Real.exp (-(p / 4)) := by
        refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        have h2 := pow_le_pow_of_le_one hx0 hx1 (h3 i)
        have h4 := pow_le_pow_of_le_one hy0 hy1 (h3 i)
        have h5 := cube_add_cube_le hp0 hp
        have h6 := Real.add_one_le_exp (-(p / 4))
        linarith
    _ = _ := by
        rw [prod_const, card_univ, ← Real.exp_nat_mul]; congr 1; ring

open Classical in
/-- For an even degree sequence `∑ d i = 2 m` (`1 ≤ m`) with `3 ≤ d i` and mean degree `≤ μ`, the
weighted count `∑ ∏ (d i)!` of non-expanding simple graphs in `withDeg d` is at most
`(2m - 1)!! * (2m + 1)² * exp (-a |V| / 8)`, i.e. exponentially small relative to `(2m - 1)!!`. -/
private lemma sum_not_expands_le {d : V → ℕ} {m : ℕ} (hd : ∑ i, d i = 2 * m) (hm : 1 ≤ m)
    (h3 : ∀ i, 3 ≤ d i) {a μ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hμ : 1 ≤ μ)
    (hmμ : 2 * (m : ℝ) ≤ μ * Fintype.card V) :
    ∑ _G ∈ (withDeg d).filter (fun G => ¬ Expands a (1 / (16 * μ * Real.log (8 * μ / a))) G),
      ∏ i, ((d i).factorial : ℝ) ≤
    ((2 * m - 1).doubleFactorial : ℝ) *
      ((2 * m + 1) ^ 2 * Real.exp (-(a * Fintype.card V / 8))) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set θ : ℝ := a / (8 * μ) with hθ
  set l : ℝ := Real.log (8 * μ / a) with hl
  set γ : ℝ := 1 / (16 * μ * l) with hγ
  have hμ0 : 0 < μ := by linarith
  have hθ0 : 0 < θ := by positivity
  have hl0 : 0 < l := Real.log_pos (by rw [one_lt_div ha]; linarith)
  have hθl : θ = Real.exp (-l) := by
    rw [hl, ← Real.log_inv, Real.exp_log (by positivity), hθ, inv_div]
  have hγl : γ * l = 1 / (16 * μ) := by rw [hγ]; field_simp
  have hm' : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set 𝒰 : Finset (Finset V) := univ.filter fun U =>
    a * (2 * m) ≤ ((∑ i ∈ U, d i : ℕ) : ℝ) ∧ ∑ i ∈ U, d i ≤ m with h𝒰
  set DF : ℝ := ((2 * m - 1).doubleFactorial : ℝ) with hDF
  have hDF0 : 0 ≤ DF := Nat.cast_nonneg _
  -- a bad graph has a bad set
  have h1 : ∀ G ∈ (withDeg d).filter (fun G => ¬ Expands a γ G),
      ∏ i, ((d i).factorial : ℝ) ≤ ∑ U ∈ 𝒰, Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) *
        ((∏ i, ((d i).factorial : ℝ)) * θ ^ cut G U) := by
    intro G hG
    obtain ⟨hG1, hG2⟩ := mem_filter.1 hG
    have hdeg := (mem_filter.1 hG1).2
    simp only [Expands, hdeg, hd, not_forall, not_le] at hG2
    obtain ⟨U, hU1, hU2, hU3⟩ := hG2
    have hU : U ∈ 𝒰 := mem_filter.2 ⟨mem_univ _, by push_cast at hU1 ⊢; exact hU1, by omega⟩
    refine le_trans ?_ (single_le_sum (f := fun U => Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) /
      (16 * μ)) * ((∏ i, ((d i).factorial : ℝ)) * θ ^ cut G U)) (fun _ _ => by positivity) hU)
    have h2 : (1 : ℝ) ≤ Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) * θ ^ cut G U := by
      rw [hθl, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 := mul_le_mul_of_nonneg_right hU3.le hl0.le
      have h5 : ((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ) = γ * ((∑ i ∈ U, d i : ℕ) : ℝ) * l := by
        rw [div_eq_mul_one_div, ← hγl]; ring
      rw [h5]; linarith
    have h4 : (0 : ℝ) ≤ ∏ i, ((d i).factorial : ℝ) := by positivity
    nlinarith
  -- the contribution of one set
  have h2 : ∀ U ∈ 𝒰, Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) * cutSum θ U d ≤
      DF * ((2 * m + 1) * ∑ s ∈ (range (2 * m + 1)).filter
        (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m),
        Real.exp ((s : ℝ) / (2 * m) * n / 8) * (√((s : ℝ) / (2 * m)) ^ (∑ i ∈ U, d i) *
          √(1 - (s : ℝ) / (2 * m)) ^ (∑ i ∈ Uᶜ, d i))) := by
    intro U hU
    obtain ⟨-, hU1, hU2⟩ := mem_filter.1 hU
    have h4 := cutSum_le hθ0.le hm U hd
    have hst : ((∑ i ∈ U, d i : ℕ) : ℝ) + ((∑ i ∈ Uᶜ, d i : ℕ) : ℝ) = 2 * m := by
      have : ∑ i ∈ U, d i + ∑ i ∈ Uᶜ, d i = 2 * m := by rw [sum_add_sum_compl, hd]
      exact_mod_cast this
    have ht : ((∑ i ∈ Uᶜ, d i : ℕ) : ℝ) / (2 * m) = 1 - ((∑ i ∈ U, d i : ℕ) : ℝ) / (2 * m) := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, hst, div_self hm'.ne']
    rw [ht] at h4
    set s := ∑ i ∈ U, d i with hs
    set p : ℝ := (s : ℝ) / (2 * m) with hp
    have hap : a ≤ p := by rw [hp, le_div_iff₀ hm']; exact hU1
    have hsp : (s : ℝ) = p * (2 * m) := by rw [hp]; field_simp
    have h5 : Real.exp ((s : ℝ) / (16 * μ)) * (1 + θ) ^ m ≤ Real.exp (p * n / 8) := by
      have h6 : (1 + θ) ^ m ≤ Real.exp (m * θ) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp θ]) m
      refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 : (s : ℝ) / (16 * μ) ≤ p * n / 16 := by
        rw [hsp, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left hmμ (ha.le.trans hap)
        nlinarith
      have h8 : (m : ℝ) * θ ≤ p * n / 16 := by
        have h9 : (m : ℝ) * θ ≤ a * n / 16 := by
          rw [hθ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          have := mul_le_mul_of_nonneg_left hmμ ha.le
          nlinarith
        have := mul_le_mul_of_nonneg_right hap hn0
        linarith
      linarith
    have hmem : s ∈ (range (2 * m + 1)).filter (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m) :=
      mem_filter.2 ⟨mem_range.2 (by omega), hU1, hU2⟩
    have h6 := single_le_sum (f := fun s' : ℕ => Real.exp ((s' : ℝ) / (2 * m) * n / 8) *
      (√((s' : ℝ) / (2 * m)) ^ s * √(1 - (s' : ℝ) / (2 * m)) ^ (∑ i ∈ Uᶜ, d i)))
      (fun _ _ => by positivity) hmem
    simp only [← hp] at h6
    set P : ℝ := √p ^ s * √(1 - p) ^ (∑ i ∈ Uᶜ, d i) with hP
    have hP0 : 0 ≤ P := by positivity
    calc Real.exp ((s : ℝ) / (16 * μ)) * cutSum θ U d
        ≤ Real.exp ((s : ℝ) / (16 * μ)) * (DF * ((2 * m + 1) * (1 + θ) ^ m * P)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = DF * ((2 * m + 1) * ((Real.exp ((s : ℝ) / (16 * μ)) * (1 + θ) ^ m) * P)) := by ring
      _ ≤ DF * ((2 * m + 1) * (Real.exp (p * n / 8) * P)) := by gcongr
      _ ≤ _ := by gcongr
  calc ∑ G ∈ (withDeg d).filter (fun G => ¬ Expands a γ G), ∏ i, ((d i).factorial : ℝ)
      ≤ ∑ G ∈ (withDeg d).filter (fun G => ¬ Expands a γ G), ∑ U ∈ 𝒰,
        Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) *
          ((∏ i, ((d i).factorial : ℝ)) * θ ^ cut G U) := sum_le_sum h1
    _ ≤ ∑ G ∈ withDeg d, ∑ U ∈ 𝒰, Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) *
          ((∏ i, ((d i).factorial : ℝ)) * θ ^ cut G U) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          sum_nonneg fun _ _ => by positivity
    _ = ∑ U ∈ 𝒰, Real.exp (((∑ i ∈ U, d i : ℕ) : ℝ) / (16 * μ)) * cutSum θ U d := by
        rw [sum_comm]
        exact sum_congr rfl fun U _ => by rw [cutSum, mul_sum]
    _ ≤ ∑ U : Finset V, DF * ((2 * m + 1) * ∑ s ∈ (range (2 * m + 1)).filter
        (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m),
        Real.exp ((s : ℝ) / (2 * m) * n / 8) * (√((s : ℝ) / (2 * m)) ^ (∑ i ∈ U, d i) *
          √(1 - (s : ℝ) / (2 * m)) ^ (∑ i ∈ Uᶜ, d i))) :=
        (sum_le_sum h2).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => mul_nonneg hDF0 (mul_nonneg (by positivity)
            (sum_nonneg fun _ _ => by positivity)))
    _ = DF * ((2 * m + 1) * ∑ s ∈ (range (2 * m + 1)).filter
        (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m), Real.exp ((s : ℝ) / (2 * m) * n / 8) *
          ∑ U : Finset V, √((s : ℝ) / (2 * m)) ^ (∑ i ∈ U, d i) *
          √(1 - (s : ℝ) / (2 * m)) ^ (∑ i ∈ Uᶜ, d i)) := by
        rw [← mul_sum, ← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ DF * ((2 * m + 1) * ∑ s ∈ (range (2 * m + 1)).filter
        (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m), Real.exp (-(a * n / 8))) := by
        gcongr with s hs
        obtain ⟨-, hs1, hs2⟩ := mem_filter.1 hs
        set p : ℝ := (s : ℝ) / (2 * m) with hp
        have hap : a ≤ p := by rw [hp, le_div_iff₀ hm']; exact hs1
        have hp1 : p ≤ 1 / 2 := by
          rw [hp, div_le_div_iff₀ hm' (by norm_num)]
          have : (s : ℝ) ≤ m := by exact_mod_cast hs2
          linarith
        refine (mul_le_mul_of_nonneg_left (sum_powerset_pow_le h3 (ha.le.trans hap) hp1)
          (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hap hn0
        linarith
    _ ≤ DF * ((2 * m + 1) * ((2 * m + 1) * Real.exp (-(a * n / 8)))) := by
        gcongr
        rw [sum_const, nsmul_eq_mul]
        gcongr
        have h4 := card_filter_le (range (2 * m + 1)) (fun s : ℕ => a * (2 * m) ≤ (s : ℝ) ∧ s ≤ m)
        rw [card_range] at h4
        exact_mod_cast h4
    _ = _ := by ring

end

/-! ### Balls around part of the stars cover most of the stars -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Prune

/-- The graph `G` without the edges at the vertices of degree more than `D`. -/
private noncomputable def prune (G : SimpleGraph V) (D : ℕ) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ deg G a ≤ D ∧ deg G b ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
private lemma prune_le (G : SimpleGraph V) (D : ℕ) : prune G D ≤ G := fun _ _ h => h.1

omit [DecidableEq V] in
private lemma deg_prune_le (G : SimpleGraph V) (D : ℕ) (i : V) : deg (prune G D) i ≤ D := by
  classical
  by_cases h : deg G i ≤ D
  · refine le_trans ?_ h
    unfold deg
    exact card_le_card fun j hj => by
      rw [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
  · have : deg (prune G D) i = 0 := by
      unfold deg
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun j _ hj => h hj.2.1
    omega

/-- The sum of the degrees that are more than `D`. -/
private noncomputable def heavy (G : SimpleGraph V) (D : ℕ) : ℕ := ∑ i with D < deg G i, deg G i

omit [DecidableEq V] in
private lemma card_adj_filter (G : SimpleGraph V) (P : V → Prop) [DecidablePred P]
    [DecidablePred fun e : V × V => P e.1 ∧ G.Adj e.1 e.2] :
    #(univ.filter fun e : V × V => P e.1 ∧ G.Adj e.1 e.2) = ∑ i with P i, deg G i := by
  rw [card_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  classical
  rw [deg, card_filter]
  split_ifs with h <;> simp [h]

omit [DecidableEq V] in
private lemma card_adj_filter' (G : SimpleGraph V) (P : V → Prop) [DecidablePred P]
    [DecidablePred fun e : V × V => P e.2 ∧ G.Adj e.1 e.2] :
    #(univ.filter fun e : V × V => P e.2 ∧ G.Adj e.1 e.2) = ∑ i with P i, deg G i := by
  classical
  rw [← card_adj_filter]
  refine card_bij' (fun e _ => (e.2, e.1)) (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.symm⟩
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.symm⟩
  · intro e _; rfl
  · intro e _; rfl

/-- The next layer of a ball in `prune G D` has at least as much volume as the ball has edges of `G`
to its complement, up to `2 * heavy G D`. -/
private lemma cut_le_layer (G : SimpleGraph V) (D : ℕ) (A : Finset V) (r : ℕ) :
    cut G (ball (prune G D) A r) + ∑ i ∈ ball (prune G D) A r, deg G i ≤
      ∑ i ∈ ball (prune G D) A (r + 1), deg G i + 2 * heavy G D := by
  classical
  set U := ball (prune G D) A r with hU
  set U' := ball (prune G D) A (r + 1) with hU'
  have hsub : U ⊆ U' := subset_union_left
  have h1 : cut G U ≤ ∑ i with (i ∈ U' ∧ i ∉ U), deg G i + (heavy G D + heavy G D) := by
    have h2 : (univ.filter fun e : V × V => e.1 ∈ U ∧ e.2 ∉ U ∧ G.Adj e.1 e.2) ⊆
        (univ.filter fun e : V × V => (e.2 ∈ U' ∧ e.2 ∉ U) ∧ G.Adj e.1 e.2) ∪
        ((univ.filter fun e : V × V => D < deg G e.1 ∧ G.Adj e.1 e.2) ∪
        (univ.filter fun e : V × V => D < deg G e.2 ∧ G.Adj e.1 e.2)) := by
      intro e he
      simp only [mem_union, mem_filter, mem_univ, true_and] at he ⊢
      obtain ⟨h3, h4, h5⟩ := he
      by_cases h6 : D < deg G e.1
      · exact Or.inr (Or.inl ⟨h6, h5⟩)
      by_cases h7 : D < deg G e.2
      · exact Or.inr (Or.inr ⟨h7, h5⟩)
      refine Or.inl ⟨⟨mem_union_right _ (mem_filter.2 ⟨mem_univ _, e.1, h3, ?_⟩), h4⟩, h5⟩
      exact ⟨h5.symm, not_lt.1 h7, not_lt.1 h6⟩
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_adj_filter' G (fun i => i ∈ U' ∧ i ∉ U), card_adj_filter G (fun i => D < deg G i),
      card_adj_filter' G (fun i => D < deg G i)] at h3
    unfold cut heavy
    exact h3
  have h2 : ∑ i with (i ∈ U' ∧ i ∉ U), deg G i + ∑ i ∈ U, deg G i = ∑ i ∈ U', deg G i := by
    rw [← sum_sdiff hsub]
    congr 2
    ext i; simp
  omega

private lemma ball_mono (H : SimpleGraph V) (A : Finset V) {r s : ℕ} (h : r ≤ s) :
    ball H A r ⊆ ball H A s := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

private lemma ball_inter {H : SimpleGraph V} {A B : Finset V} (r : ℕ) : ∀ s,
    (ball H A s ∩ ball H B r).Nonempty → (ball H A (s + r) ∩ B).Nonempty := by
  classical
  induction r with
  | zero => intro s h; exact h
  | succ r ih =>
    intro s h
    obtain ⟨z, hz⟩ := h
    obtain ⟨hzA, hzB⟩ := mem_inter.1 hz
    have e : s + (r + 1) = s + 1 + r := by ring
    rw [e]
    refine ih (s + 1) ?_
    rcases mem_union.1 hzB with h1 | h1
    · exact ⟨z, mem_inter.2 ⟨ball_mono H A (Nat.le_succ s) hzA, h1⟩⟩
    · obtain ⟨w, hw, hzw⟩ := (mem_filter.1 h1).2
      exact ⟨w, mem_inter.2 ⟨mem_union_right _ (mem_filter.2 ⟨mem_univ _, z, hzA, hzw.symm⟩), hw⟩⟩

/-- If `G` expands and `heavy G D` is small, then the ball of radius `R₀` in `prune G D` around a
set `A` whose volume is at least the proportion `a` of the total has more than half of the volume.
-/
private lemma half_lt_ball {G : SimpleGraph V} {D : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hexp : Expands a γ G) (hW : 0 < ∑ i, deg G i)
    (hheavy : 2 * (heavy G D : ℝ) ≤ γ / 2 * (a * ((∑ i, deg G i : ℕ) : ℝ))) {R₀ : ℕ}
    (hR₀ : 1 < (1 + γ / 2) ^ R₀ * a) {A : Finset V}
    (hA : a * ((∑ i, deg G i : ℕ) : ℝ) ≤ ((∑ i ∈ A, deg G i : ℕ) : ℝ)) :
    ∑ i, deg G i < 2 * ∑ i ∈ ball (prune G D) A R₀, deg G i := by
  set W : ℝ := ((∑ i, deg G i : ℕ) : ℝ) with hWdef
  have hW0 : 0 < W := by rw [hWdef]; exact_mod_cast hW
  have key : ∀ r, (∑ i, deg G i < 2 * ∑ i ∈ ball (prune G D) A r, deg G i) ∨
      (1 + γ / 2) ^ r * (a * W) ≤ ((∑ i ∈ ball (prune G D) A r, deg G i : ℕ) : ℝ) := by
    intro r
    induction r with
    | zero => right; simpa [ball] using hA
    | succ r ih =>
      have hm : ∑ i ∈ ball (prune G D) A r, deg G i ≤ ∑ i ∈ ball (prune G D) A (r + 1), deg G i :=
        sum_le_sum_of_subset (ball_mono _ _ (Nat.le_succ r))
      by_cases h1 : ∑ i, deg G i < 2 * ∑ i ∈ ball (prune G D) A r, deg G i
      · left; omega
      · right
        have h2 := ih.resolve_left h1
        have hone : (1 : ℝ) ≤ (1 + γ / 2) ^ r := one_le_pow₀ (by linarith)
        have haW : 0 < a * W := mul_pos ha hW0
        have h3 : a * W ≤ ((∑ i ∈ ball (prune G D) A r, deg G i : ℕ) : ℝ) := by nlinarith
        have h4 := hexp _ h3 (not_lt.1 h1)
        have h5 : (cut G (ball (prune G D) A r) : ℝ) +
            ((∑ i ∈ ball (prune G D) A r, deg G i : ℕ) : ℝ) ≤
            ((∑ i ∈ ball (prune G D) A (r + 1), deg G i : ℕ) : ℝ) + 2 * heavy G D := by
          exact_mod_cast cut_le_layer G D A r
        have h6 : γ / 2 * (a * W) ≤ γ / 2 * ((∑ i ∈ ball (prune G D) A r, deg G i : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + γ / 2)
        rw [pow_succ]
        linarith
  rcases key R₀ with h | h
  · exact h
  · exfalso
    have h1 : ((∑ i ∈ ball (prune G D) A R₀, deg G i : ℕ) : ℝ) ≤ W := by
      rw [hWdef]; exact_mod_cast sum_le_sum_of_subset (subset_univ _)
    have h2 : 1 * W < (1 + γ / 2) ^ R₀ * a * W := mul_lt_mul_of_pos_right hR₀ hW0
    linarith

/-- If `G` satisfies `Expands a γ G`, `2 * heavy G D ≤ (γ / 2) * (a * ∑ i, deg G i)`, `R₀`
satisfies `1 < (1 + γ / 2) ^ R₀ * a`, and `Z` consists of degree-`k` vertices with minimum volume
`a * ∑ deg G ≤ (#Z / 20) * k`, then for any `A ⊆ Z` with `#Z / 20 ≤ #A`, the ball of radius `2 R₀`
in `prune G D` around `A` contains at least `19 / 20` of `Z`. -/
private lemma cover {G : SimpleGraph V} {D k : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hexp : Expands a γ G) (hW : 0 < ∑ i, deg G i)
    (hheavy : 2 * (heavy G D : ℝ) ≤ γ / 2 * (a * ((∑ i, deg G i : ℕ) : ℝ))) {R₀ : ℕ}
    (hR₀ : 1 < (1 + γ / 2) ^ R₀ * a) {Z : Finset V} (hZk : ∀ x ∈ Z, deg G x = k)
    (hZa : a * ((∑ i, deg G i : ℕ) : ℝ) ≤ #Z / 20 * k) {A : Finset V} (hAZ : A ⊆ Z)
    (hA : (#Z : ℝ) / 20 ≤ #A) :
    19 / 20 * (#Z : ℝ) ≤ #(Z ∩ ball (prune G D) A (R₀ + R₀)) := by
  classical
  have hvol : ∀ B ⊆ Z, (#Z : ℝ) / 20 ≤ #B →
      a * ((∑ i, deg G i : ℕ) : ℝ) ≤ ((∑ i ∈ B, deg G i : ℕ) : ℝ) := by
    intro B hB h
    rw [sum_congr rfl fun i hi => hZk i (hB hi), sum_const, smul_eq_mul, Nat.cast_mul]
    exact hZa.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  by_contra hcon
  rw [not_le] at hcon
  set B := Z \ ball (prune G D) A (R₀ + R₀) with hB
  have hcard : (#B : ℝ) + #(Z ∩ ball (prune G D) A (R₀ + R₀)) = #Z := by
    exact_mod_cast card_sdiff_add_card_inter Z _
  have h1 := half_lt_ball ha hγ hexp hW hheavy hR₀ (hvol A hAZ hA)
  have h2 := half_lt_ball ha hγ hexp hW hheavy hR₀ (hvol B sdiff_subset (by linarith))
  have h3 : (ball (prune G D) A R₀ ∩ ball (prune G D) B R₀).Nonempty := by
    by_contra h4
    have h5 : Disjoint (ball (prune G D) A R₀) (ball (prune G D) B R₀) :=
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h4)
    have h6 : ∑ i ∈ ball (prune G D) A R₀, deg G i + ∑ i ∈ ball (prune G D) B R₀, deg G i ≤
        ∑ i, deg G i := by
      rw [← sum_union h5]; exact sum_le_sum_of_subset (subset_univ _)
    omega
  obtain ⟨z, hz⟩ := ball_inter R₀ R₀ h3
  obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
  exact (mem_sdiff.1 hz2).2 hz1

omit [DecidableEq V] in
/-- The number of vertices of degree `2K` with fewer than `K` neighbours in `prune G D` is at most
`heavy G D / K`. -/
private lemma mul_card_light_le (G : SimpleGraph V) {D K : ℕ} (hD : 2 * K ≤ D) :
    K * #(univ.filter fun i => deg G i = 2 * K ∧ ¬ K ≤ deg (prune G D) i) ≤ heavy G D := by
  classical
  have h1 : ∀ i ∈ univ.filter (fun i => deg G i = 2 * K ∧ ¬ K ≤ deg (prune G D) i),
      K ≤ #(univ.filter fun j => D < deg G j ∧ G.Adj i j) := by
    intro i hi
    obtain ⟨-, hi1, hi2⟩ := mem_filter.1 hi
    have h2 : (univ.filter fun j => G.Adj i j) ⊆ (univ.filter fun j => (prune G D).Adj i j) ∪
        (univ.filter fun j => D < deg G j ∧ G.Adj i j) := by
      intro j hj
      have hj' := (mem_filter.1 hj).2
      by_cases h : D < deg G j
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, hj'⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hj', by omega, not_lt.1 h⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : #(univ.filter fun j => G.Adj i j) = deg G i := rfl
    have h5 : #(univ.filter fun j => (prune G D).Adj i j) = deg (prune G D) i := rfl
    omega
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [smul_eq_mul, mul_comm] at h2
  refine h2.trans ?_
  have h3 : ∑ i, #(univ.filter fun j => D < deg G j ∧ G.Adj i j) = heavy G D := by
    unfold heavy
    rw [← card_adj_filter' G (fun i => D < deg G i), card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by rw [card_filter]
  rw [← h3]
  exact sum_le_sum_of_subset (subset_univ _)

end Prune

end

/-! ### A positive proportion of the pairings of half-edges is simple -/

section

open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

section Pairings

/-- There are at least `(2m - 1)!!` perfect matchings of `2m` points. -/
private lemma doubleFactorial_le_card_pairing {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (hH : Fintype.card H = 2 * m) :
    (2 * m - 1).doubleFactorial ≤ Fintype.card (Pairing H) := by
  have h1 := Equiv.Perm.card_of_cycleType (α := H) (Multiset.replicate m 2)
  have hc : (Multiset.replicate m 2).sum = 2 * m := by simp [mul_comm]
  have hprod : ∏ n ∈ (Multiset.replicate m 2).toFinset,
      ((Multiset.replicate m 2).count n).factorial = m.factorial := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [Multiset.toFinset_replicate, ite_eq_right (by omega), prod_singleton,
        Multiset.count_replicate_self]
  rw [hc, hH, ite_eq_left ⟨le_rfl, fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩, hprod,
    Nat.sub_self, Nat.factorial_zero, one_mul, Multiset.prod_replicate,
    ← two_pow_mul_factorial_mul m, Nat.mul_div_cancel_left _ (by positivity)] at h1
  rw [← h1, ← Fintype.card_coe]
  have hinv : ∀ g : Equiv.Perm H, g.cycleType = Multiset.replicate m 2 →
      ∀ h, g h ≠ h ∧ g (g h) = h := by
    intro g hg h
    have hs : g.support = univ := by
      rw [← card_eq_iff_eq_univ, ← Equiv.Perm.sum_cycleType, hg, hc, hH]
    have h2 : g ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hg, Multiset.lcm_dvd]
      intro a ha
      rw [Multiset.eq_of_mem_replicate ha]
    refine ⟨Equiv.Perm.mem_support.1 (hs ▸ mem_univ h), ?_⟩
    have h3 := congrArg (fun f : Equiv.Perm H => f h) h2
    simpa [pow_two] using h3
  refine Fintype.card_le_of_injective (fun g : {g // g ∈ univ.filter fun g : Equiv.Perm H =>
    g.cycleType = Multiset.replicate m 2} =>
      (⟨g.1, hinv g.1 (mem_filter.1 g.2).2⟩ : Pairing H)) ?_
  intro g g' h
  have h' : g.1 = g'.1 := congrArg (fun σ : Pairing H => σ.1) h
  exact Subtype.ext h'

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The half-edges for the degree sequence `d`. -/
private abbrev Half (d : V → ℕ) : Type _ := Σ i, Fin (d i)

/-- The simple graph of a simple pairing of the half-edges. -/
private def pairGraph {d : V → ℕ} (σ : Pairing (Half d)) (h : SimplePairing Sigma.fst σ) :
    SimpleGraph V where
  Adj u w := ∃ a : Fin (d u), (σ.1 ⟨u, a⟩).1 = w
  symm := ⟨by
    rintro u w ⟨a, ha⟩
    subst ha
    refine ⟨(σ.1 ⟨u, a⟩).2, ?_⟩
    have := (σ.2 ⟨u, a⟩).2
    exact congrArg Sigma.fst this⟩
  loopless := ⟨by rintro u ⟨a, ha⟩; exact h.1 ⟨u, a⟩ ha.symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma pairGraph_inj {d : V → ℕ} {σ : Pairing (Half d)} (h : SimplePairing Sigma.fst σ)
    (u : V) :
    Function.Injective fun a : Fin (d u) => (σ.1 ⟨u, a⟩).1 := by
  intro a b hab
  by_contra hne
  exact h.2 ⟨u, a⟩ ⟨u, b⟩ (fun he => hne (by simpa using he)) rfl hab

omit [DecidableEq V] in
private lemma deg_pairGraph {d : V → ℕ} {σ : Pairing (Half d)} (h : SimplePairing Sigma.fst σ)
    (u : V) :
    deg (pairGraph σ h) u = d u := by
  classical
  have h1 : (univ.filter fun w => (pairGraph σ h).Adj u w) =
      univ.image fun a : Fin (d u) => (σ.1 ⟨u, a⟩).1 := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact Iff.rfl
  unfold deg
  rw [h1, card_image_of_injective _ (pairGraph_inj h u), card_univ, Fintype.card_fin]

open Classical in
/-- There are at most `#(withDeg d) * ∏ dᵢ!` simple pairings of the half-edges. -/
private lemma card_simplePairing_le (d : V → ℕ) :
    #(univ.filter fun σ : Pairing (Half d) => SimplePairing Sigma.fst σ) ≤
      #(withDeg d) * ∏ i, (d i).factorial := by
  rw [← Fintype.card_coe]
  have hcard : Fintype.card (Σ G : {G // G ∈ withDeg d}, ∀ i, Fin (d i) ↪ {j // G.1.Adj i j}) =
      #(withDeg d) * ∏ i, (d i).factorial := by
    rw [Fintype.card_sigma, sum_congr rfl fun G _ => ?_, sum_const, card_univ, Fintype.card_coe,
      smul_eq_mul]
    rw [Fintype.card_pi]
    refine prod_congr rfl fun i _ => ?_
    have h1 : Fintype.card {j // G.1.Adj i j} = d i := by
      rw [Fintype.card_subtype, ← (mem_filter.1 G.2).2 i, deg]
    rw [Fintype.card_embedding_eq, h1, Fintype.card_fin, Nat.descFactorial_self]
  rw [← hcard]
  refine Fintype.card_le_of_injective (fun σ : {σ // σ ∈ univ.filter
      fun σ : Pairing (Half d) => SimplePairing Sigma.fst σ} =>
    (⟨⟨pairGraph σ.1 (mem_filter.1 σ.2).2, mem_filter.2 ⟨mem_univ _, deg_pairGraph _⟩⟩,
      fun i => ⟨fun a => ⟨(σ.1.1 ⟨i, a⟩).1, a, rfl⟩, fun a b hab =>
        pairGraph_inj (mem_filter.1 σ.2).2 i (congrArg Subtype.val hab)⟩⟩ :
      Σ G : {G // G ∈ withDeg d}, ∀ i, Fin (d i) ↪ {j // G.1.Adj i j})) ?_
  intro σ τ hστ
  have key : ∀ (i : V) (a : Fin (d i)), (σ.1.1 ⟨i, a⟩).1 = (τ.1.1 ⟨i, a⟩).1 := by
    intro i a
    have h1 := congrArg (fun p : (Σ G : {G // G ∈ withDeg d},
      ∀ i, Fin (d i) ↪ {j // G.1.Adj i j}) => ((p.2 i a : {j // p.1.1.Adj i j}) : V)) hστ
    exact h1
  refine Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))
  obtain ⟨i, a⟩ := x
  -- the partner is determined by its vertex
  set y := σ.1.1 ⟨i, a⟩ with hy
  set z := τ.1.1 ⟨i, a⟩ with hz
  have h1 : y.1 = z.1 := key i a
  have h2 : (σ.1.1 y).1 = i := by rw [hy, (σ.1.2 _).2]
  have h3 : (σ.1.1 z).1 = i := by
    have := key z.1 z.2
    rw [show (⟨z.1, z.2⟩ : Half d) = z from rfl] at this
    rw [this, hz, (τ.1.2 _).2]
  by_contra hne
  exact (mem_filter.1 σ.2).2.2 y z hne h1 (h2.trans h3.symm)

/-- For an even degree sum `∑ d i = 2 m` with all degrees at least `3` and mean square degree at
most `M₂ ≥ 1`, if `(64 * (M₂ + M₂²))² ≤ |V|`, then the weighted count `#(withDeg d) * ∏ dᵢ!` is at
least `exp (-4 * (M₂ + M₂²)) * (2m - 1)!!`. -/
private theorem exp_le_withDeg {d : V → ℕ} {m : ℕ} (hd : ∑ i, d i = 2 * m) (h3 : ∀ i, 3 ≤ d i)
    {M₂ : ℝ}
    (hM : 1 ≤ M₂) (hsq : ((∑ i, d i ^ 2 : ℕ) : ℝ) ≤ M₂ * Fintype.card V)
    (hn : (64 * (M₂ + M₂ ^ 2)) ^ 2 ≤ Fintype.card V) :
    Real.exp (-4 * (M₂ + M₂ ^ 2)) * ((2 * m - 1).doubleFactorial : ℝ) ≤
      (#(withDeg d) : ℝ) * ∏ i, ((d i).factorial : ℝ) := by
  classical
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hndef
  have hn4 : 4096 ≤ n := le_trans (by nlinarith) hn
  have hH : Fintype.card (Half d) = 2 * m := by simp [Half, hd]
  have h3n : 3 * n ≤ 2 * m := by
    have h1 : 3 * Fintype.card V ≤ 2 * m := by
      rw [← hd, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun i _ => h3 i
    rw [hndef]; exact_mod_cast h1
  have hX : (#(univ : Finset (Half d)) : ℝ) = 2 * m := by rw [card_univ, hH]; push_cast; rfl
  have hpos : 0 < Fintype.card (Pairing (Half d)) :=
    (Nat.doubleFactorial_pos _).trans_le (doubleFactorial_le_card_pairing hH)
  obtain ⟨σ₀⟩ := Fintype.card_pos_iff.1 hpos
  have hsame : (#(samePairs (Sigma.fst : Half d → V) univ) : ℝ) ≤ M₂ * n := by
    refine le_trans (le_of_eq ?_) hsq
    have h1 : #(samePairs (Sigma.fst : Half d → V) univ) = ∑ i, d i ^ 2 := by
      rw [samePairs, card_eq_sum_card_fiberwise (f := fun e : Half d × Half d => e.1.1)
        (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun i _ => ?_
      have h2 : ((univ ×ˢ univ : Finset (Half d × Half d)).filter fun e => e.1.1 = e.2.1).filter
          (fun e => e.1.1 = i) = (univ : Finset (Fin (d i) × Fin (d i))).image
          fun p => ((⟨i, p.1⟩, ⟨i, p.2⟩) : Half d × Half d) := by
        ext ⟨⟨u, a⟩, ⟨w, b⟩⟩
        simp only [mem_filter, mem_product, mem_univ, true_and, mem_image, Prod.mk.injEq,
          Sigma.mk.injEq, Prod.exists]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨a, b, by simp⟩
        · rintro ⟨a', b', ⟨rfl, _⟩, ⟨rfl, _⟩⟩; exact ⟨rfl, rfl⟩
      rw [h2, card_image_of_injective]
      · simp [pow_two]
      · intro p q hpq
        simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hpq
        exact Prod.ext hpq.1 hpq.2
    exact_mod_cast h1
  have hfib : ∀ i, (#((univ : Finset (Half d)).filter fun h => h.1 = i) : ℝ) ≤ √(M₂ * n) := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ hsq
    have h1 : #((univ : Finset (Half d)).filter fun h => h.1 = i) = d i := by
      have h2 : ((univ : Finset (Half d)).filter fun h => h.1 = i) =
          (univ : Finset (Fin (d i))).image fun a => (⟨i, a⟩ : Half d) := by
        ext ⟨u, a⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, Sigma.mk.injEq]
        constructor
        · rintro rfl; exact ⟨a, rfl, HEq.rfl⟩
        · rintro ⟨_, rfl, _⟩; rfl
      rw [h2, card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b hab
      simpa using hab
    rw [h1]
    exact_mod_cast single_le_sum (f := fun i => d i ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hjoin : (#(joinedPairs (Sigma.fst : Half d → V) σ₀ univ) : ℝ) ≤ 0 := by
    have : joinedPairs (Sigma.fst : Half d → V) σ₀ univ = ∅ := by
      unfold joinedPairs; simp
    rw [this]; simp
  have hs : √(M₂ * n) * (64 * (M₂ + M₂ ^ 2)) ≤ √M₂ * n := by
    rw [Real.sqrt_mul (by linarith)]
    have h1 : 64 * (M₂ + M₂ ^ 2) ≤ √n := Real.le_sqrt_of_sq_le hn
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg M₂) (Real.sqrt_nonneg n))
    have h4 : √n * √n = n := Real.mul_self_sqrt (by linarith)
    rw [mul_assoc (√M₂) (√n) (√n), h4] at h2
    exact h2
  have hsM : √M₂ ≤ M₂ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hΔ0 : 0 ≤ √(M₂ * n) := Real.sqrt_nonneg _
  have h1 := exp_mul_card_le_card_simple (Sigma.fst : Half d → V) (σ₀ := σ₀) (F := univ)
    (Pairing.closed_univ σ₀) ⟨fun h hh => absurd (mem_univ h) hh,
      fun h _ hh => absurd (mem_univ h) hh⟩ (by
        have : (4 : ℝ) < #(univ : Finset (Half d)) := by rw [hX]; linarith
        exact_mod_cast this) (Δ := √(M₂ * n)) (B := 0) (S := M₂ * n) hfib hjoin hsame ?_
    (univ.filter fun σ => SimplePairing Sigma.fst σ)
    (fun σ _ hσ => mem_filter.2 ⟨mem_univ _, hσ⟩)
  · rw [Pairing.agree_univ, hX, card_univ, filter_mem_eq_inter, univ_inter] at h1
    have h2 : (#(univ.filter fun σ : Pairing (Half d) => SimplePairing Sigma.fst σ) : ℝ) ≤
        (#(withDeg d) : ℝ) * ∏ i, ((d i).factorial : ℝ) := by
      exact_mod_cast card_simplePairing_le d
    refine le_trans ?_ (h1.trans h2)
    refine mul_le_mul (Real.exp_le_exp.2 ?_)
      (by exact_mod_cast doubleFactorial_le_card_pairing hH) (Nat.cast_nonneg _)
      (Real.exp_pos _).le
    have hm1 : n ≤ 2 * (m : ℝ) - 1 := by linarith
    have hm3 : n ≤ 2 * (m : ℝ) - 3 := by linarith
    have h5 : (M₂ * n + 0) / (2 * (m : ℝ) - 1) ≤ M₂ := by
      rw [add_zero, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hm1 (by linarith)
    have h6 : (M₂ * n) ^ 2 / ((2 * (m : ℝ) - 1) * (2 * m - 3)) ≤ M₂ ^ 2 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith)), mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [pow_two]; exact mul_le_mul hm1 hm3 (by linarith) (by linarith)
    linarith
  · rw [hX, add_zero]
    have hm1 : n ≤ 2 * (m : ℝ) - 1 := by linarith
    have hm3 : n ≤ 2 * (m : ℝ) - 3 := by linarith
    have hn0 : 0 < n := by linarith
    have h5 : 2 * √(M₂ * n) / (2 * (m : ℝ) - 1) ≤ 2 * √(M₂ * n) / n :=
      div_le_div_of_nonneg_left (by linarith) hn0 hm1
    have h6 : 4 * (√(M₂ * n) * (M₂ * n)) / ((2 * (m : ℝ) - 1) * (2 * m - 3)) ≤
        4 * (√(M₂ * n) * (M₂ * n)) / (n * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hm1 hm3 (by linarith) (by linarith))
    have h7 : 2 * √(M₂ * n) / n + 4 * (√(M₂ * n) * (M₂ * n)) / (n * n) =
        √(M₂ * n) * (2 + 4 * M₂) / n := by field_simp
    refine (add_le_add h5 h6).trans ?_
    rw [h7, div_le_div_iff₀ hn0 (by norm_num)]
    have h8 : √(M₂ * n) * (64 * (M₂ + M₂ ^ 2)) ≤ M₂ * n :=
      hs.trans (mul_le_mul_of_nonneg_right hsM hn0.le)
    have h9 : √(M₂ * n) * (64 * (1 + M₂)) ≤ n := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < M₂)
      nlinarith
    nlinarith

end Pairings

end

/-! ### Independent degrees -/

section

section DegreeLaw

/-- The degree law as a probability mass function. -/
private noncomputable def degPMF (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (p k), by
    have h : ∑' k, ENNReal.ofReal (p k) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hp hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
    exact h ▸ CompleteLattice.summable.hasSum⟩

/-- The degree law as a measure. -/
private noncomputable def degLaw (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) : Measure ℕ :=
  (degPMF p hp hsum).toMeasure

variable {p : ℕ → ℝ} {hp : ∀ k, 0 ≤ p k} {hsum : HasSum p 1}

private instance : IsProbabilityMeasure (degLaw p hp hsum) := by
  unfold degLaw; exact PMF.toMeasure.isProbabilityMeasure _

private lemma degLaw_singleton (k : ℕ) : degLaw p hp hsum {k} = ENNReal.ofReal (p k) := by
  unfold degLaw
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  rfl

private lemma degLaw_real_singleton (k : ℕ) : (degLaw p hp hsum).real {k} = p k := by
  rw [measureReal_def, degLaw_singleton, ENNReal.toReal_ofReal (hp k)]

private lemma integrable_degLaw {φ : ℕ → ℝ} (h : Summable fun k => |φ k| * p k) :
    Integrable φ (degLaw p hp hsum) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_countable']
  have h1 : ∀ k, ‖φ k‖ₑ * degLaw p hp hsum {k} = ENNReal.ofReal (|φ k| * p k) := by
    intro k
    rw [degLaw_singleton, ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  simp only [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (hp k)) h]
  exact ENNReal.ofReal_lt_top

private lemma pi_real_singleton {V : Type*} [Fintype V] (d : V → ℕ) :
    (Measure.pi fun _ : V => degLaw p hp hsum).real {d} = ∏ i, p (d i) := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => degLaw_real_singleton (d i)

end DegreeLaw

section Deviation

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {V : Type*} [Fintype V]

private lemma integral_pi_sum {φ : ℕ → ℝ} (hφ : Integrable φ ν) :
    ∫ d, ∑ i, φ (d i) ∂(Measure.pi fun _ : V => ν) = Fintype.card V * ∫ k, φ k ∂ν := by
  have h : ∀ i : V, Integrable (fun d : V → ℕ => φ (d i)) (Measure.pi fun _ : V => ν) := fun i =>
    (measurePreserving_eval (fun _ : V => ν) i).integrable_comp_of_integrable hφ
  rw [integral_finsetSum _ fun i _ => h i, sum_congr rfl fun i _ => ?_, sum_const, card_univ,
    nsmul_eq_mul]
  have h1 := (measurePreserving_eval (fun _ : V => ν) i).map_eq
  conv_rhs => rw [← h1]
  rw [integral_map (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Chebyshev's inequality for a sum of a function of independent degrees. -/
private lemma pi_deviation {φ : ℕ → ℝ} (hφ : MemLp φ 2 ν) {ε : ℝ} (hε : 0 < ε)
    (hV : 0 < Fintype.card V) :
    (Measure.pi fun _ : V => ν).real
      {d | ε * Fintype.card V ≤ |∑ i, φ (d i) - Fintype.card V * ∫ k, φ k ∂ν|} ≤
      Var[φ; ν] / ε ^ 2 / Fintype.card V := by
  set P := Measure.pi fun _ : V => ν with hP
  set X : V → (V → ℕ) → ℝ := fun i d => φ (d i) with hX
  have hmem : ∀ i, MemLp (X i) 2 P := fun i =>
    hφ.comp_measurePreserving (measurePreserving_eval (fun _ : V => ν) i)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hvar : Var[∑ i, X i; P] = Fintype.card V * Var[φ; ν] := by
    have hind : iIndepFun X P := iIndepFun_pi (X := fun _ : V => φ)
      fun _ => Measurable.of_discrete.aemeasurable
    rw [IndepFun.variance_sum (fun i _ => hmem i) fun i _ j _ hij => hind.indepFun hij,
      sum_congr rfl fun i _ => ?_, sum_const, card_univ, nsmul_eq_mul]
    have h1 := variance_map (X := φ) (μ := P) (Y := Function.eval i)
      Measurable.of_discrete.aemeasurable (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval (fun _ : V => ν) i).map_eq] at h1
    exact h1.symm
  have hmean : ∫ d, (∑ i, X i) d ∂P = Fintype.card V * ∫ k, φ k ∂ν := by
    rw [← integral_pi_sum (V := V) (hφ.integrable one_le_two)]
    exact integral_congr_ae (Eventually.of_forall fun d => by simp [hX])
  have h1 := meas_ge_le_variance_div_sq (memLp_finsetSum' univ fun i _ => hmem i)
    (mul_pos hε hn)
  rw [hmean, hvar] at h1
  have h2 : {d : V → ℕ | ε * Fintype.card V ≤
      |(∑ i, X i) d - Fintype.card V * ∫ k, φ k ∂ν|} =
      {d | ε * Fintype.card V ≤ |∑ i, φ (d i) - Fintype.card V * ∫ k, φ k ∂ν|} := by
    ext d; simp [hX]
  rw [h2] at h1
  have h3 : 0 ≤ Fintype.card V * Var[φ; ν] / (ε * Fintype.card V) ^ 2 :=
    div_nonneg (mul_nonneg hn.le (variance_nonneg _ _)) (sq_nonneg _)
  refine (ENNReal.toReal_le_of_le_ofReal h3 h1).trans (le_of_eq ?_)
  field_simp

/-- Markov's inequality for a sum of a nonnegative function of independent degrees. -/
private lemma pi_markov {φ : ℕ → ℝ} (hφ : Integrable φ ν) (h0 : ∀ k, 0 ≤ φ k) {M : ℝ} (hM : 0 < M)
    (hV : 0 < Fintype.card V) :
    (Measure.pi fun _ : V => ν).real {d | M * Fintype.card V ≤ ∑ i, φ (d i)} ≤
      (∫ k, φ k ∂ν) / M := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hint : Integrable (fun d : V → ℕ => ∑ i, φ (d i)) (Measure.pi fun _ : V => ν) :=
    integrable_finsetSum _ fun i _ =>
      (measurePreserving_eval (fun _ : V => ν) i).integrable_comp_of_integrable hφ
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun d : V → ℕ => sum_nonneg fun i _ => h0 (d i)) hint
    (M * Fintype.card V)
  rw [integral_pi_sum hφ] at h1
  rw [le_div_iff₀ hM]
  refine le_of_mul_le_mul_left ?_ hn
  linarith

/-- The sum of `n` independent degrees is even with probability at least `1 / 2 - ρ ^ n / 2`, if the
mean of `(-1) ^ k` is at most `ρ` in absolute value. -/
private lemma pi_even {ρ : ℝ} (hρ : |∫ k, (-1 : ℝ) ^ k ∂ν| ≤ ρ) :
    1 / 2 - ρ ^ Fintype.card V / 2 ≤
      (Measure.pi fun _ : V => ν).real {d | Even (∑ i, d i)} := by
  set P := Measure.pi fun _ : V => ν with hP
  have h1 : ∫ d : V → ℕ, ∏ i, (-1 : ℝ) ^ (d i) ∂P = (∫ k, (-1 : ℝ) ^ k ∂ν) ^ Fintype.card V :=
    integral_fintype_prod_eq_pow (fun k : ℕ => (-1 : ℝ) ^ k)
  have h2 : ∀ d : V → ℕ, ∏ i, (-1 : ℝ) ^ (d i) =
      2 * ({d : V → ℕ | Even (∑ i, d i)}.indicator (fun _ => (1 : ℝ)) d) - 1 := by
    intro d
    rw [prod_pow_eq_pow_sum]
    by_cases h : Even (∑ i, d i)
    · rw [h.neg_one_pow, Set.indicator_of_mem (by exact h)]; norm_num
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, Set.indicator_of_notMem (by exact h)]; norm_num
  have hms : MeasurableSet {d : V → ℕ | Even (∑ i, d i)} := by
    have : Measurable fun d : V → ℕ => ∑ i, d i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact this (MeasurableSet.of_discrete (s := {k : ℕ | Even k}))
  have hint : Integrable ({d : V → ℕ | Even (∑ i, d i)}.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator hms
  simp only [h2] at h1
  rw [integral_sub (hint.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_const _ hms, integral_const] at h1
  simp only [smul_eq_mul, mul_one, probReal_univ] at h1
  have h3 : |(∫ k, (-1 : ℝ) ^ k ∂ν) ^ Fintype.card V| ≤ ρ ^ Fintype.card V := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hρ _
  have h4 := (abs_le.1 h3).1
  linarith

private lemma abs_integral_neg_one_pow_lt {k₁ k₂ : ℕ} (hk₁ : Even k₁) (hk₂ : ¬ Even k₂)
    (h₁ : 0 < ν.real {k₁}) (h₂ : 0 < ν.real {k₂}) : |∫ k, (-1 : ℝ) ^ k ∂ν| < 1 := by
  have hint : Integrable (fun k : ℕ => (-1 : ℝ) ^ k) ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun k => by simp)
  have key : ∀ (l : ℕ) (s : ℝ), (∀ k : ℕ, ({l} : Set ℕ).indicator (fun _ => (2 : ℝ)) k ≤
      1 + s * (-1) ^ k) → 2 * ν.real {l} ≤ 1 + s * ∫ k, (-1 : ℝ) ^ k ∂ν := by
    intro l s h
    have hadd : Integrable (fun k : ℕ => 1 + s * (-1 : ℝ) ^ k) ν :=
      (integrable_const (1 : ℝ)).add (hint.const_mul s)
    have h1 := integral_mono (μ := ν)
      ((integrable_const (2 : ℝ)).indicator (measurableSet_singleton l)) hadd h
    rw [integral_indicator_const _ (measurableSet_singleton l)] at h1
    have h2 : ∫ k : ℕ, (1 + s * (-1 : ℝ) ^ k) ∂ν = 1 + s * ∫ k, (-1 : ℝ) ^ k ∂ν := by
      rw [integral_add (integrable_const _) (hint.const_mul s), integral_const_mul, integral_const]
      simp
    rw [h2, smul_eq_mul] at h1
    linarith
  have h3 := key k₁ 1 fun k => by
    by_cases h : k = k₁
    · subst h; rw [Set.indicator_of_mem rfl, hk₁.neg_one_pow]; norm_num
    · rw [Set.indicator_of_notMem (by simpa using h)]
      rcases neg_one_pow_eq_or ℝ k with h' | h' <;> rw [h'] <;> norm_num
  have h4 := key k₂ (-1) fun k => by
    by_cases h : k = k₂
    · subst h; rw [Set.indicator_of_mem rfl, (Nat.not_even_iff_odd.1 hk₂).neg_one_pow]; norm_num
    · rw [Set.indicator_of_notMem (by simpa using h)]
      rcases neg_one_pow_eq_or ℝ k with h' | h' <;> rw [h'] <;> norm_num
  rw [abs_lt]
  constructor <;> linarith

omit [IsProbabilityMeasure ν] in
/-- The contribution of the degrees above `D` to the mean degree is small for some large `D`. -/
private lemma exists_tail_le {β : ℝ} (hβ : 0 < β) (hint : Integrable (fun k : ℕ => (k : ℝ)) ν)
    (D₀ : ℕ) :
    ∃ D ≥ D₀, ∫ k, (if D < k then (k : ℝ) else 0) ∂ν < β := by
  have h : Tendsto (fun D : ℕ => ∫ k, (if D < k then (k : ℝ) else 0) ∂ν) atTop
      (𝓝 (∫ _k, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun k => (k : ℝ))
      (fun _ => Measurable.of_discrete.aestronglyMeasurable) hint
      (fun D => Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
    · split_ifs <;> simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with D hD
      rw [ite_eq_right (by omega)]
  rw [integral_zero] at h
  obtain ⟨D, hD, hD'⟩ := ((h.eventually (gt_mem_nhds hβ)).and (eventually_ge_atTop D₀)).exists
  exact ⟨D, hD', hD⟩

end Deviation

section Moments

private lemma summable_sq_mul {p : ℕ → ℝ} {C α : ℝ} (hC : 0 < C) (hα : 3 < α)
    (hasymp : Tendsto (fun k : ℕ => p k / (C * (k : ℝ) ^ (-α))) atTop (𝓝 1)) (hp : ∀ k, 0 ≤ p k) :
    Summable fun k : ℕ => (k : ℝ) ^ 2 * p k := by
  have h1 : Summable fun k : ℕ => 2 * C * (k : ℝ) ^ (2 - α) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [hasymp.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_gt_atTop 0] with k hk hk0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hq : 0 < C * (k : ℝ) ^ (-α) := by positivity
  rw [div_lt_iff₀ hq] at hk
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp k)), sub_eq_add_neg,
    Real.rpow_add hk0', Real.rpow_two]
  have := mul_le_mul_of_nonneg_left hk.le (sq_nonneg (k : ℝ))
  linarith

private lemma eventually_ge_of_asymp {p : ℕ → ℝ} {C α : ℝ} (hC : 0 < C)
    (hasymp : Tendsto (fun k : ℕ => p k / (C * (k : ℝ) ^ (-α))) atTop (𝓝 1)) :
    ∀ᶠ k : ℕ in atTop, C / 2 * (k : ℝ) ^ (-α) ≤ p k := by
  filter_upwards [hasymp.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_gt_atTop 0] with k hk hk0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hq : 0 < C * (k : ℝ) ^ (-α) := by positivity
  rw [lt_div_iff₀ hq] at hk
  linarith

end Moments

end

/-! ### Choice of the parameters -/

section

section Params

/-- The expansion constant for the proportion `a` of the volume, if the average degree is at most
`μ`. -/
private noncomputable def gam (μ a : ℝ) : ℝ := 1 / (16 * μ * Real.log (8 * μ / a))

private lemma gam_pos {μ a : ℝ} (hμ : 1 ≤ μ) (ha : 0 < a) (ha1 : a ≤ 1) : 0 < gam μ a := by
  have : 0 < Real.log (8 * μ / a) := Real.log_pos (by rw [one_lt_div ha]; linarith)
  unfold gam; positivity

private lemma gam_le_one {μ a : ℝ} (hμ : 1 ≤ μ) (ha : 0 < a) (ha1 : a ≤ 1) : gam μ a ≤ 1 := by
  have h1 : 1 ≤ Real.log (8 * μ / a) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ha]
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  unfold gam
  rw [div_le_one (by positivity)]
  nlinarith

/-- A radius at which the balls contain more than half of the volume. -/
private noncomputable def steps (μ a : ℝ) : ℕ := ⌊4 / gam μ a * Real.log (1 / a)⌋₊ + 1

private lemma one_lt_steps {μ a : ℝ} (hμ : 1 ≤ μ) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 < (1 + gam μ a / 2) ^ steps μ a * a := by
  have hγ := gam_pos hμ ha ha1
  have hγ1 := gam_le_one hμ ha ha1
  have h1 : Real.exp (gam μ a / 4) ≤ 1 + gam μ a / 2 := by
    have h2 := Real.abs_exp_sub_one_le (x := gam μ a / 4)
      (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (by positivity : 0 < gam μ a / 4)] at h2
    have := (abs_le.1 h2).2
    linarith
  have h3 : 4 / gam μ a * Real.log (1 / a) < steps μ a := by
    unfold steps; push_cast; exact Nat.lt_floor_add_one _
  have h4 : Real.log (1 / a) < steps μ a * (gam μ a / 4) := by
    have h5 := mul_lt_mul_of_pos_right h3 (by positivity : 0 < gam μ a / 4)
    have h6 : 4 / gam μ a * Real.log (1 / a) * (gam μ a / 4) = Real.log (1 / a) := by field_simp
    linarith
  have h5 : 1 / a < (1 + gam μ a / 2) ^ steps μ a := by
    calc 1 / a = Real.exp (Real.log (1 / a)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (steps μ a * (gam μ a / 4)) := Real.exp_lt_exp.2 h4
      _ = Real.exp (gam μ a / 4) ^ steps μ a := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  rwa [div_lt_iff₀ ha] at h5

private lemma steps_le {μ a : ℝ} (hμ : 1 ≤ μ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (steps μ a : ℝ) ≤ 64 * μ * Real.log (8 * μ / a) ^ 2 + 1 := by
  have hl0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hl : Real.log (1 / a) ≤ Real.log (8 * μ / a) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha.le)
  have hγ := gam_pos hμ ha ha1
  unfold steps
  push_cast
  have h1 : 4 / gam μ a * Real.log (1 / a) ≤ 64 * μ * Real.log (8 * μ / a) ^ 2 := by
    have h2 : 4 / gam μ a = 64 * μ * Real.log (8 * μ / a) := by
      unfold gam; rw [div_div_eq_mul_div, div_one]; ring
    rw [h2, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by
      have := hl0.trans hl
      positivity)
  have := Nat.floor_le (a := 4 / gam μ a * Real.log (1 / a)) (by positivity)
  linarith

/-- The proportion of the volume from which expansion is used, for stars of degree `2K`. -/
private noncomputable def win (C α μ : ℝ) (K : ℕ) : ℝ := C / (160 * μ) * (2 * (K : ℝ)) ^ (1 - α)

/-- For large `K` the proportion `win C α μ K` is in `(0, 1]` and the radius `steps` for it is at
most `ε * K`. -/
private lemma eventually_steps_le {C α μ : ℝ} (hC : 0 < C) (hμ : 1 ≤ μ) (hα : 1 < α) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, 0 < win C α μ K ∧ win C α μ K ≤ 1 ∧
      (steps μ (win C α μ K) : ℝ) ≤ ε * K := by
  have hA : 0 < C / (160 * μ) := by positivity
  have h2K : Tendsto (fun K : ℕ => 2 * (K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hwin : Tendsto (fun K : ℕ => win C α μ K) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).comp h2K).const_mul
      (C / (160 * μ))
    rw [mul_zero] at h1
    refine h1.congr fun K => ?_
    simp only [win, Function.comp_apply, neg_sub]
  set l₀ : ℝ := Real.log (8 * μ / (C / (160 * μ))) with hl₀
  -- `log² = o(id)`
  have hlog : ∀ δ : ℝ, 0 < δ → ∀ᶠ K : ℕ in atTop, Real.log (2 * (K : ℝ)) ^ 2 ≤ δ * (2 * K) := by
    intro δ hδ
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hδ
    have h2 := h2K.eventually h1
    filter_upwards [h2] with K hK
    simp only [id, Real.norm_eq_abs] at hK
    rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)] at hK
  set Q : ℝ := 128 * μ * (α - 1) ^ 2 with hQ
  have hQ0 : 0 < Q := by
    have : 0 < α - 1 := by linarith
    positivity
  have hK : Tendsto (fun K : ℕ => ε / 2 * (K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hwin.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0,
    hlog (ε / (4 * Q)) (by positivity), hK.eventually_ge_atTop (128 * μ * l₀ ^ 2 + 1)]
    with K h1 h2 h3 h4
  have hK0 : (0 : ℝ) < K := by exact_mod_cast h2
  have hw : 0 < win C α μ K := by unfold win; positivity
  refine ⟨hw, h1.le, (steps_le hμ hw h1.le).trans ?_⟩
  have h5 : Real.log (8 * μ / win C α μ K) = l₀ + (α - 1) * Real.log (2 * K) := by
    have h6 : 8 * μ / win C α μ K = 8 * μ / (C / (160 * μ)) * (2 * (K : ℝ)) ^ (α - 1) := by
      have h7 : (2 * (K : ℝ)) ^ (1 - α) = ((2 * (K : ℝ)) ^ (α - 1))⁻¹ := by
        rw [← Real.rpow_neg (by positivity), neg_sub]
      unfold win
      rw [h7]
      have : 0 < (2 * (K : ℝ)) ^ (α - 1) := by positivity
      field_simp
    rw [h6, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  rw [h5]
  have h6 : (l₀ + (α - 1) * Real.log (2 * K)) ^ 2 ≤
      2 * l₀ ^ 2 + 2 * ((α - 1) ^ 2 * Real.log (2 * K) ^ 2) := by
    nlinarith [sq_nonneg (l₀ - (α - 1) * Real.log (2 * K))]
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 64 * μ)
  have h8 := mul_le_mul_of_nonneg_left h3 hQ0.le
  have h9 : Q * (ε / (4 * Q) * (2 * K)) = ε / 2 * K := by field_simp; ring
  rw [h9, hQ] at h8
  linarith

/-- Trial count `⌈3 / passProb lam ^ R⌉₊`; for `0 < lam`, it makes the geometric term
`(1 - passProb lam ^ R) ^ j` at most `3 / 40` (see `trialsNum_spec`). -/
private noncomputable def trialsNum (lam : ℝ) (R : ℕ) : ℕ := ⌈3 / passProb lam ^ R⌉₊

private lemma trialsNum_spec {lam : ℝ} (hlam : 0 < lam) (R : ℕ) :
    (1 - passProb lam ^ R) ^ trialsNum lam R ≤ 3 / 40 := by
  have hp := passProb_pos hlam
  have hρ : 0 < passProb lam ^ R := by positivity
  have hρ1 : passProb lam ^ R ≤ 1 := pow_le_one₀ hp.le (passProb_le_one lam)
  have h1 : 3 ≤ passProb lam ^ R * trialsNum lam R := by
    have := Nat.le_ceil (3 / passProb lam ^ R)
    rw [div_le_iff₀ hρ] at this
    unfold trialsNum; linarith
  calc (1 - passProb lam ^ R) ^ trialsNum lam R
      ≤ Real.exp (-passProb lam ^ R) ^ trialsNum lam R :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-passProb lam ^ R)]) _
    _ = Real.exp (-(passProb lam ^ R * trialsNum lam R)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 3 / 40 := by
        have h2 : (40 / 3 : ℝ) ≤ Real.exp 3 := by
          have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          have h4 := Real.exp_one_gt_d9
          have h5 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          rw [h3]; norm_num at h5 ⊢; linarith
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num at h2 ⊢; exact h2

private lemma trialsNum_le {lam : ℝ} (hlam : 0 < lam) (R : ℕ) :
    (trialsNum lam R : ℝ) ≤ 4 * Real.exp (R * -Real.log (passProb lam)) := by
  have hp := passProb_pos hlam
  have hρ : 0 < passProb lam ^ R := by positivity
  have hρ1 : passProb lam ^ R ≤ 1 := pow_le_one₀ hp.le (passProb_le_one lam)
  have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 / passProb lam ^ R)).le
  have h2 : Real.exp (R * -Real.log (passProb lam)) = 1 / passProb lam ^ R := by
    rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, one_div]
  have h3 : 1 ≤ 1 / passProb lam ^ R := by rw [le_div_iff₀ hρ]; linarith
  have h4 : 3 / passProb lam ^ R = 3 * (1 / passProb lam ^ R) := by ring
  rw [h2]
  unfold trialsNum
  linarith

private lemma trialsNum_pos {lam : ℝ} (hlam : 0 < lam) (R : ℕ) : 0 < trialsNum lam R :=
  Nat.ceil_pos.2 (by have := passProb_pos hlam; positivity)

/-- For large `K` the stars with `K` leaves satisfy the conditions used in `survival_of_good`. -/
private lemma eventually_params {C α μ lam : ℝ} (hC : 0 < C) (hμ : 1 ≤ μ) (hα : 1 < α)
    (hlam : 0 < lam) :
    ∀ᶠ K : ℕ in atTop, 0 < win C α μ K ∧ win C α μ K ≤ 1 ∧ 1 ≤ lam ^ 2 * K / 8 ∧
      ∀ R : ℕ, R = steps μ (win C α μ K) + steps μ (win C α μ K) →
      1 / ((39 : ℕ) + 1) + 1 / 40 + (1 + 11 * ((trialsNum lam R : ℝ) * R) *
        (K * (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊)) / ((1 + lam ^ 2 * K / 8) * (1 / 40) ^ 39) ≤
          (3 / 40 : ℝ) := by
  set P : ℝ := -Real.log (passProb lam) with hP
  have hP0 : 0 ≤ P := by
    rw [hP, neg_nonneg]; exact Real.log_nonpos (passProb_pos hlam).le (passProb_le_one lam)
  set c₁ : ℝ := lam / 4 * Real.log (1 + lam / 2) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (by positivity) (Real.log_pos (by linarith))
  have hKt : ∀ c : ℝ, 0 < c → Tendsto (fun K : ℕ => c * (K : ℝ)) atTop atTop := fun c hc =>
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlogK : ∀ᶠ K : ℕ in atTop, Real.log (K : ℝ) ≤ c₁ / 4 * K := by
    have h1 := Real.isLittleO_log_id_atTop.def (by positivity : 0 < c₁ / 4)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with K hK hK1
    simp only [id, Real.norm_eq_abs] at hK
    rw [abs_of_nonneg (Real.log_natCast_nonneg K), abs_of_nonneg (Nat.cast_nonneg K)] at hK
    exact hK
  filter_upwards [eventually_steps_le hC hμ hα
      (by positivity : 0 < c₁ / 4 / (2 * (1 + P))), eventually_gt_atTop 0, hlogK,
    (hKt (c₁ / 4) (by positivity)).eventually_ge_atTop (Real.log 44),
    (hKt (lam ^ 2 / 8) (by positivity)).eventually_ge_atTop (2 * 40 ^ 40)]
    with K h1 h2 h3 h4 h5
  obtain ⟨hw0, hw1, hst⟩ := h1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast h2
  have hω : 2 * 40 ^ 40 ≤ lam ^ 2 * K / 8 := by linarith
  refine ⟨hw0, hw1, le_trans (by norm_num) hω, fun R hR => ?_⟩
  have hR' : (R : ℝ) * (1 + P) ≤ c₁ / 4 * K := by
    rw [hR]; push_cast
    have h6 := mul_le_mul_of_nonneg_right hst (by positivity : 0 ≤ 2 * (1 + P))
    have h7 : c₁ / 4 / (2 * (1 + P)) * K * (2 * (1 + P)) = c₁ / 4 * K := by field_simp
    linarith
  have hb : (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊ ≤ Real.exp (-(c₁ * K)) := by
    have h6 : (1 / (1 + lam / 2) : ℝ) = Real.exp (-Real.log (1 + lam / 2)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    rw [h6, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h7 := mul_le_mul_of_nonneg_right (Nat.le_ceil (lam * K / 4))
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + lam / 2))
    rw [hc₁]
    linarith
  have hsmall : 11 * ((trialsNum lam R : ℝ) * R) * (K * (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊) ≤
      1 := by
    have h6 := trialsNum_le hlam R
    have h7 : (R : ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp (R : ℝ)]
    calc 11 * ((trialsNum lam R : ℝ) * R) * (K * (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊)
        ≤ 11 * ((4 * Real.exp (R * P)) * Real.exp R) * (K * Real.exp (-(c₁ * K))) := by gcongr
      _ = Real.exp (Real.log 44) * Real.exp (R * P) * Real.exp R * Real.exp (Real.log K) *
          Real.exp (-(c₁ * K)) := by
          rw [Real.exp_log (by norm_num), Real.exp_log hK0]; ring
      _ = Real.exp (Real.log 44 + R * P + R + Real.log K + -(c₁ * K)) := by
          simp only [Real.exp_add]
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_pos hc₁0 hK0])
  have h6 : (1 + 11 * ((trialsNum lam R : ℝ) * R) *
      (K * (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊)) / ((1 + lam ^ 2 * K / 8) * (1 / 40) ^ 39) ≤
      1 / 40 := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : 2 * 40 ^ 40 * ((1 / 40 : ℝ) ^ 39) ≤ (1 + lam ^ 2 * K / 8) * (1 / 40) ^ 39 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 : 2 * 40 ^ 40 * ((1 / 40 : ℝ) ^ 39) = 80 := by norm_num
    linarith
  have h7 : (1 : ℝ) / ((39 : ℕ) + 1) = 1 / 40 := by norm_num
  rw [h7]
  linarith

end Params

end

/-! ### The weight of a set of graphs and the total weight -/

section

section Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight `nswWeight` of a graph, in terms of `deg`. -/
private noncomputable def wt (p : ℕ → ℝ) (G : SimpleGraph V) : ℝ :=
  (∏ i, p (deg G i) * ((deg G i).factorial : ℝ)) / ((∑ i, deg G i) - 1).doubleFactorial

omit [DecidableEq V] in
private lemma wt_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (G : SimpleGraph V) : 0 ≤ wt p G :=
  div_nonneg (prod_nonneg fun _ _ => mul_nonneg (hp _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

omit [DecidableEq V] in
private lemma exists_sum_deg (G : SimpleGraph V) : ∃ m, ∑ i, deg G i = 2 * m := by
  classical
  refine ⟨#G.edgeFinset, ?_⟩
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun i _ => (degree_eq_deg G i).symm

private lemma mem_withDeg {d : V → ℕ} {G : SimpleGraph V} : G ∈ withDeg d ↔ deg G = d := by
  classical
  unfold withDeg
  rw [mem_filter]
  exact ⟨fun h => funext h.2, fun h => ⟨mem_univ _, fun i => congrFun h i⟩⟩

private lemma wt_of_mem {p : ℕ → ℝ} {d : V → ℕ} {G : SimpleGraph V} (hG : G ∈ withDeg d) :
    wt p G = (∏ i, p (d i)) * ((∏ i, ((d i).factorial : ℝ)) /
      ((∑ i, d i) - 1).doubleFactorial) := by
  rw [mem_withDeg] at hG
  subst hG
  rw [wt, prod_mul_distrib, mul_div_assoc]

variable {p : ℕ → ℝ} {hp : ∀ k, 0 ≤ p k} {hsum : HasSum p 1}

omit [DecidableEq V] in
/-- If the graphs of `X` have degree sequences in `𝒟`, and for each of these the weighted number of
graphs of `X` is at most `c * (2m - 1)!!`, then the weight of `X` is at most `c` times the
probability of `𝒟` for independent degrees. -/
private lemma sum_wt_le (X : Finset (SimpleGraph V)) (𝒟 : Set (V → ℕ)) {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ G ∈ X, deg G ∈ 𝒟)
    (hb : ∀ d ∈ 𝒟, ∀ m, ∑ i, d i = 2 * m →
      ∑ G ∈ X with deg G = d, ∏ i, ((d i).factorial : ℝ) ≤
        c * ((2 * m - 1).doubleFactorial : ℝ)) :
    ∑ G ∈ X, wt p G ≤ c * (Measure.pi fun _ : V => degLaw p hp hsum).real 𝒟 := by
  classical
  set P := Measure.pi fun _ : V => degLaw p hp hsum with hP
  rw [← sum_fiberwise_of_maps_to (g := deg) (t := X.image deg)
    (fun G hG => mem_image_of_mem _ hG)]
  have h1 : ∀ d ∈ X.image deg, ∑ G ∈ X with deg G = d, wt p G ≤ c * P.real {d} := by
    intro d hd
    obtain ⟨G₀, hG₀, hd₀⟩ := mem_image.1 hd
    obtain ⟨m, hm⟩ := exists_sum_deg G₀
    rw [hd₀] at hm
    have h2 := hb d (hd₀ ▸ hX G₀ hG₀) m hm
    rw [sum_congr rfl fun G hG => wt_of_mem (p := p) (mem_withDeg.2 (mem_filter.1 hG).2),
      ← mul_sum, ← sum_div, hm, hP, pi_real_singleton, mul_comm c]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hp _)
    rw [div_le_iff₀ (by exact_mod_cast Nat.doubleFactorial_pos _)]
    exact h2
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [sum_measureReal_singleton]
  refine measureReal_mono ?_
  intro d hd
  obtain ⟨G, hG, rfl⟩ := mem_image.1 (mem_coe.1 hd)
  exact hX G hG

/-- If for each degree sequence in `𝒢` the weighted number of simple graphs is at least `c * (2m -
1)!!`, then the total weight is at least `c` times the probability of `𝒢` for independent degrees.
-/
private lemma le_sum_wt {𝒢 : Set (V → ℕ)} (hfin : 𝒢.Finite) {c : ℝ}
    (hb : ∀ d ∈ 𝒢, c * (((∑ i, d i) - 1).doubleFactorial : ℝ) ≤
      (#(withDeg d) : ℝ) * ∏ i, ((d i).factorial : ℝ)) :
    c * (Measure.pi fun _ : V => degLaw p hp hsum).real 𝒢 ≤ ∑ G : SimpleGraph V, wt p G := by
  classical
  set P := Measure.pi fun _ : V => degLaw p hp hsum with hP
  have h0 : P.real 𝒢 = ∑ d ∈ hfin.toFinset, P.real {d} := by
    rw [sum_measureReal_singleton, Set.Finite.coe_toFinset]
  have h1 : ∀ d ∈ hfin.toFinset, c * P.real {d} ≤
      ∑ G ∈ univ.filter (fun G : SimpleGraph V => deg G ∈ hfin.toFinset) with deg G = d,
        wt p G := by
    intro d hd
    have h2 := hb d (hfin.mem_toFinset.1 hd)
    have h3 : (univ.filter fun G : SimpleGraph V => deg G ∈ hfin.toFinset).filter
        (fun G => deg G = d) = withDeg d := by
      ext G
      rw [mem_withDeg, mem_filter, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, h ▸ hd⟩, h⟩⟩
    rw [h3, sum_congr rfl fun G hG => wt_of_mem (p := p) hG, sum_const, nsmul_eq_mul, hP,
      pi_real_singleton]
    have h4 : (0 : ℝ) < ((∑ i, d i) - 1).doubleFactorial := by
      exact_mod_cast Nat.doubleFactorial_pos _
    rw [← le_div_iff₀ h4] at h2
    have h5 : (0 : ℝ) ≤ ∏ i, p (d i) := prod_nonneg fun i _ => hp _
    calc c * ∏ i, p (d i) ≤
        ((#(withDeg d) : ℝ) * (∏ i, ((d i).factorial : ℝ)) / ((∑ i, d i) - 1).doubleFactorial) *
          ∏ i, p (d i) := mul_le_mul_of_nonneg_right h2 h5
      _ = _ := by ring
  rw [h0, mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [sum_fiberwise_of_maps_to fun G hG => (mem_filter.1 hG).2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ => wt_nonneg hp G

end Weight

section GoodGraphs

variable {p : ℕ → ℝ}

/-- The properties of a typical graph on `n` vertices: the sum of the degrees is at most `μ * n`, at
least `c * n` vertices have degree `k`, the degrees more than `D` have sum at most `β * n`, and the
graph expands. -/
private def GoodGraph {n : ℕ} (μ c β a γ : ℝ) (k D : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ((∑ i, deg G i : ℕ) : ℝ) ≤ μ * n ∧ c * n ≤ #(univ.filter fun i => deg G i = k) ∧
    (heavy G D : ℝ) ≤ β * n ∧ Expands a γ G

/-- The total weight of the simple graphs on `n` vertices is bounded below for large `n`. -/
private lemma eventually_total (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hdeg : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) (hsq : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k)
    {k₁ k₂ : ℕ} (hk₁ : Even k₁) (hk₂ : ¬ Even k₂) (hp₁ : 0 < p k₁) (hp₂ : 0 < p k₂) :
    ∃ z₀ > 0, ∀ᶠ n : ℕ in atTop, z₀ ≤ ∑ G : SimpleGraph (Fin n), wt p G := by
  set ν := degLaw p hp hsum with hν
  have hsqint : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν := integrable_degLaw (by
    have h : ∀ k : ℕ, |(k : ℝ) ^ 2| = (k : ℝ) ^ 2 := fun k => abs_of_nonneg (sq_nonneg (k : ℝ))
    simpa only [h] using hsq)
  set m₂ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν with hm₂
  have hm₂0 : 0 ≤ m₂ := integral_nonneg fun k => sq_nonneg _
  set M₂ : ℝ := 8 * m₂ + 1 with hM₂
  have hM₂1 : 1 ≤ M₂ := by linarith
  set ρ := |∫ k, (-1 : ℝ) ^ k ∂ν| with hρ
  have hρ1 : ρ < 1 := abs_integral_neg_one_pow_lt hk₁ hk₂
    (by rw [hν, degLaw_real_singleton]; exact hp₁) (by rw [hν, degLaw_real_singleton]; exact hp₂)
  have hρ0 : 0 ≤ ρ := abs_nonneg _
  refine ⟨Real.exp (-4 * (M₂ + M₂ ^ 2)) * (1 / 4), by positivity, ?_⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hpow, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((64 * (M₂ + M₂ ^ 2)) ^ 2)]
    with n hn hn1 hn2
  set P := Measure.pi fun _ : Fin n => ν with hP
  set 𝒢 : Set (Fin n → ℕ) := {d | Even (∑ i, d i) ∧ ((∑ i, d i ^ 2 : ℕ) : ℝ) < M₂ * n ∧
    ∀ i, 3 ≤ d i} with h𝒢
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hfin : 𝒢.Finite := by
    refine (Set.Finite.pi fun _ : Fin n => Set.finite_Iic ⌈M₂ * n⌉₊).subset ?_
    intro d hd i _
    have h1 : d i ≤ ∑ j, d j ^ 2 := by
      refine le_trans ?_ (single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _)
        (mem_univ i))
      exact Nat.le_self_pow (by norm_num) _
    have h2 : ((∑ j, d j ^ 2 : ℕ) : ℝ) ≤ ⌈M₂ * n⌉₊ := hd.2.1.le.trans (Nat.le_ceil _)
    exact h1.trans (by exact_mod_cast h2)
  have hlow := le_sum_wt (hp := hp) (hsum := hsum) hfin (c := Real.exp (-4 * (M₂ + M₂ ^ 2)))
    fun d hd => by
      obtain ⟨m, hm⟩ := hd.1
      have hm' : ∑ i, d i = 2 * m := by rw [hm]; ring
      rw [hm']
      exact exp_le_withDeg hm' hd.2.2 hM₂1 (by rw [hcard]; exact hd.2.1.le)
        (by rw [hcard]; exact hn2)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hlow
  -- the probability of the good degree sequences
  have h1 := pi_even (ν := ν) (V := Fin n) (ρ := ρ) le_rfl
  have h2 := pi_markov (V := Fin n) hsqint (fun k => sq_nonneg _) (by linarith : 0 < M₂)
    (by rw [hcard]; omega)
  have h3 : P.real {d | ∃ i, d i < 3} = 0 := by
    have h4 : {d : Fin n → ℕ | ∃ i, d i < 3} = ⋃ i, (fun d : Fin n → ℕ => d i) ⁻¹' {k | k < 3} := by
      ext d; simp
    rw [measureReal_def, h4, (measure_iUnion_null_iff).2, ENNReal.toReal_zero]
    intro i
    rw [(measurePreserving_eval (fun _ : Fin n => ν) i).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    have h5 : {k : ℕ | k < 3} = {0} ∪ {1} ∪ {2} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
    rw [h5, measure_union_null_iff, measure_union_null_iff, hν, degLaw_singleton, degLaw_singleton,
      degLaw_singleton, hdeg.1, hdeg.2.1, hdeg.2.2]
    simp
  have h6 : {d : Fin n → ℕ | Even (∑ i, d i)} ⊆ 𝒢 ∪
      ({d | M₂ * Fintype.card (Fin n) ≤ ∑ i, ((d i : ℕ) : ℝ) ^ 2} ∪ {d | ∃ i, d i < 3}) := by
    intro d hd
    by_cases h7 : M₂ * Fintype.card (Fin n) ≤ ∑ i, ((d i : ℕ) : ℝ) ^ 2
    · exact Or.inr (Or.inl h7)
    by_cases h8 : ∃ i, d i < 3
    · exact Or.inr (Or.inr h8)
    refine Or.inl ⟨hd, ?_, by push Not at h8; exact h8⟩
    rw [not_le, hcard] at h7
    push_cast
    exact h7
  have h7 := (measureReal_mono h6 (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  rw [h3] at h7
  have h8 : m₂ / M₂ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [hcard] at h1
  linarith

end GoodGraphs

end

/-! ### Typical graphs -/

section

section BadGraphs

variable {p : ℕ → ℝ}

private lemma sum_union_le_add {α : Type*} [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (s t : Finset α) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hf a)

/-- The graphs for which a sum over the degrees deviates by at least `ε * n` from its mean for
independent degrees have weight at most of order `1 / n`. -/
private lemma sum_wt_deviation_le (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {n : ℕ} (hn : 0 < n)
    {φ : ℕ → ℝ} (hφ : MemLp φ 2 (degLaw p hp hsum)) {ε : ℝ} (hε : 0 < ε)
    (X : Finset (SimpleGraph (Fin n)))
    (hX : ∀ G ∈ X, ε * n ≤ |∑ i, φ (deg G i) - n * ∫ k, φ k ∂(degLaw p hp hsum)|) :
    ∑ G ∈ X, wt p G ≤ Var[φ; degLaw p hp hsum] / ε ^ 2 / n := by
  classical
  have h1 := sum_wt_le (hp := hp) (hsum := hsum) X
    {d | ε * Fintype.card (Fin n) ≤ |∑ i, φ (d i) - Fintype.card (Fin n) *
      ∫ k, φ k ∂(degLaw p hp hsum)|} zero_le_one
    (fun G hG => by simpa using hX G hG) (fun d _ m hm => by
      rw [one_mul]
      refine le_trans ?_ (card_withDeg_le hm)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_le_card fun G hG => mem_withDeg.2 (mem_filter.1 hG).2)
  rw [one_mul] at h1
  have h2 := pi_deviation (V := Fin n) hφ hε (by simpa using hn)
  rw [Fintype.card_fin] at h1 h2
  exact h1.trans h2

/-- The graphs with degrees at least `3` and with sum of the degrees at most `μ * n` that do not
expand have exponentially small weight. -/
private lemma sum_wt_not_expands_le (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {n : ℕ} (hn : 0 < n)
    {a μ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hμ : 1 ≤ μ) (X : Finset (SimpleGraph (Fin n)))
    (hX : ∀ G ∈ X, ((∑ i, deg G i : ℕ) : ℝ) ≤ μ * n ∧ (∀ i, 3 ≤ deg G i) ∧
      ¬ Expands a (gam μ a) G) :
    ∑ G ∈ X, wt p G ≤ (μ * n + 1) ^ 2 * Real.exp (-(a * n / 8)) := by
  classical
  have h1 := sum_wt_le (hp := hp) (hsum := hsum) X
    {d | ((∑ i, d i : ℕ) : ℝ) ≤ μ * n ∧ ∀ i, 3 ≤ d i}
    (c := (μ * n + 1) ^ 2 * Real.exp (-(a * n / 8))) (by positivity)
    (fun G hG => ⟨(hX G hG).1, (hX G hG).2.1⟩) (fun d hd m hm => by
      have hd1 : 2 * (m : ℝ) ≤ μ * n := by
        have h2 := hd.1
        rw [hm] at h2; push_cast at h2; exact h2
      have hm1 : 1 ≤ m := by
        have h3 := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hn⟩ : Fin n))
        have h4 := hd.2 ⟨0, hn⟩
        omega
      have h2 := sum_not_expands_le hm hm1 hd.2 ha ha1 hμ (by rw [Fintype.card_fin]; exact hd1)
      have h3 : ∑ G ∈ X with deg G = d, ∏ i, ((d i).factorial : ℝ) ≤
          ∑ G ∈ (withDeg d).filter
            (fun G => ¬ Expands a (1 / (16 * μ * Real.log (8 * μ / a))) G),
            ∏ i, ((d i).factorial : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro G hG
        obtain ⟨hG1, hG2⟩ := mem_filter.1 hG
        exact mem_filter.2 ⟨mem_withDeg.2 hG2, (hX G hG1).2.2⟩
      refine h3.trans (h2.trans ?_)
      rw [Fintype.card_fin, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine h1.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)

private lemma tendsto_poly_exp {μ a : ℝ} (hμ : 1 ≤ μ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (μ * n + 1) ^ 2 * Real.exp (-(a * n / 8))) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => a / 8 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul
    ((8 * μ / a + 1) ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [hx.eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  have h2 : μ * n + 1 ≤ (8 * μ / a + 1) * (a / 8 * n) := by
    have h3 : (8 * μ / a + 1) * (a / 8 * n) = μ * n + a / 8 * n := by field_simp
    rw [h3]; linarith
  have h4 : -(a * (n : ℝ) / 8) = -(a / 8 * n) := by ring
  rw [h4, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (Real.exp_pos _).le

/-- For a suitable `D`, the graphs on `n` vertices that are not good have weight at most `ε` for
large `n`. -/
private lemma eventually_bad (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (hdeg : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) (hsq : Summable fun k : ℕ => (k : ℝ) ^ 2 * p k)
    {μ : ℝ} (hμ1 : 1 ≤ μ) (hμ : ∫ k : ℕ, (k : ℝ) ∂(degLaw p hp hsum) + 1 ≤ μ) {k : ℕ}
    (hk : 0 < p k) {a β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hβ : 0 < β) (D₀ : ℕ) :
    ∃ D ≥ D₀, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ X : Finset (SimpleGraph (Fin n)),
      (∀ G ∈ X, ¬ GoodGraph μ (p k / 2) β a (gam μ a) k D G) → ∑ G ∈ X, wt p G ≤ ε := by
  classical
  set ν := degLaw p hp hsum with hν
  have hsqint : Integrable (fun k : ℕ => (k : ℝ) ^ 2) ν := integrable_degLaw (by
    have h : ∀ k : ℕ, |(k : ℝ) ^ 2| = (k : ℝ) ^ 2 := fun k => abs_of_nonneg (sq_nonneg (k : ℝ))
    simpa only [h] using hsq)
  have hdom : ∀ φ : ℕ → ℝ, (∀ k : ℕ, |φ k| ≤ k + 1) → MemLp φ 2 ν := by
    intro φ hφ
    have h1 : MemLp (fun k : ℕ => (k : ℝ)) 2 ν :=
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hsqint
    have h2 : MemLp (fun k : ℕ => (k : ℝ) + 1) 2 ν := h1.add (memLp_const 1)
    refine h2.mono Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    exact hφ k
  have hφ1 : MemLp (fun k : ℕ => (k : ℝ)) 2 ν := hdom _ fun k => by
    rw [abs_of_nonneg (Nat.cast_nonneg k)]; linarith
  set φ₂ : ℕ → ℝ := ({k} : Set ℕ).indicator fun _ => 1 with hφ₂
  have hφ2 : MemLp φ₂ 2 ν := hdom _ fun j => by
    rw [hφ₂, Set.indicator_apply]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    split_ifs
    · rw [abs_one]; linarith
    · rw [abs_zero]; linarith
  have hint2 : ∫ j, φ₂ j ∂ν = p k := by
    rw [hφ₂, integral_indicator_const _ (measurableSet_singleton k), hν, degLaw_real_singleton,
      smul_eq_mul, mul_one]
  obtain ⟨D, hD, hDβ⟩ := exists_tail_le (ν := ν) (half_pos hβ) (hφ1.integrable one_le_two) D₀
  set φ₃ : ℕ → ℝ := fun j => if D < j then (j : ℝ) else 0 with hφ₃
  have hφ3 : MemLp φ₃ 2 ν := hdom _ fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [hφ₃]
    split_ifs
    · rw [abs_of_nonneg this]; linarith
    · rw [abs_zero]; linarith
  refine ⟨D, hD, fun ε hε => ?_⟩
  have hk2 : 0 < p k / 2 := half_pos hk
  have hβ2 : 0 < β / 2 := half_pos hβ
  have hlim : Tendsto (fun n : ℕ => Var[fun k : ℕ => (k : ℝ); ν] / 1 ^ 2 / (n : ℝ) +
      Var[φ₂; ν] / (p k / 2) ^ 2 / (n : ℝ) + Var[φ₃; ν] / (β / 2) ^ 2 / (n : ℝ) +
      (μ * n + 1) ^ 2 * Real.exp (-(a * n / 8))) atTop (𝓝 (0 + 0 + 0 + 0)) :=
    (((tendsto_const_div_atTop_nhds_zero_nat _).add
      (tendsto_const_div_atTop_nhds_zero_nat _)).add
      (tendsto_const_div_atTop_nhds_zero_nat _)).add (tendsto_poly_exp hμ1 ha)
  rw [add_zero, add_zero, add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0 X hX
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hw : ∀ G : SimpleGraph (Fin n), 0 ≤ wt p G := wt_nonneg hp
  -- the four ways to be bad with positive weight
  set X₁ := X.filter fun G => 1 * (n : ℝ) ≤ |∑ i, ((deg G i : ℕ) : ℝ) - n * ∫ k : ℕ, (k : ℝ) ∂ν|
    with hX₁
  set X₂ := X.filter fun G => p k / 2 * (n : ℝ) ≤ |∑ i, φ₂ (deg G i) - n * ∫ k, φ₂ k ∂ν| with hX₂
  set X₃ := X.filter fun G => β / 2 * (n : ℝ) ≤ |∑ i, φ₃ (deg G i) - n * ∫ k, φ₃ k ∂ν| with hX₃
  set X₄ := X.filter fun G => ((∑ i, deg G i : ℕ) : ℝ) ≤ μ * n ∧ (∀ i, 3 ≤ deg G i) ∧
      ¬ Expands a (gam μ a) G with hX₄
  have h1 := sum_wt_deviation_le hp hsum hn0 hφ1 one_pos X₁ fun G hG => (mem_filter.1 hG).2
  have h2 := sum_wt_deviation_le hp hsum hn0 hφ2 hk2 X₂ fun G hG => (mem_filter.1 hG).2
  have h3 := sum_wt_deviation_le hp hsum hn0 hφ3 hβ2 X₃ fun G hG => (mem_filter.1 hG).2
  have h4 := sum_wt_not_expands_le hp hsum hn0 ha ha1 hμ1 X₄ fun G hG => (mem_filter.1 hG).2
  have hcover : ∑ G ∈ X, wt p G ≤ ∑ G ∈ ((X₁ ∪ X₂) ∪ X₃) ∪ X₄, wt p G := by
    rw [← sum_subset (s₁ := X.filter fun G => wt p G ≠ 0) (filter_subset _ _) (fun G hG h => by
      by_contra h'; exact h (mem_filter.2 ⟨hG, h'⟩))]
    refine sum_le_sum_of_subset_of_nonneg (fun G hG => ?_) fun G _ _ => hw G
    obtain ⟨hGX, hG0⟩ := mem_filter.1 hG
    have hG3 : ∀ i, 3 ≤ deg G i := by
      intro i
      by_contra h
      refine hG0 ?_
      have hz : p (deg G i) = 0 := by
        have h5 : deg G i = 0 ∨ deg G i = 1 ∨ deg G i = 2 := by omega
        rcases h5 with h5 | h5 | h5 <;> rw [h5]
        exacts [hdeg.1, hdeg.2.1, hdeg.2.2]
      unfold wt
      rw [prod_eq_zero (mem_univ i) (by rw [hz, zero_mul]), zero_div]
    by_cases g1 : ((∑ i, deg G i : ℕ) : ℝ) ≤ μ * n
    swap
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hGX, ?_⟩)))
      rw [not_le] at g1; push_cast at g1
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    by_cases g2 : p k / 2 * n ≤ #(univ.filter fun i => deg G i = k)
    swap
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hGX, ?_⟩)))
      have h5 : ∑ i, φ₂ (deg G i) = #(univ.filter fun i => deg G i = k) := by
        rw [card_filter]; push_cast
        exact sum_congr rfl fun i _ => by rw [hφ₂, Set.indicator_apply]; rfl
      rw [h5, hint2]
      rw [not_le] at g2
      refine le_trans ?_ (neg_le_abs _)
      linarith
    by_cases g3 : (heavy G D : ℝ) ≤ β * n
    swap
    · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hGX, ?_⟩))
      have h5 : ∑ i, φ₃ (deg G i) = heavy G D := by
        rw [heavy, sum_filter]; push_cast
        exact sum_congr rfl fun i _ => by simp only [hφ₃]
      rw [h5]
      rw [not_le] at g3
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    refine mem_union_right _ (mem_filter.2 ⟨hGX, g1, hG3, fun h => hX G hGX ⟨g1, g2, g3, h⟩⟩)
  have h5 := sum_union_le_add hw ((X₁ ∪ X₂) ∪ X₃) X₄
  have h6 := sum_union_le_add hw (X₁ ∪ X₂) X₃
  have h7 := sum_union_le_add hw X₁ X₂
  rw [← hν] at h1 h2 h3
  linarith

end BadGraphs

end

/-! ### Proof of the theorem -/

section

section Assembly

/-- On a good graph with `n` vertices the infection survives at positive density for a time that is
exponential in `n`. -/
private lemma survival_of_good {pk C α μ lam₀ lam : ℝ} (hC : 0 < C) (hμ : 1 ≤ μ) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hlam₀ : lam ≤ lam₀) (hpk : 0 < pk) {K D : ℕ} (hK : 1 ≤ K) (hD : 2 * K ≤ D)
    (hpK : C / 2 * ((2 * K : ℕ) : ℝ) ^ (-α) ≤ pk) {a β : ℝ} (ha : a = win C α μ K) (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hβ1 : β ≤ pk / 4) (hβ2 : β ≤ gam μ a * a * pk / 4)
    (hω : 1 ≤ lam ^ 2 * K / 8) {R : ℕ} (hR : R = steps μ a + steps μ a)
    (hpar : 1 / ((39 : ℕ) + 1) + 1 / 40 + (1 + 11 * ((trialsNum lam R : ℝ) * R) *
        (K * (1 / (1 + lam / 2)) ^ ⌈lam * K / 4⌉₊)) / ((1 + lam ^ 2 * K / 8) * (1 / 40) ^ 39) ≤
          (3 / 40 : ℝ)) :
    ∃ q > 0, ∃ θ > 0, ∃ C' > 0, ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
      GoodGraph μ (pk / 2) β a (gam μ a) (2 * K) D G → ∀ t : ℝ, 0 ≤ t →
        semi (contactRateMatrix G lam₀) t (fun S => if (#S : ℝ) < q * n then 1 else 0) univ ≤
          C' * (1 + t * n) * Real.exp (-(θ * n)) := by
  classical
  have hγ := gam_pos hμ ha0 ha1
  have hlam₀' : 0 < lam₀ := hlam.trans_le hlam₀
  have hR1 : 1 ≤ R := by rw [hR]; unfold steps; omega
  have hj1 := trialsNum_pos hlam R
  set j := trialsNum lam R with hj
  set T₁ : ℝ := (j : ℝ) * R with hT₁
  have hT₁0 : 0 < T₁ := by
    have h1 : (0 : ℝ) < j := by exact_mod_cast hj1
    have h2 : (0 : ℝ) < R := by exact_mod_cast hR1
    positivity
  set T : ℝ := 11 * T₁ with hT
  have hT0 : 0 < T := by positivity
  set M : ℝ := T * Real.exp (lam * D * T) with hM
  have hM0 : 0 < M := by positivity
  set c : ℝ := 1 + lam₀ * μ with hc
  have hc1 : 1 ≤ c := by
    have : 0 < lam₀ * μ := by positivity
    linarith
  set θ : ℝ := min (1 / M) (pk / 80 / (M ^ 2 * c)) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθM : θ * M ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / M) (pk / 80 / (M ^ 2 * c))) hM0.le
    rwa [one_div_mul_cancel hM0.ne'] at h1
  have hθR : θ * (M ^ 2 * c) ≤ pk / 80 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / M) (pk / 80 / (M ^ 2 * c)))
      (by positivity : 0 ≤ M ^ 2 * c)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  refine ⟨3 * T₁ * (pk / 4) / M, by positivity, θ * (3 * T₁ * (pk / 4)), by positivity,
    c * Real.exp (θ * M), by positivity, ?_⟩
  intro n hn G hG t ht
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  set H := prune G D with hH
  set W : ℝ := ((∑ i, deg G i : ℕ) : ℝ) with hW
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- the stars
  set Z : Finset (Fin n) := univ.filter fun i => deg G i = 2 * K ∧ K ≤ deg H i with hZ
  have hZcard : pk / 4 * n ≤ #Z := by
    have h1 := mul_card_light_le G hD
    set B : Finset (Fin n) := univ.filter fun i => deg G i = 2 * K ∧ ¬ K ≤ deg H i with hB
    have h2 : #(univ.filter fun i => deg G i = 2 * K) = #Z + #B := by
      rw [hZ, hB, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
    have h3 : (#B : ℝ) ≤ β * n := by
      refine le_trans ?_ hG3
      exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega)).trans h1
    have h4 : ((#Z : ℝ) + #B) = #(univ.filter fun i => deg G i = 2 * K) := by
      rw [h2]; push_cast; rfl
    have h5 := mul_le_mul_of_nonneg_right hβ1 hn0.le
    linarith
  have hZ0 : 0 < #Z := by
    have : (0 : ℝ) < #Z := lt_of_lt_of_le (by positivity) hZcard
    exact_mod_cast this
  have hWlow : pk * n ≤ W := by
    have h1 : 2 * K * #(univ.filter fun i => deg G i = 2 * K) ≤ ∑ i, deg G i := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun i hi => (mem_filter.1 hi).2.ge)
        (sum_le_sum_of_subset (filter_subset _ _))
    have h2 : 2 * (K : ℝ) * #(univ.filter fun i => deg G i = 2 * K) ≤ W := by
      rw [hW]; exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ 2 * (K : ℝ))
    have h4 : 0 ≤ ((K : ℝ) - 1) * (pk * n) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hWpos : 0 < ∑ i, deg G i := by
    have : 0 < W := lt_of_lt_of_le (by positivity) hWlow
    rw [hW] at this; exact_mod_cast this
  have hheavy : 2 * (heavy G D : ℝ) ≤ gam μ a / 2 * (a * W) := by
    have h1 := mul_le_mul_of_nonneg_left hWlow (by positivity : 0 ≤ gam μ a / 2 * a)
    have h2 := mul_le_mul_of_nonneg_right hβ2 hn0.le
    linarith
  have hZa : a * W ≤ #Z / 20 * ((2 * K : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hG1 ha0.le
    have h2 : a * μ ≤ pk * (2 * K) / 80 := by
      have h2K : (0 : ℝ) < 2 * K := by linarith
      have h3 : (2 * (K : ℝ)) ^ (1 - α) = 2 * K * (2 * (K : ℝ)) ^ (-α) := by
        rw [sub_eq_add_neg, Real.rpow_add h2K, Real.rpow_one]
      push_cast at hpK
      have h4 := mul_le_mul_of_nonneg_left hpK (by positivity : 0 ≤ 2 * (K : ℝ) / 80)
      have h5 : a * μ = C / 160 * (2 * K * (2 * (K : ℝ)) ^ (-α)) := by
        rw [ha, win, h3]; field_simp
      rw [h5]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hn0.le
    have h4 := mul_le_mul_of_nonneg_right hZcard (by positivity : 0 ≤ 2 * (K : ℝ) / 20)
    push_cast
    linarith
  -- each star keeps its centre infected
  have hstar : ∀ x ∈ Z, ∀ S, x ∈ S → ∀ s, 0 ≤ s → s ≤ T →
      semi (contactRateMatrix H lam) s (well x) S ≤ 3 / 40 := by
    intro x hx S hxS s hs0 hsT
    obtain ⟨L, hL1, hL2⟩ := exists_subset_card_eq
      (show K ≤ #(univ.filter fun j => H.Adj x j) from (mem_filter.1 hx).2.2)
    have h1 := star_alive (H := H) (x := x) (L := L) (ω := lam ^ 2 * K / 8) (m₀ := 39)
      (e' := 1 / 40) (T := T) hlam hlam1 (fun j hj => (mem_filter.1 (hL1 hj)).2) hω
      (by rw [hL2]) (by norm_num) (by norm_num) hs0 hsT hxS
    rw [hL2] at h1
    exact h1.trans hpar
  have hcov : ∀ A ⊆ Z, (#Z : ℝ) / 20 ≤ #A → 19 / 20 * (#Z : ℝ) ≤ #(Z ∩ ball H A R) := by
    intro A hA hA'
    rw [hR]
    exact cover ha0 hγ hG4 hWpos hheavy (one_lt_steps hμ ha0 ha1)
      (fun x hx => (mem_filter.1 hx).2.1) hZa hA hA'
  have hcore := survival_core (G := G) (H := H) (lam₀ := lam₀) (lam := lam) (D := D) (Z := Z)
    (T₁ := T₁) (T := T) (M := M) (Rt := c * n) (θ := θ) (prune_le G D) hlam hlam₀
    (deg_prune_le G D) hZ0 hT₁0 rfl
    (fun S hS τ h1 h2 => semi_countIn_ge hlam hstar (trialsNum_spec hlam R) le_rfl hcov hS h1 h2)
    hM ?_ hθ0 hθM ?_ ht
  · have hQ := isRateMatrix_contact G hlam₀'.le
    have h1 : ∀ S : Finset (Fin n), (if (#S : ℝ) < 3 * T₁ * (pk / 4) / M * n then (1 : ℝ) else 0) ≤
        if M * #S < 3 * T₁ * #Z then 1 else 0 := by
      intro S
      by_cases h2 : (#S : ℝ) < 3 * T₁ * (pk / 4) / M * n
      · have h3 : M * #S < 3 * T₁ * #Z := by
          have h4 := mul_lt_mul_of_pos_left h2 hM0
          have h5 : M * (3 * T₁ * (pk / 4) / M * n) = 3 * T₁ * (pk / 4 * n) := by field_simp
          have h6 := mul_le_mul_of_nonneg_left hZcard (by positivity : 0 ≤ 3 * T₁)
          linarith
        rw [ite_eq_left h2, ite_eq_left h3]
      · rw [ite_eq_right h2]; split_ifs <;> norm_num
    refine (semi_mono hQ ht h1 univ).trans (hcore.trans ?_)
    have h2 : 1 + t * (c * n) ≤ c * (1 + t * n) := by linarith
    have h3 : Real.exp (-(θ * (3 * T₁ * #Z - M))) ≤
        Real.exp (θ * M) * Real.exp (-(θ * (3 * T₁ * (pk / 4)) * n)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_left hZcard (by positivity : 0 ≤ θ * (3 * T₁))
      linarith
    calc (1 + t * (c * n)) * Real.exp (-(θ * (3 * T₁ * #Z - M)))
        ≤ (c * (1 + t * n)) *
          (Real.exp (θ * M) * Real.exp (-(θ * (3 * T₁ * (pk / 4)) * n))) := by gcongr
      _ = _ := by ring
  · have h1 := mul_le_mul_of_nonneg_left hG1 hlam₀'.le
    rw [hcard, hc]
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hθR hn0.le
    linarith

/-- The law of the size of the state at time `t`, in terms of the semigroup. -/
private lemma prob_eq {n : ℕ} {Q : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ} (hQ : IsRateMatrix Q)
    (t : ℝ≥0) (r : ℝ) :
    (ctmcInputMeasure hQ).real {ω | r ≤ ((ctmcPath Q univ ω t).card : ℝ)} =
      1 - semi Q t (fun S => if (#S : ℝ) < r then 1 else 0) univ := by
  classical
  have hm : ∀ S, MeasurableSet {ω : ℕ → (Finset (Fin n) → Finset (Fin n)) × ℝ |
      ctmcPath Q univ ω t = S} := fun S =>
    measurable_ctmcPath univ t (measurableSet_singleton S)
  have h1 : {ω : ℕ → (Finset (Fin n) → Finset (Fin n)) × ℝ |
      r ≤ ((ctmcPath Q univ ω t).card : ℝ)} =
      (⋃ S ∈ univ.filter (fun S : Finset (Fin n) => (#S : ℝ) < r),
        {ω | ctmcPath Q univ ω t = S})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, mem_filter, mem_univ,
      true_and, exists_prop, not_exists, not_and]
    constructor
    · intro h S hS he
      rw [he] at h
      exact absurd hS (not_lt.2 h)
    · intro h
      by_contra h'
      exact h _ (not_le.1 h') rfl
  have h2 : MeasurableSet (⋃ S ∈ univ.filter (fun S : Finset (Fin n) => (#S : ℝ) < r),
      {ω : ℕ → (Finset (Fin n) → Finset (Fin n)) × ℝ | ctmcPath Q univ ω t = S}) :=
    Finset.measurableSet_biUnion _ fun S _ => hm S
  rw [h1, probReal_compl_eq_one_sub h2, measureReal_biUnion_finset ?_ fun S _ => hm S]
  · rw [semi_apply, sum_filter]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [IsRateMatrix.ctmcInputMeasure_real_ctmcPath_eq]
    split_ifs <;> simp
  · intro S _ S' _ hSS'
    exact Set.disjoint_left.2 fun ω h h' => hSS' (h.symm.trans h')

/-- For times up to `exp (n ^ (1 - δ))`, the error probability in `survival_of_good` is small for
large `n`. -/
private lemma eventually_time {θ C' : ℝ} (hθ : 0 < θ) (hC' : 0 < C') {δ : ℝ} (hδ : 0 < δ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      C' * (1 + Real.exp ((n : ℝ) ^ (1 - δ)) * n) * Real.exp (-(θ * n)) ≤ ε := by
  have h1 := (tendsto_poly_exp (μ := 1) (a := 4 * θ) le_rfl (by positivity)).const_mul C'
  rw [mul_zero] at h1
  have h2 := ((tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (half_pos hθ))
  filter_upwards [h1.eventually (gt_mem_nhds hε), h2, eventually_gt_atTop 0] with n h3 h4 h5
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 : (n : ℝ) ^ (1 - δ) ≤ θ / 2 * n := by
    rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right h4.le hn.le
  refine le_trans ?_ h3.le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  have h7 : Real.exp (-(4 * θ * n / 8)) = Real.exp (θ / 2 * n) * Real.exp (-(θ * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h7, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h8 : (1 : ℝ) ≤ Real.exp (θ / 2 * n) := Real.one_le_exp (by positivity)
  have h9 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h6) hn.le
  have h10 : (1 + (n : ℝ)) * Real.exp (θ / 2 * n) ≤ (1 * n + 1) ^ 2 * Real.exp (θ / 2 * n) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith
  linarith

/-- **Chatterjee–Durrett theorem** (Chatterjee and Durrett 2009, Theorem 1). Let `p` be a degree
law on `ℕ` (`p_k ≥ 0`, `∑ p_k = 1`) with `p_0 = p_1 = p_2 = 0` (every degree at least `3`) and
`p_k / (C k^(-α)) → 1` as `k → ∞` for some `C > 0` and `α > 3`. Let `λ > 0`. Then there is
`q > 0` such that for every `δ > 0` and `ε > 0`, for all large `n` and all times
`0 ≤ t ≤ exp(n^(1-δ))`, the probability (over the Newman–Strogatz–Watts graph on `n` vertices
and the contact process started from all vertices infected) that at least `q n` vertices are
infected at time `t` is at least `1 - ε`. (`hQ` records that each contact-process rate matrix is
a rate matrix.) In particular the critical value of the contact process on these graphs is `0`.

Source: Chatterjee and Durrett (2009), Theorem 1. -/
theorem exists_pos_forall_annealedProb (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (hdeg : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) (C α : ℝ) (hC : 0 < C)
    (hα : 3 < α) (hasymp : Tendsto (fun k : ℕ => p k / (C * (k : ℝ) ^ (-α))) atTop (𝓝 1))
    (lam : ℝ) (hlam : 0 < lam)
    (hQ : ∀ n (G : SimpleGraph (Fin n)), IsRateMatrix (contactRateMatrix G lam)) :
    ∃ q > 0, ∀ δ : ℝ, 0 < δ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0,
      (t : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 - δ)) → 1 - ε ≤ annealedProb p lam hQ n t q := by
  classical
  have hsq := summable_sq_mul hC hα hasymp hp
  have hlow := eventually_ge_of_asymp hC hasymp
  set lam' : ℝ := min lam 1 with hlam'
  have hlam'0 : 0 < lam' := lt_min hlam one_pos
  set μ : ℝ := ∫ k : ℕ, (k : ℝ) ∂(degLaw p hp hsum) + 1 with hμ
  have hμ1 : 1 ≤ μ := by
    have : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂(degLaw p hp hsum) := integral_nonneg fun k => Nat.cast_nonneg k
    linarith
  have h2K : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K => by simp only [id]; omega) tendsto_id
  -- the degree of the stars
  obtain ⟨K, ⟨ha0, ha1, hω, hpar⟩, hpK, hK1⟩ := ((eventually_params (α := α) hC hμ1 (by linarith)
    hlam'0).and ((h2K.eventually hlow).and (eventually_ge_atTop 1))).exists
  set a : ℝ := win C α μ K with ha
  have hpos : ∀ k : ℕ, 0 < k → C / 2 * (k : ℝ) ^ (-α) ≤ p k → 0 < p k := by
    intro k hk h
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact lt_of_lt_of_le (by positivity) h
  have hpk : 0 < p (2 * K) := hpos _ (by omega) hpK
  have hγ := gam_pos hμ1 ha0 ha1
  set β : ℝ := min (p (2 * K) / 4) (gam μ a * a * p (2 * K) / 4) with hβ
  have hβ0 : 0 < β := lt_min (by positivity) (by positivity)
  obtain ⟨D, hD, hbad⟩ := eventually_bad hp hsum hdeg hsq hμ1 le_rfl hpk ha0 ha1 hβ0 (2 * K)
  obtain ⟨q, hq, θ, hθ, C', hC', hsurv⟩ := survival_of_good (R := steps μ a + steps μ a) hC hμ1
    hlam'0 (min_le_right _ _) (min_le_left lam 1) hpk hK1 hD hpK ha ha0 ha1 (min_le_left _ _)
    (min_le_right _ _) hω rfl (hpar _ rfl)
  -- both parities have positive probability
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hlow
  obtain ⟨z₀, hz₀, hZ⟩ := eventually_total hp hsum hdeg hsq (k₁ := 2 * (K₀ + 1))
    (k₂ := 2 * (K₀ + 1) + 1) (even_two_mul _) (by rw [Nat.not_even_iff_odd]; exact ⟨_, rfl⟩)
    (hpos _ (by omega) (hK₀ _ (by omega))) (hpos _ (by omega) (hK₀ _ (by omega)))
  refine ⟨q, hq, fun δ hδ ε hε => ?_⟩
  filter_upwards [hZ, hbad (ε / 2 * z₀) (by positivity), eventually_time hθ hC' hδ (half_pos hε),
    eventually_gt_atTop 0] with n hZn hbadn htime hn t ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hwt : ∀ G : SimpleGraph (Fin n), nswWeight p G = wt p G := by
    intro G
    unfold nswWeight wt
    simp only [degree_eq_deg]
  set Z : ℝ := ∑ G : SimpleGraph (Fin n), wt p G with hZdef
  have hZ0 : 0 < Z := hz₀.trans_le hZn
  have hlaw : ∀ G, nswLaw p n G = wt p G / Z := by
    intro G
    unfold nswLaw
    rw [hwt, hZdef]
    simp only [hwt]
  set good : Finset (SimpleGraph (Fin n)) :=
    univ.filter fun G => GoodGraph μ (p (2 * K) / 2) β a (gam μ a) (2 * K) D G with hgood
  have h1 : 1 - ε / 2 ≤ ∑ G ∈ good, wt p G / Z := by
    have h2 := hbadn (univ.filter fun G => ¬ GoodGraph μ (p (2 * K) / 2) β a (gam μ a) (2 * K) D G)
      fun G hG => (mem_filter.1 hG).2
    have h3 := sum_filter_add_sum_filter_not (univ : Finset (SimpleGraph (Fin n)))
      (fun G => GoodGraph μ (p (2 * K) / 2) β a (gam μ a) (2 * K) D G) (fun G => wt p G)
    rw [← sum_div, le_div_iff₀ hZ0]
    have h4 : ε / 2 * z₀ ≤ ε / 2 * Z := mul_le_mul_of_nonneg_left hZn (by positivity)
    rw [← hZdef] at h3
    linarith
  have h2 : ∑ G ∈ good, wt p G / Z ≤ 1 := by
    rw [← sum_div, div_le_one hZ0]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ => wt_nonneg hp G
  have h3 : ∀ G ∈ good, wt p G / Z * (1 - ε / 2) ≤ nswLaw p n G * (ctmcInputMeasure (hQ n G)).real
      {ω | q * (n : ℝ) ≤ ((ctmcPath (contactRateMatrix G lam) univ ω t).card : ℝ)} := by
    intro G hG
    rw [hlaw]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (wt_nonneg hp G) hZ0.le)
    rw [prob_eq]
    have h4 := hsurv n hn G (mem_filter.1 hG).2 t t.2
    have h5 : C' * (1 + (t : ℝ) * n) * Real.exp (-(θ * n)) ≤
        C' * (1 + Real.exp ((n : ℝ) ^ (1 - δ)) * n) * Real.exp (-(θ * n)) := by gcongr
    linarith
  unfold annealedProb
  have h4 : ∑ G ∈ good, nswLaw p n G * (ctmcInputMeasure (hQ n G)).real
      {ω | q * (n : ℝ) ≤ ((ctmcPath (contactRateMatrix G lam) univ ω t).card : ℝ)} ≤
      ∑ G : SimpleGraph (Fin n), nswLaw p n G * (ctmcInputMeasure (hQ n G)).real
      {ω | q * (n : ℝ) ≤ ((ctmcPath (contactRateMatrix G lam) univ ω t).card : ℝ)} :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G _ _ => by
      rw [hlaw]
      exact mul_nonneg (div_nonneg (wt_nonneg hp G) hZ0.le) measureReal_nonneg
  refine le_trans ?_ ((sum_le_sum h3).trans h4)
  rw [← sum_mul]
  have h5 : 0 ≤ ε / 2 * (1 - ∑ G ∈ good, wt p G / Z) := mul_nonneg (by positivity) (by linarith)
  linarith

end Assembly

end

end WantedExt.Biology.Epidemiology.PowerLawContactProcessWanted
