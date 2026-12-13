/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.HalfMassHittingTimeMixing
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric mixtures for the time to hit a set

Start a finite irreducible reversible chain from stationarity conditioned outside a
nonempty proper set $A$, and run until its first visit to $A$. If every state holds
with probability at least one half, the hitting-time law is a mixture of geometric
laws. Its tail is log-convex and all its alternating finite differences are nonnegative.
Starting instead just after a stationary exit from $A$ tilts each mixture weight by the
corresponding one-step hitting hazard; the wait is stochastically no larger, allowing equality.

Conjugating the killed transition matrix by the square roots of the stationary
weights makes it symmetric. Expanding the survival probability in its orthonormal
eigenbasis gives squared projection coefficients. Laziness controls the lower
spectral edge, and the absorbing-boundary maximum principle rules out eigenvalue one.
The exit identity and the mean from a stationary exit use only conservation of
stationary flow and almost-sure hitting. They do not require reversibility or laziness.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs* (2002, recompiled 2014), §3.5, pp. 77–79, and Proposition 3.21 with Remark
(a), pp. 83–85. Their proposition concerns continuous time; the remark gives the
discrete-time exit mean. The lazy discrete-time spectral mixture and difference
arguments below are derived here.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory Matrix Filter
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.HalfMassHittingTimeMixingAIMConvexGeometryProblem28Wanted (killedOn)
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)
open scoped ENNReal Matrix Topology
namespace MathlibExt.Probability.HittingMixture
variable {n : ℕ}
local notation "V" => Fin (n + 1)
local notation "Ω" => ℕ → Fin (n + 1)
private abbrev paths (P : StochasticMatrix n) (x : V) :=
  markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
private abbrev hit (A : Finset V) := hittingAfter (fun k (z : Ω) ↦ z k) (A : Set V) 0
private def indicator (A : Finset V) (x : V) : ℝ := if x ∈ A then 0 else 1
/-- **Transition matrix killed on the target.** Zero rows and columns in $A$, and
leave the outside-to-outside block unchanged. The result is substochastic.

Source: killed-matrix construction for the discrete analogue of Aldous–Fill,
[§3.5.3, Proposition 3.21](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
public abbrev killed (P : StochasticMatrix n) (A : Finset V) : Matrix V V ℝ :=
  killedOn (Matrix.of P.prob) A
private def E (A : Finset V) (t : ℕ) := {z : Ω | (t : WithTop ℕ) < hit A z}
private lemma em (A : Finset V) (t : ℕ) : MeasurableSet (E A t) :=
  measurableSet_lt_hittingAfter_coord _ _
private lemma memE (A : Finset V) (t : ℕ) (z : Ω) : z ∈ E A t ↔ ∀ j ≤ t, z j ∉ A :=
  lt_hittingAfter_coord_iff _ _ _
private def q (P : StochasticMatrix n) (A : Finset V) (t : ℕ) (x : V) := (paths P x).real (E A t)
private lemma q_in (P : StochasticMatrix n) {A : Finset V} {x : V} (h : x ∈ A) (t : ℕ) :
    q P A t x = 0 := by
  rw [q, measureReal_def, measure_eq_zero_of_eval_zero P x
    (by intro z hz eq; exact (memE ..).mp hz 0 (Nat.zero_le _) (eq ▸ h))]; rfl
private lemma q_zero (P : StochasticMatrix n) (A : Finset V) (x : V) :
    q P A 0 x = indicator A x := by
  by_cases h : x ∈ A
  · simp [q_in P h, indicator, h]
  · rw [q, measureReal_def, measure_congr_of_eval_zero P x (F := Set.univ)
      (by intro z e; simp [memE, e, h])]; simp [indicator, h]
private lemma q_step (P : StochasticMatrix n) (A : Finset V) (t : ℕ) (x : V) :
    q P A (t + 1) x = ∑ y, killed P A x y * q P A t y := by
  by_cases h : x ∈ A
  · simp [q_in P h, killed, killedOn, h]
  · rw [q, measureReal_def, measure_congr_of_eval_zero P x (F := shiftPath 1 ⁻¹' E A t) (by
      intro z e; change z ∈ E A (t + 1) ↔ shiftPath 1 z ∈ E A t; rw [memE, memE]; constructor
      · intro f j hj; exact f (1 + j) (by omega)
      · intro f j hj; cases j with
        | zero => simpa [e] using h
        | succ j => simpa [Nat.add_comm, shiftPath] using f j (by omega)),
      measureReal_preimage_shiftPath_one P x (em ..)]
    apply sum_congr rfl; intro j _; change P.prob x j * q P A t j = _
    by_cases hj : j ∈ A <;> simp [killed, killedOn, h, hj, q_in P]

/-- **Mass outside the target.** The supplied distribution assigns this mass to $A^c$.
For a stationary distribution of positive outside mass it normalizes the conditioned start.

Source: Aldous–Fill,
[§3.5.3, (3.63), p. 83](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
@[expose] public def outsideMass (π : StochasticMatrix.Distribution n) (A : Finset V) :=
  ∑ i ∈ Aᶜ, π.val i

/-- **One-step exit flux.** Under the supplied initial distribution, this is the mass of
transitions from the target to its complement. It is stationary flow when the distribution
is stationary.

Source: discrete-time convention of Aldous–Fill,
[§3.5.3, (3.65)–(3.66)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
@[expose] public def flux (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) := ∑ j ∈ Aᶜ, ∑ i ∈ A, π.val i * P.prob i j

/-- **Walk from a distribution conditioned outside the target.** With positive mass on
$A^c$, the start is the supplied distribution conditioned on $A^c$; with zero outside mass
the formula gives the zero measure. The equilibrium interpretation requires stationarity.

Source: Aldous–Fill,
[§3.5.3, (3.63), p. 83](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
@[expose] public def outsideLaw (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) :=
  ∑ i ∈ Aᶜ, ENNReal.ofReal (π.val i / outsideMass π A) •
    markovChainMeasure (finiteChainKernel P) (Measure.dirac i)

/-- **Walk after a one-step exit.** For positive exit flux, start at the destination of
an $A$-to-$A^c$ transition conditional on that exit, using the supplied distribution at the
previous step. This is a stationary exit when that distribution is stationary; with zero
flux the formula gives the zero measure.

Source: Aldous–Fill,
[§3.5.3, (3.65), Remark (a)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
@[expose] public def exitLaw (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) :=
  ∑ j ∈ Aᶜ, ENNReal.ofReal ((∑ i ∈ A, π.val i * P.prob i j) / flux P π A) •
    markovChainMeasure (finiteChainKernel P) (Measure.dirac j)

/-- **Mass of paths surviving through step $t$.** This is the real-valued measure of
paths avoiding $A$ at times $0$ through $t$, hence a survival probability for a probability
measure. Time zero counts; the hitting time is infinite on a path that never hits.

Source: Aldous–Fill,
[§3.5.3, Proposition 3.21](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83),
adapted to discrete time. -/
@[expose] public def tail (μ : Measure Ω) (A : Finset V) (t : ℕ) := μ.real {z |
    (t : WithTop ℕ) < hittingAfter (fun k (w : Ω) ↦ w k) (A : Set V) 0 z}

private lemma outside_nonneg (π : StochasticMatrix.Distribution n) (A : Finset V) :
    0 ≤ outsideMass π A := sum_nonneg (fun i _ ↦ π.nonneg i)
private lemma out_pos (π : StochasticMatrix.Distribution n) (hp : ∀ i, 0 < π.val i) {A : Finset V}
    (hc : Aᶜ.Nonempty) : 0 < outsideMass π A := by
  obtain ⟨i, hi⟩ := hc; exact (hp i).trans_le (single_le_sum (fun j _ ↦ π.nonneg j) hi)
private lemma flux_nn (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) : 0 ≤ flux P π A := sum_nonneg (fun _ _ ↦
    sum_nonneg (fun i _ ↦ mul_nonneg (π.nonneg i) (P.nonneg ..)))
private lemma mix (P : StochasticMatrix n) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (C A : Finset V)
    (t : ℕ) :
    tail (∑ i ∈ C, ENNReal.ofReal (w i) • paths P i) A t = ∑ i ∈ C, w i * q P A t i := by
  change (∑ i ∈ C, ENNReal.ofReal (w i) • paths P i).real (E A t) = _
  rw [measureReal_def, _root_.sum_apply, ENNReal.toReal_sum (fun i _ ↦ ?_)]; swap
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (paths P i) _)
  apply sum_congr rfl; intro i _
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i), q, measureReal_def]
private lemma out_eq (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (A : Finset V)
    (t : ℕ) :
    tail (outsideLaw P π A) A t = (∑ i ∈ Aᶜ, π.val i * q P A t i) / outsideMass π A := by
  rw [outsideLaw, mix P _ (fun i ↦ div_nonneg (π.nonneg i) (outside_nonneg π A)), sum_div]
  apply sum_congr rfl; intro i _; ring
private lemma exit_eq (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (t : ℕ) :
    tail (exitLaw P π A) A t =
      (∑ j ∈ Aᶜ, (∑ i ∈ A, π.val i * P.prob i j) * q P A t j) / flux P π A := by
  rw [exitLaw, mix P _ (fun i ↦ div_nonneg
    (sum_nonneg (fun j _ ↦ mul_nonneg (π.nonneg j) (P.nonneg ..))) (flux_nn ..)), sum_div]
  apply sum_congr rfl; intro i _; ring
private lemma out0 (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (A : Finset V)
    (h : 0 < outsideMass π A) : tail (outsideLaw P π A) A 0 = 1 := by
  rw [out_eq]; simp only [q_zero, indicator]
  have eq : (∑ i ∈ Aᶜ, π.val i * (if i ∈ A then 0 else 1)) = outsideMass π A :=
    sum_congr rfl (fun i hi ↦ by simp [mem_compl.mp hi])
  rw [eq, div_self h.ne']
private lemma exit0 (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (A : Finset V)
    (h : 0 < flux P π A) : tail (exitLaw P π A) A 0 = 1 := by
  rw [exit_eq]; simp only [q_zero, indicator]
  have eq : (∑ j ∈ Aᶜ, (∑ i ∈ A, π.val i * P.prob i j) *
      (if j ∈ A then 0 else 1)) = flux P π A :=
    sum_congr rfl (fun j hj ↦ by simp [mem_compl.mp hj])
  rw [eq, div_self h.ne']

private def root (π : StochasticMatrix.Distribution n) (x : V) := Real.sqrt (π.val x)
private def B (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (A : Finset V) :
    Matrix V V ℝ := fun i j ↦ root π i * killed P A i j / root π j
private lemma herm (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (A : Finset V)
    (hp : ∀ i, 0 < π.val i) (bal : P.DetailedBalance π) : (B P π A).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j
  have w (i) : root π i ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
  have sq (i) : root π i ^ 2 = π.val i := Real.sq_sqrt (π.nonneg i)
  change root π j * killed P A j i / root π i = root π i * killed P A i j / root π j
  by_cases h : i ∈ A ∨ j ∈ A
  · simp [killed, killedOn, h, or_comm.mp h]
  · simp only [killed, killedOn, Matrix.killedOn_apply, Matrix.of_apply, ite_eq_right h,
      ite_eq_right (mt Or.symm h)]
    field_simp [w]
    nlinarith only [bal i j, congrArg (· * P.prob i j) (sq i), congrArg (· * P.prob j i) (sq j)]
private def scale (π : StochasticMatrix.Distribution n) (f : V → ℝ) := fun i ↦ root π i * f i
private lemma scaled_mul (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (hp : ∀ i, 0 < π.val i) (f : V → ℝ) :
    B P π A *ᵥ scale π f = scale π (killed P A *ᵥ f) := by
  ext i; change (∑ j, root π i * killed P A i j / root π j * (root π j * f j)) =
    root π i * ∑ j, killed P A i j * f j
  rw [mul_sum]; apply sum_congr rfl; intro j _
  field_simp [show root π j ≠ 0 from (Real.sqrt_pos.mpr (hp j)).ne']

-- Gershgorin at a largest coordinate of an eigenfunction. Outside the target,
-- subtracting the identity after doubling the killed row leaves nonnegative entries
-- with row sum at most one. This is where holding with probability 1/2 matters.
private lemma eig_bounds (P : StochasticMatrix n) {A : Finset V} (ha : A.Nonempty)
    (irr : P.IsIrreducible) (hold : ∀ i, 1 / 2 ≤ P.prob i i) {r : ℝ} {f : V → ℝ} (nf : f ≠ 0)
    (ef : killed P A *ᵥ f = r • f) : 0 ≤ r ∧ r < 1 := by
  classical
  obtain ⟨i, _, maxi⟩ := exists_max_image univ (fun j ↦ |f j|) univ_nonempty
  have mx (j) : |f j| ≤ |f i| := maxi j (mem_univ j)
  have pos : 0 < |f i| := by
    by_contra! h; apply nf; funext j; exact abs_nonpos_iff.mp ((mx j).trans h)
  have row (j) : (∑ k, killed P A j k * f k) = r * f j := congrFun ef j
  by_cases zr : r = 0
  · simp [zr]
  have van (j) (hj : j ∈ A) : f j = 0 := by
    have e := row j; simp [killed, killedOn, hj] at e; exact e.resolve_left zr
  have oi : i ∉ A := by intro ai; simp [van i ai] at pos
  let g (j : V) := if j ∈ A then 0 else 2 * P.prob i j - (if i = j then 1 else 0)
  have ng (j) : 0 ≤ g j := by
    by_cases a : j ∈ A <;> by_cases eq : i = j <;> simp [g, a, eq, P.nonneg]
    linarith only [hold j]
  have sumg : ∑ j, g j ≤ 1 := calc
    _ ≤ ∑ j, (2 * P.prob i j - (if i = j then 1 else 0)) := by
      apply sum_le_sum; intro j _
      by_cases h : j ∈ A <;> by_cases eq : i = j <;> simp [g, h, eq, P.nonneg]
      linarith only [hold j]
    _ = 1 := by rw [sum_sub_distrib, ← mul_sum, P.row_sum]; norm_num
  have ev : (2 * r - 1) * f i = ∑ j, g j * f j := by
    have k (j) : g j * f j = 2 * (killed P A i j * f j) - (if i = j then f j else 0) := by
      by_cases a : j ∈ A <;> by_cases eq : i = j <;> simp_all [g, killed, killedOn] <;> ring
    simp_rw [k]; rw [sum_sub_distrib, ← mul_sum, row]; simp; ring
  have bound : |2 * r - 1| * |f i| ≤ 1 * |f i| := calc
    _ = |∑ j, g j * f j| := by rw [← abs_mul, ev]
    _ ≤ ∑ j, |g j * f j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, g j * |f i| := by
      apply sum_le_sum; intro j _; rw [abs_mul, abs_of_nonneg (ng j)]
      exact mul_le_mul_of_nonneg_left (mx j) (ng j)
    _ ≤ _ := by rw [← sum_mul]; gcongr
  have lr := abs_le.mp ((mul_le_mul_iff_left₀ pos).mp bound)
  refine ⟨by linarith only [lr.1], lt_of_le_of_ne (by linarith only [lr.2]) ?_⟩
  intro one; obtain ⟨a, ma⟩ := ha; apply nf; funext j
  apply Matrix.eq_of_harmonic (P := P.toMatrix)
    (Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩)
    (B := (A : Set V)) (fun k _ ↦ by
      obtain ⟨t, _, p⟩ := irr k a
      exact ⟨t, a, ma, by rwa [← P.matPow_eq_pow]⟩)
    (f := f) (g := 0) _ (by simp) (fun k hk ↦ van k hk) j
  intro k out; change k ∉ A at out; have e := row k; rw [one, one_mul] at e; rw [← e]
  apply sum_congr rfl; intro l _
  by_cases hl : l ∈ A <;> simp [killed, killedOn, out, hl, van l, StochasticMatrix.toMatrix]

private lemma spectral (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (hp : ∀ x, 0 < π.val x) (bal : P.DetailedBalance π) :
    let H := herm P π A hp bal
    ∃ a : V → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ t, tail (outsideLaw P π A) A t = ∑ j, a j * (H.eigenvalues j) ^ t := by
  intro H
  let b := H.eigenvectorBasis
  let v (t : ℕ) : EuclideanSpace ℝ V := WithLp.toLp 2 (scale π (q P A t))
  let c (t : ℕ) (j : V) := inner ℝ (b j) (v t)
  have ip (a z : EuclideanSpace ℝ V) : inner ℝ a z = (⇑a) ⬝ᵥ (⇑z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have step (t : ℕ) : ⇑(v (t + 1)) = B P π A *ᵥ ⇑(v t) := by
    change scale π (q P A (t + 1)) = B P π A *ᵥ scale π (q P A t)
    rw [scaled_mul P π A hp]; exact congrArg (scale π) (funext (q_step P A t))
  have coeff (t : ℕ) (j : V) : c t j = (H.eigenvalues j) ^ t * c 0 j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have sym (f g : V → ℝ) : f ⬝ᵥ (B P π A *ᵥ g) = g ⬝ᵥ (B P π A *ᵥ f) := by
        simpa using H.star_dotProduct_mulVec_comm f g
      change inner ℝ (b j) (v (t + 1)) = _
      rw [ip, step, sym, H.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (⇑(v t)), ← ip]
      change H.eigenvalues j * c t j = _
      rw [ih, pow_succ]; ring
  have norm (t : ℕ) : inner ℝ (v 0) (v t) = ∑ i ∈ Aᶜ, π.val i * q P A t i := by
    rw [ip]; change (∑ i, (root π i * q P A 0 i) * (root π i * q P A t i)) = _
    rw [← sum_add_sum_compl A (fun i ↦ (root π i * q P A 0 i) * (root π i * q P A t i)),
      sum_eq_zero (s := A) (fun i hi ↦ by simp [q_in P hi]), zero_add]
    apply sum_congr rfl; intro i hi
    rw [q_zero]
    simp [indicator, mem_compl.mp hi, root, ← mul_assoc, Real.mul_self_sqrt (π.nonneg _)]
  refine ⟨fun j ↦ (c 0 j) ^ 2 / outsideMass π A,
    fun _ ↦ div_nonneg (sq_nonneg _) (outside_nonneg ..), ?_⟩
  intro t; rw [out_eq, ← norm, ← b.sum_inner_mul_inner (v 0) (v t), sum_div]
  apply sum_congr rfl; intro j _
  rw [real_inner_comm (b j) (v 0)]; change c 0 j * c t j / _ = _; rw [coeff t j]; ring

/-- **Geometric mixture for hitting a set.** For a half-lazy irreducible reversible
walk, sample the start from stationarity conditioned outside a nonempty proper target.
The actual survival through every integer step is a finite mixture of geometric tails:
the weights are nonnegative and sum to one, and each base is in $[0,1)$. The killed walk
need not be irreducible.

Source: discrete-time result derived here from the killed symmetric matrix. Compare
Aldous–Fill, [§3.5, pp. 77–79](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=77) and
[Proposition 3.21, pp. 83–85](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83),
which gives a continuous-time exponential mixture. -/
public theorem geometric_mixture (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) :
    ∃ a rate : V → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = 1 ∧
      (∀ j, 0 ≤ rate j ∧ rate j < 1) ∧
      ∀ t, tail (outsideLaw P π A) A t = ∑ j, a j * (rate j) ^ t := by
  have hp := P.distribution_pos_of_irreducible_detailedBalance π irr bal
  let H := herm P π A hp bal; obtain ⟨a, nn, repr⟩ := spectral P π A hp bal
  refine ⟨a, H.eigenvalues, nn, ?_, ?_, repr⟩
  · have e := repr 0; rw [out0 P π A (out_pos π hp hc)] at e; simpa using e.symm
  · intro j
    let b : V → ℝ := ⇑(H.eigenvectorBasis j); let f (i : V) := b i / root π i
    have inv : scale π f = b := by
      ext i; dsimp [scale, f]
      field_simp [show root π i ≠ 0 from (Real.sqrt_pos.mpr (hp i)).ne']
    have nf : f ≠ 0 := by
      intro z
      have : H.eigenvectorBasis j = 0 := by
        apply PiLp.ext; intro i; change b i = 0; rw [← inv, z]; simp [scale]
      exact H.eigenvectorBasis.orthonormal.ne_zero j this
    apply eig_bounds P ha irr hold nf
    have eq := H.mulVec_eigenvectorBasis j
    change B P π A *ᵥ b = H.eigenvalues j • b at eq
    rw [← inv, scaled_mul P π A hp] at eq
    funext i; have ei := congrFun eq i
    change root π i * _ = H.eigenvalues j * (root π i * f i) at ei
    apply mul_left_cancel₀ (show root π i ≠ 0 from (Real.sqrt_pos.mpr (hp i)).ne')
    change root π i * ((killed P A *ᵥ f) i) = root π i * (H.eigenvalues j * f i)
    linarith only [ei]

private lemma row_out (P : StochasticMatrix n) (A : Finset V) (t : ℕ) {i : V} (hi : i ∈ Aᶜ) :
    q P A (t + 1) i = ∑ j ∈ Aᶜ, P.prob i j * q P A t j := by
  rw [q_step, ← sum_add_sum_compl A (fun j ↦ killed P A i j * q P A t j),
    sum_eq_zero (s := A) (fun j hj ↦ by simp [killed, killedOn, hj]), zero_add]
  apply sum_congr rfl; intro j hj; simp [killed, killedOn, mem_compl.mp hi, mem_compl.mp hj]
private lemma balance_step (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (stat : P.IsStationary π) (t : ℕ) :
    (∑ j ∈ Aᶜ, π.val j * q P A t j) - (∑ i ∈ Aᶜ, π.val i * q P A (t + 1) i) =
      ∑ j ∈ Aᶜ, (∑ i ∈ A, π.val i * P.prob i j) * q P A t j := by
  have lift (i : V) (hi : i ∈ Aᶜ) : π.val i * q P A (t + 1) i=
      ∑ j ∈ Aᶜ, π.val i * P.prob i j * q P A t j := by
    rw [row_out P A t hi, mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [sum_congr rfl lift, sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl; intro j _
  rw [← sum_mul, ← sub_mul, ← stat j, ← sum_add_sum_compl A (fun i ↦ π.val i * P.prob i j)]; ring
private lemma summ (P : StochasticMatrix n) (A : Finset V) (ha : A.Nonempty)
    (irr : P.IsIrreducible) (i : V) : Summable (fun t ↦ q P A t i) := by
  obtain ⟨a, ma⟩ := ha
  have positive (j : V) : 0 < (paths P j) {z | hit A z < ⊤} := by
    obtain ⟨k, _, pos⟩ := irr j a; rw [← measureReal_eval_eq_matPow] at pos
    apply lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp pos).1
    apply measure_mono; intro z hz
    exact (hittingAfter_coord_lt_top_iff ..).mpr ⟨k, by change z k = a at hz; simpa [hz] using ma⟩
  obtain ⟨_, _, _, _, _, _, fin⟩ := exists_measure_lt_hittingAfter_le_pow P (A : Set V)
    (fun x _ ↦ positive x)
  have e := lintegral_enat_eq_tsum (paths P i) (T := hit A)
    (measurableSet_lt_hittingAfter_coord (A : Set V))
  change (∫⁻ z, ENat.toENNReal (hit A z) ∂paths P i) = ∑' t, (paths P i) (E A t) at e
  exact ENNReal.summable_toReal (e ▸ (fin i).ne)
private lemma outside_tends (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (irr : P.IsIrreducible) :
    Tendsto (tail (outsideLaw P π A) A) atTop (𝓝 0) := by
  have e := tendsto_finsetSum Aᶜ
    (fun i _ ↦ (summ P A ha irr i).tendsto_atTop_zero.const_mul (π.val i))
  simpa [funext (out_eq P π A), div_eq_mul_inv] using e.mul_const (outsideMass π A)⁻¹
private lemma flow_pos (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (irr : P.IsIrreducible) (stat : P.IsStationary π)
    (h : 0 < outsideMass π A) : 0 < flux P π A := by
  by_contra! no; have z : flux P π A = 0 := le_antisymm no (flux_nn ..)
  have each (j) (hj : j ∈ Aᶜ) : (∑ i ∈ A, π.val i * P.prob i j) = 0 :=
    (sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sum_nonneg (fun i _ ↦ mul_nonneg (π.nonneg i) (P.nonneg ..)))).mp z j hj
  have same (t : ℕ) : tail (outsideLaw P π A) A t = 1 := by
    induction t with
    | zero => exact out0 P π A h
    | succ t ih =>
      have e := balance_step P π A stat t
      rw [sum_eq_zero (f := fun j ↦ (∑ i ∈ A, π.val i * P.prob i j) * q P A t j)
        (fun j hj ↦ by rw [each j hj, zero_mul]), sub_eq_zero] at e
      rwa [out_eq, ← e, ← out_eq]
  have lim := outside_tends P π A ha irr; rw [funext same] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)
private lemma laws_prob {P : StochasticMatrix n} {π : StochasticMatrix.Distribution n}
    {A : Finset V} (h : 0 < outsideMass π A) (f : 0 < flux P π A) :
    IsProbabilityMeasure (outsideLaw P π A) ∧ IsProbabilityMeasure (exitLaw P π A) := by
  constructor
  · constructor
    simp [outsideLaw, ← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ div_nonneg (π.nonneg i) h.le), ← sum_div,
      show (∑ i ∈ Aᶜ, π.val i) / outsideMass π A = 1 from div_self h.ne']
  · constructor
    simp [exitLaw, ← ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ div_nonneg
        (sum_nonneg (fun i _ ↦ mul_nonneg (π.nonneg i) (P.nonneg ..))) f.le), ← sum_div,
      show (∑ j ∈ Aᶜ, ∑ i ∈ A, π.val i * P.prob i j) / flux P π A = 1 from div_self f.ne']

/-- **Stationary exit and residual survival.** In a finite irreducible chain with a
stationary law, take a nonempty target $A$ with positive stationary mass outside it. Let $S$
be the hitting tail from that outside equilibrium and $R$ the tail just after a stationary
exit. Both laws are normalized, $1-S(1)=Q(A,A^c)/\pi(A^c)>0$, and
$R(t)=(S(t)-S(t+1))/(1-S(1))$. Neither laziness nor detailed balance is required.

Source: discrete-time finite difference derived here from stationary one-step flow;
compare Aldous–Fill,
[Proposition 3.21(ii), (3.67)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
public theorem exit_identity (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (h : 0 < outsideMass π A) (irr : P.IsIrreducible)
    (stat : P.IsStationary π) :
    let S := tail (outsideLaw P π A) A; let R := tail (exitLaw P π A) A
    IsProbabilityMeasure (outsideLaw P π A) ∧ IsProbabilityMeasure (exitLaw P π A) ∧
      0 < flux P π A ∧ 1 - S 1 = flux P π A / outsideMass π A ∧
      ∀ t, R t = (S t - S (t + 1)) / (1 - S 1) := by
  intro S R; have f := flow_pos P π A ha irr stat h
  have eq (t) : S t - S (t + 1) = R t * (flux P π A / outsideMass π A) := by
    dsimp only [S, R]; rw [out_eq, out_eq, ← sub_div, balance_step P π A stat, exit_eq]
    field_simp [f.ne', h.ne']
  have e := eq 0
  change tail (outsideLaw P π A) A 0 - S 1 = tail (exitLaw P π A) A 0 *
    (flux P π A / outsideMass π A) at e
  rw [out0 _ _ _ h, exit0 _ _ _ f, one_mul] at e
  have norm := laws_prob h f
  refine ⟨norm.1, norm.2, f, e, ?_⟩; intro t; rw [e, eq, mul_div_cancel_right₀ _ (div_pos f h).ne']

/-- **Mean time from a stationary exit.** In a finite irreducible chain, let $A$ be
nonempty with positive stationary mass outside. Starting just after an exit from $A$ in
stationarity, the mean time back to $A$ is $\pi(A^c)/Q(A,A^c)$. This is finite without
laziness or reversibility.

Source: Aldous–Fill,
[(3.69), Remark (a), p. 84](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=84),
which states the discrete mean identity. -/
public theorem exit_mean (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (h : 0 < outsideMass π A) (irr : P.IsIrreducible)
    (stat : P.IsStationary π) :
    (∫⁻ z, ENat.toENNReal (hittingAfter (fun k (w : Ω) ↦ w k) (A : Set V) 0 z) ∂exitLaw P π A) =
      ENNReal.ofReal (outsideMass π A / flux P π A) := by
  let S := tail (outsideLaw P π A) A; let R := tail (exitLaw P π A) A
  obtain ⟨_, hp, f, e, formula⟩ := exit_identity P π A ha h irr stat; let := hp
  have eq (k : ℕ) : R k = (S k - S (k + 1)) * (outsideMass π A / flux P π A) := by
    dsimp only [R, S]; rw [formula, e, div_div_eq_mul_div]; ring
  have tel (t : ℕ) : ∑ k ∈ range t, R k = (S 0 - S t) * (outsideMass π A / flux P π A) := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih, eq]; ring
  have hs : HasSum R (outsideMass π A / flux P π A) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (f := R) (fun _ ↦ measureReal_nonneg) _).mpr
    have z := (tendsto_const_nhds (x := S 0)).sub (outside_tends P π A ha irr)
    rw [funext tel]
    simpa [S, out0 P π A h] using z.mul_const (outsideMass π A / flux P π A)
  rw [lintegral_enat_eq_tsum (exitLaw P π A) (measurableSet_lt_hittingAfter_coord _), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (f := R) (fun _ ↦ measureReal_nonneg) hs.summable]
  exact tsum_congr (fun _ ↦ (ofReal_measureReal (measure_ne_top _ _)).symm)

private lemma correlated (b f g : V → ℝ) (hb : ∀ i, 0 ≤ b i) (hg : ∀ i j,
    0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i, b i * f i) * (∑ i, b i * g i) ≤ (∑ i, b i) * (∑ i, b i * f i * g i) := by
  have z : 0 ≤ ∑ i, ∑ j, b i * b j * ((f i - f j) * (g i - g j)) :=
    sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦
      mul_nonneg (mul_nonneg (hb i) (hb j)) (hg i j)))
  have e (i j : V) : b i * b j * ((f i - f j) * (g i - g j)) =
      (b i * f i * g i) * b j - b i * f i * (b j * g j)
        - b i * g i * (b j * f j) + b i * (b j * f j * g j) := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at z
  nlinarith only [z]
private lemma moment_cov (a r : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (s t k : ℕ) :
    (∑ i, a i * r i ^ (k + s)) * (∑ i, a i * r i ^ (k + t)) ≤
      (∑ i, a i * r i ^ k) * (∑ i, a i * r i ^ (k + s + t)) := by
  have co (i j : V) : 0 ≤ (r i ^ s - r j ^ s) * (r i ^ t - r j ^ t) := by
    rcases le_total (r i) (r j) with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (hr i) l s))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hr i) l t))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hr j) l s))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hr j) l t))
  simpa only [pow_add, mul_assoc] using correlated
    (fun i ↦ a i * r i ^ k) (fun i ↦ r i ^ s) (fun i ↦ r i ^ t)
    (fun i ↦ mul_nonneg (ha i) (pow_nonneg (hr i) _)) co

/-- **Log-convex survival and aging.** For a finite irreducible reversible half-lazy
chain started in stationarity conditioned outside a nonempty proper target, its survival tail
satisfies $S(k+s)S(k+t)\le S(k)S(k+s+t)$. In particular the survival ratios increase
(or the hitting hazards decrease) wherever the ratios are defined, and surviving
$s+t$ steps is at least as likely as the product $S(s)S(t)$.

Source: discrete-time consequences derived here; compare Aldous–Fill,
[§3.5, Lemma 3.16, p. 78](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=78)
and the remark after Proposition 3.21. -/
public theorem survival_aging (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) (s t k : ℕ) :
    let S := tail (outsideLaw P π A) A
    S (k + s) * S (k + t) ≤ S k * S (k + s + t) := by
  obtain ⟨a, r, nn, _, hr, rep⟩ := geometric_mixture P π A ha hc irr bal hold
  dsimp only; simp only [rep]
  exact moment_cov a r nn (fun i ↦ (hr i).1) s t k


/-- **Nonincreasing hitting hazard.** Start a finite irreducible reversible half-lazy
chain in stationarity conditioned outside a nonempty proper target. After surviving $t$ steps,
the conditional probability of hitting on the next step is at least the probability after
surviving $t+1$ steps. All these conditioning events have positive probability.

Source: discrete-time derivation from the geometric mixture; compare Aldous–Fill,
[§3.5, Lemma 3.16, p. 78](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=78). -/
public theorem hazard_antitone (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) :
    let S := tail (outsideLaw P π A) A
    (∀ t, 0 < S t) ∧ Antitone (fun t : ℕ ↦ 1 - S (t + 1) / S t) := by
  intro S
  have hp := P.distribution_pos_of_irreducible_detailedBalance π irr bal
  have stay (i : V) (hi : i ∈ Aᶜ) (t : ℕ) : 0 < q P A t i := by
    induction t with
    | zero => simp [q_zero, indicator, mem_compl.mp hi]
    | succ t ih =>
      rw [row_out P A t hi]
      exact (mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hold i)) ih).trans_le
        (single_le_sum (fun j _ ↦ mul_nonneg (P.nonneg i j) measureReal_nonneg) hi)
  have pos (t : ℕ) : 0 < S t := by
    obtain ⟨i, hi⟩ := hc
    change 0 < tail (outsideLaw P π A) A t; rw [out_eq]
    exact div_pos
      ((mul_pos (hp i) (stay i hi t)).trans_le
        (single_le_sum (fun j _ ↦ mul_nonneg (π.nonneg j) measureReal_nonneg) hi))
      (out_pos π hp ⟨i, hi⟩)
  refine ⟨pos, antitone_nat_of_succ_le fun t ↦ ?_⟩
  apply sub_le_sub_left; apply (div_le_div_iff₀ (pos t) (pos (t + 1))).mpr
  have e := survival_aging P π A ha hc irr bal hold 1 1 t
  simpa only [mul_comm (S (t + 1 + 1)) (S t)] using e

/-- **Exit tails are no larger than outside-equilibrium tails.** For a finite
irreducible reversible half-lazy chain and a nonempty proper target, the time back to the
target just after a stationary exit is stochastically no larger than the time from
stationarity conditioned outside. Equality is allowed.

Source: discrete-time lazy-chain counterpart derived here; compare Aldous–Fill,
[Proposition 3.21(iii), (3.68)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
public theorem exit_le_outside (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) (t : ℕ) :
    tail (exitLaw P π A) A t ≤ tail (outsideLaw P π A) A t := by
  have b := out_pos π (P.distribution_pos_of_irreducible_detailedBalance π irr bal) hc
  obtain ⟨_, _, f, e, formula⟩ := exit_identity P π A ha b irr
    (P.detailedBalance_isStationary π bal)
  have age := survival_aging P π A ha hc irr bal hold t 1 0
  simp only [Nat.zero_add, out0 P π A b, one_mul] at age
  rw [formula]; apply (div_le_iff₀ (e ▸ div_pos f b)).mpr; linarith only [age]

/-- **One spectrum, two mixing laws.** For a finite irreducible reversible half-lazy
chain and a nonempty proper target, let $S$ be the survival tail from stationarity conditioned
outside. A stationary exit uses the same geometric bases and replaces each outside weight
$a_j$ by $a_j(1-r_j)/(1-S(1))$. The new weights sum to one.

Source: discrete-time calculation derived here; compare the continuous-time relation
in Aldous–Fill,
[Proposition 3.21(i)–(ii)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
public theorem exit_mixture (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) :
    let S := tail (outsideLaw P π A) A; let R := tail (exitLaw P π A) A
    ∃ a r : V → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, 0 ≤ r i ∧ r i < 1) ∧
      (∀ t, S t = ∑ i, a i * r i ^ t) ∧ (∑ i, a i * (1 - r i) / (1 - S 1)) = 1 ∧
        ∀ t, R t = ∑ i, (a i * (1 - r i) / (1 - S 1)) * r i ^ t := by
  intro S R; obtain ⟨a, r, nn, norm, hr, rep⟩ := geometric_mixture P π A ha hc irr bal hold
  have b := out_pos π (P.distribution_pos_of_irreducible_detailedBalance π irr bal) hc
  obtain ⟨_, _, flow, _, formula⟩ := exit_identity P π A ha b irr
    (P.detailedBalance_isStationary π bal)
  have mixR (t : ℕ) : R t = ∑ i, (a i * (1 - r i) / (1 - S 1)) * r i ^ t := by
    dsimp only [R]; rw [formula, rep t, rep (t + 1), ← sum_sub_distrib, sum_div]
    apply sum_congr rfl; intro i _; rw [pow_succ]; dsimp only [S]; ring
  refine ⟨a, r, nn, norm, hr, rep, ?_, mixR⟩
  have v := mixR 0
  change tail (exitLaw P π A) A 0 = _ at v
  rw [exit0 _ _ _ flow] at v; simpa using v.symm

/-- **Finite computation of the two path tails.** The survival vector at time $t$ is
$K^t\mathbf1_{A^c}$, where $K$ kills both rows and columns on the target. Averaging
with the outside and exit weights gives the real-valued path masses. Each is a probability
tail when its normalizing mass or flux is positive, and zero when its denominator vanishes.
Neither stationarity nor a spectral assumption is needed for the identities.

Source: first-step computation derived here; compare Aldous–Fill,
[§3.5.3, (3.63)–(3.66)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=83). -/
public theorem matrix_tails (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (t : ℕ) :
    let v := ((killed P A) ^ t) *ᵥ (fun i ↦ if i ∈ A then (0 : ℝ) else 1)
    tail (outsideLaw P π A) A t = (∑ i ∈ Aᶜ, π.val i * v i) / outsideMass π A ∧
    tail (exitLaw P π A) A t = (∑ j ∈ Aᶜ, (∑ i ∈ A, π.val i * P.prob i j) * v j) / flux P π A := by
  have h (k : ℕ) : q P A k = (killed P A) ^ k *ᵥ indicator A := by
    induction k with
    | zero => rw [pow_zero, one_mulVec]; exact funext (q_zero P A)
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ← ih]; exact funext (q_step P A k)
  exact ⟨(out_eq P π A t).trans (by rw [h]; rfl), (exit_eq P π A t).trans (by rw [h]; rfl)⟩

/-- **Mean from a geometric expansion of a hitting tail.** If a probability law has
survival tail $\sum_j a_j r_j^t$ for all $t\ge0$, with finitely many terms and
$0\le r_j<1$, its extended mean hitting time is the finite value $\sum_j a_j/(1-r_j)$.
The identity does not require the coefficients themselves to form a probability distribution.

Source: discrete geometric-series computation derived here, corresponding to integration
of exponential tails in Aldous–Fill,
[§3.5, p. 77](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=77). -/
public theorem mean_of_mixture {ι : Type*} [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Finset V) {a r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (rep : ∀ t, tail μ A t = ∑ i, a i * r i ^ t) :
    (∫⁻ z, ENat.toENNReal (hittingAfter (fun k (w : Ω) ↦ w k) (A : Set V) 0 z) ∂μ) =
      ENNReal.ofReal (∑ i, a i / (1 - r i)) := by
  have e (i : ι) : HasSum (fun t : ℕ ↦ a i * r i ^ t) (a i / (1 - r i)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (hr i).1 (hr i).2).mul_left (a i)
  have s := hasSum_sum (s := univ) (fun i _ ↦ e i)
  have m : HasSum (tail μ A) (∑ i, a i / (1 - r i)) := s.congr_fun rep
  rw [lintegral_enat_eq_tsum μ (measurableSet_lt_hittingAfter_coord _), ← m.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (f := tail μ A) (fun _ ↦ measureReal_nonneg) m.summable]
  exact tsum_congr (fun _ ↦ (ofReal_measureReal (measure_ne_top _ _)).symm)

/-- **Discrete complete monotonicity.** For a finite irreducible reversible half-lazy
chain started in stationarity conditioned outside a nonempty proper target, every iterate of
$f(t)\mapsto f(t)-f(t+1)$ applied to the survival tail is nonnegative at every time.

Source: lazy discrete-time counterpart derived here; compare Aldous–Fill,
[§3.5, (3.44)–(3.46), p. 77](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=77). -/
public theorem differences_nonneg (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (A : Finset V) (ha : A.Nonempty) (hc : Aᶜ.Nonempty) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) (hold : ∀ i, 1 / 2 ≤ P.prob i i) (t k : ℕ) :
    0 ≤ ((fun (f : ℕ → ℝ) (j : ℕ) ↦ f j - f (j + 1))^[k] (tail (outsideLaw P π A) A)) t := by
  obtain ⟨a, r, nn, _, hr, rep⟩ := geometric_mixture P π A ha hc irr bal hold
  let D (f : ℕ → ℝ) j := f j - f (j + 1)
  have e (k t : ℕ) : (D^[k] (tail (outsideLaw P π A) A)) t =
      ∑ j, a j * (1 - r j) ^ k * r j ^ t := by
    induction k generalizing t with
    | zero => simpa using rep t
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (D^[k] _ t) - (D^[k] _ (t + 1)) = _
      rw [ih, ih, ← sum_sub_distrib]
      apply sum_congr rfl; intro i _; rw [pow_succ, pow_succ]; ring
  change 0 ≤ (D^[k] _ t); rw [e]
  exact sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (nn i) (pow_nonneg (sub_nonneg.mpr (hr i).2.le) _))
      (pow_nonneg (hr i).1 _)

end MathlibExt.Probability.HittingMixture
