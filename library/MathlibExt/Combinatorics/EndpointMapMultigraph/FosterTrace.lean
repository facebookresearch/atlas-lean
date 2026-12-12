/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.CommuteTime
import all MathlibExt.Combinatorics.EndpointMapMultigraph.CommuteTime
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.Probability.MarkovChain.AbelResolvent
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher Foster identities for finite electrical networks

The walk matrices are indexed by starting vertex in the row and ending vertex in the column.
The degree weight is not normalized to a probability: each undirected edge contributes twice.
Each trace sums return probabilities of the conductance walk, not unweighted walk counts.
We use the first-step system and the commute-time identity, not a Laplacian pseudoinverse.
-/

namespace EndpointMapMultigraph.Foster

open Matrix Finset
variable {V E : Type*} [DecidableEq V] [Fintype E] (a b : E → V) (w : E → ℝ)

/-- **Total conductance between two vertices.** Sum the conductances of the edges joining
the pair, in either orientation. Parallel edges contribute separately. A loop would count
twice on the diagonal; the electrical sum rules below concern loopless networks.

Source: Cinkir, [§§3–4, pp. 3, 5](https://arxiv.org/pdf/0907.3770v2#page=5), defines the edge
and vertex conductances on a weighted simple graph. Here parallel conductances are added on the
original vertex set. -/
@[expose] public noncomputable def between (x y : V) : ℝ :=
  ∑ e, ((if a e = x ∧ b e = y then w e else 0) + if b e = x ∧ a e = y then w e else 0)

local notation "deg" => weightedDegree a b w
private lemma symmetry (x y : V) : between a b w x y = between a b w y x := by
  unfold between; apply sum_congr rfl; intro e _; simp only [and_comm, add_comm]
private lemma nonneg (hw : ∀ e, 0 ≤ w e) (x y : V) : 0 ≤ between a b w x y := by
  apply sum_nonneg; intro e _; split_ifs <;> linarith [hw e]

/-- **Transition matrix of the conductance walk.** Divide the conductance between $x$ and $y$
by the weighted degree of $x$. With nonnegative conductances and positive row degree this is a
transition probability. A zero-degree row is zero by convention; for signed weights the matrix
is defined but need not be stochastic.

Source: Cinkir, [§4, p. 5](https://arxiv.org/pdf/0907.3770v2#page=5), and Markowsky and
Palacios, [Appendix, p. 16](https://arxiv.org/pdf/1602.06002v4#page=16), for normalization by
vertex conductance. -/
@[expose] public noncomputable def transition : Matrix V V ℝ :=
  .of fun x y => between a b w x y / deg x

variable [Fintype V]
private lemma weighted_action (h : V → ℝ) (x : V) :
    (∑ y, between a b w x y * h y) = neighbourSum a b w h x := by
  unfold between neighbourSum; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro e _
  simp_rw [add_mul, sum_add_distrib]; by_cases u : a e = x <;> by_cases v : b e = x <;>
    simp [u, v, ite_mul, Finset.sum_ite_eq]
private lemma rowmass (x : V) : ∑ y, between a b w x y = deg x := by
  have eq := weighted_action a b w (fun _ => 1) x; simp only [mul_one] at eq
  rw [eq]; unfold neighbourSum weightedDegree; apply sum_congr rfl; intro e _
  split_ifs <;> ring

omit [Fintype V] in
private lemma positive [Nontrivial V] (hw : ∀ e, 0 < w e) (hc : (underlyingGraph a b).Connected)
    (x : V) : 0 < deg x := by
  obtain ⟨y, ne⟩ := exists_ne x
  exact EndpointMapMultigraph.weightedDegree_pos a b hw hc ne.symm

private lemma step_action (h : V → ℝ) (x : V) : ((transition a b w) *ᵥ h) x =
    neighbourSum a b w h x / deg x := by
  change (∑ y, (between a b w x y / deg x) * h y) = _
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, weighted_action]

private lemma intertwine {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (m : S → ℝ) (h : ∀ x y, m x * P x y = m y * P y x) :
    diagonal m * P = Pᵀ * diagonal m := by
  ext x y
  rw [diagonal_mul, mul_diagonal, transpose_apply, mul_comm (P y x)]
  exact h x y

/-- **Stochasticity and detailed balance of the electrical walk.** With positive
conductances on a connected graph of at least two vertices, the rows sum to one and
degree-weighted flow between any pair is symmetric, also after any number of steps.

Source: Markowsky and Palacios, [Appendix, pp.
15–16](https://arxiv.org/pdf/1602.06002v4#page=15), use reversibility at every order. This
balance calculation also allows loops, counted twice at their vertex; the electrical identities
below assume no loops. -/
public theorem reversible_powers [Nontrivial V] (hw : ∀ e, 0 < w e)
    (hc : (underlyingGraph a b).Connected) :
    transition a b w ∈ rowStochastic ℝ V ∧ ∀ k : ℕ, ∀ x y,
      deg x * (transition a b w ^ k) x y = deg y * (transition a b w ^ k) y x := by
  let P := transition a b w; let D := diagonal deg
  have pos := positive a b w hw hc
  have db (x y : V) : deg x * P x y = deg y * P y x := by
    change deg x * (between a b w x y / deg x) = deg y * (between a b w y x / deg y)
    rw [symmetry a b w x y]; field_simp [(pos x).ne', (pos y).ne']
  have inter : D * P = Pᵀ * D := intertwine P _ db
  constructor
  · apply mem_rowStochastic_iff_sum.mpr; constructor
    · intro x y; exact div_nonneg (nonneg a b w (fun e => (hw e).le) x y) (pos x).le
    · intro x; change ∑ y, between a b w x y / deg x = 1
      rw [← Finset.sum_div, rowmass, div_self (pos x).ne']
  · have power (k : ℕ) : D * P ^ k = Pᵀ ^ k * D := by
        exact SemiconjBy.pow_right inter k
    intro k x y; have h := congrFun (congrFun (power k) x) y
    rw [diagonal_mul, mul_diagonal, ← transpose_pow, transpose_apply, mul_comm ((P ^ k) y x)] at h
    exact h

section Trace
variable {S : Type*} [Fintype S] [DecidableEq S]
private abbrev ones : Matrix S S ℝ := Matrix.of fun _ _ => 1

-- First-step equations away from the target leave one unknown diagonal entry.
-- Stationarity determines it: the degree-weighted sum of each column difference vanishes.
private lemma first_step (P H : Matrix S S ℝ) (m : S → ℝ) (pos : ∀ i, 0 < m i)
    (station : ∀ j, ∑ i, m i * P i j = m j) (away : ∀ i j, i ≠ j → H i j = 1 + (P * H) i j) :
    P * H - H = diagonal (fun j => (∑ i, m i) / m j) - ones := by
  ext i j
  by_cases ne : i ≠ j
  · simp [diagonal_apply_ne _ ne, ones, away i j ne]
  replace ne := not_not.mp ne; subst j
  have sumP : (∑ j, m j * (P * H) j i) = ∑ j, m j * H j i := by
    simp only [Matrix.mul_apply, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [← station j]; conv_lhs => simp only [← mul_assoc, ← sum_mul]
  have zero : ∑ j, m j * ((P * H) j i - H j i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, sumP, sub_self]
  rw [← add_sum_erase _ _ (mem_univ i)] at zero
  have localSum : (∑ j ∈ univ.erase i, m j * ((P * H) j i - H j i)) = -∑ j ∈ univ.erase i, m j := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro j hj
    rw [away j i (ne_of_mem_erase hj)]; ring
  rw [localSum] at zero
  change (P * H) i i - H i i = _ - 1; rw [diagonal_apply_eq, ← add_sum_erase _ _ (mem_univ i)]
  field_simp [(pos i).ne']; linarith

private lemma multiply_residual (P H A : Matrix S S ℝ) (m : S → ℝ)
    (res : P * H - H = diagonal (fun j => (∑ i, m i) / m j) - ones) (x : S) :
    (A * P * H) x x - (A * H) x x = A x x * ((∑ i, m i) / m x) - ∑ y, A x y := by
  have h := congrArg (fun N : Matrix S S ℝ => (A * N) x x) res
  rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_apply,
    Matrix.sub_apply, mul_diagonal] at h
  have row : (A * (ones : Matrix S S ℝ)) x x = ∑ y, A x y := by simp [Matrix.mul_apply, ones]
  simpa only [row] using h

/-- **Palacios–Renom return-trace sum for hitting times.** Let $P$ be row-stochastic and
$m$ positive stationary masses of total $M$. Let $H$ vanish on the diagonal and solve the
hitting-time equations off it. At target $x$, the diagonal entry $(P^kH)_{xx}$ is $M/m_x$
times the sum of its return probabilities at times $0$ through $k-1$, minus $k$. Summing with
weights $m_x$ gives $M$ times the sum of the first $k$ traces minus $Mk$. This is the
unnormalized identity; dividing by positive $M$ gives the stationary average. No reversibility
is needed.

Source: Palacios and Renom (2010), via Markowsky and Palacios, [Theorem 3, (22), p.
15](https://arxiv.org/pdf/1602.06002v4#page=15), for the stationary average. The targetwise
equality follows here before summing the first-step equations. -/
public theorem hitting_trace (P H : Matrix S S ℝ) (m : S → ℝ) (pos : ∀ i, 0 < m i)
    (stoch : P ∈ rowStochastic ℝ S) (station : ∀ j, ∑ i, m i * P i j = m j)
    (diagH : ∀ x, H x x = 0) (away : ∀ x y, x ≠ y → H x y = 1 + (P * H) x y) (k : ℕ) :
    (∀ x, (P ^ k * H) x x = ((∑ y, m y) / m x) * ∑ t ∈ range k, (P ^ t) x x - k) ∧
    (∑ x, m x * (P ^ k * H) x x) = (∑ y, m y) * ((∑ t ∈ range k, (P ^ t).trace) - k) := by
  have res := first_step P H m pos station away
  have each (x : S) : (P ^ k * H) x x = ((∑ y, m y) / m x) * ∑ t ∈ range k, (P ^ t) x x - k := by
    induction k with
    | zero => simp [diagH]
    | succ k ih =>
      have h := multiply_residual P H (P ^ k) m res x
      rw [← pow_succ, sum_row_of_mem_rowStochastic ((rowStochastic ℝ S).pow_mem stoch k), ih] at h
      rw [sum_range_succ, Nat.cast_add_one]; linarith
  refine ⟨each, ?_⟩
  have cancel (x : S) : m x * ((∑ y, m y) / m x) = ∑ y, m y := by field_simp [(pos x).ne']
  simp only [each, mul_sub, ← mul_assoc, cancel, sum_sub_distrib, ← mul_sum, ← sum_mul,
    Matrix.trace]
  rw [sum_comm]; rfl

end Trace

variable [DecidableEq E]

/-- **Degree-weighted resistance profile.** Sum the resistance over ordered endpoint pairs
with coefficient $d_x(P^k)_{xy}$. For nonnegative conductances and positive degrees, $(P^k)_{xy}$
is the probability of the endpoint $y$ given start $x$. The degree weights are not normalized
to sum to one; at one step each nonloop edge contributes in both orientations.

Source: Cinkir, [§4, Corollary 4.3, p. 7](https://arxiv.org/pdf/0907.3770v2#page=7), gives the
weighted identity and credits Bendito, Carmona, Encinas and Gesto, Proposition 2.3. His left
side is half the ordered sum here. Klein, [Theorem G, pp.
639–641](https://hrcak.srce.hr/file/188316#page=8), gives the all-orders rule for unit edge
resistances. -/
public noncomputable def profile (k : ℕ) : ℝ :=
  ∑ x, ∑ y, deg x * (transition a b w ^ k) x y * effectiveResistance a b w x y

variable [Nontrivial V] {w}
omit [DecidableEq E] in
private lemma stationary (hw : ∀ e, 0 < w e) (hc : (underlyingGraph a b).Connected) (j : V) :
    ∑ i, deg i * transition a b w i j = deg j := by
  obtain ⟨stoch, db⟩ := reversible_powers a b w hw hc
  have h (i : V) := db 1 i j
  simp only [pow_one] at h; simp_rw [h]; rw [← mul_sum, sum_row_of_mem_rowStochastic stoch, mul_one]

-- Contract any balanced endpoint kernel with the existing commute-time identity.
omit [Nontrivial V] in
private lemma pair_sum (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected)
    (H A : Matrix V V ℝ) (sol : ∀ j, IsHittingTimeSolution a b w hw hc j (fun x => H x j))
    (db : ∀ x y, deg x * A x y = deg y * A y x) :
    (∑ x, ∑ y, deg x * A x y * effectiveResistance a b w x y) * (∑ x, deg x) =
    2 * ∑ x, deg x * (A * H) x x := by
  have commute (x y) : effectiveResistance a b w x y * (∑ i, deg i) = H x y + H y x := by
    rw [mul_comm, sum_weightedDegree]
    exact (commute_time_identity a b hw hl hc (sol x) (sol y)).symm
  simp only [sum_mul, mul_assoc, commute, mul_add, sum_add_distrib]
  have flip : (∑ x, ∑ y, deg x * (A x y * H x y)) = ∑ x, ∑ y, deg x * (A x y * H y x) := by
    rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    rw [← mul_assoc, db y x, mul_assoc]
  rw [flip, two_mul]; simp [Matrix.mul_apply, mul_sum]

/-- **Higher Foster resistance sum rule.** For every $k\ge0$, on a connected loopless
finite multigraph with positive conductances and at least two vertices, the $k$-step
resistance profile is twice the sum of $\mathrm{tr}(P^t)-1$ for $0\le t<k$. The walk
may backtrack or revisit vertices. This is an identity of finite networks, not a limit
formula on infinite lattices.

Source: Cinkir, [§4, Corollary 4.3, p. 7](https://arxiv.org/pdf/0907.3770v2#page=7), gives the
weighted identity and credits Bendito, Carmona, Encinas and Gesto, Proposition 2.3. His left
side is half the ordered sum here. Klein, [Theorem G, pp.
639–641](https://hrcak.srce.hr/file/188316#page=8), gives the all-orders rule for unit edge
resistances. Markowsky and Palacios, [Theorem 1, (4), and Theorem 3,
(22)](https://arxiv.org/pdf/1602.06002v4#page=5), give the unit-resistance walk formula and the
stationary hitting-time sum, the latter credited to Palacios and Renom. Foster’s 1949 and 1961
formulas are the first and second orders. Tetali (1991, 1994) gave probabilistic first-order
arguments; Palacios (2004) treated the second and third orders. The electrical conversion uses
the commute-time identity of Chandra et al., as described in the [Appendix, pp.
15–16](https://arxiv.org/pdf/1602.06002v4#page=15). Order zero is the empty-sum case. -/
public theorem higher_foster (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected) (k : ℕ) :
    profile a b w k = 2 * ((∑ t ∈ range k, (transition a b w ^ t).trace) - k) := by
  classical
  choose h sol using exists_isHittingTimeSolution a b hw hl hc
  let H : Matrix V V ℝ := Matrix.of fun x y => h y x
  obtain ⟨stoch, db⟩ := reversible_powers a b w hw hc
  have away (x y : V) (ne : x ≠ y) : H x y = 1 + (transition a b w * H) x y := by
    exact (sol y).2 x ne |>.trans (by rw [← step_action a b w]; rfl)
  have hit := (hitting_trace _ H _ (positive a b w hw hc) stoch (stationary a b hw hc)
    (fun x => (sol x).1) away k).2
  have both := pair_sum a b hw hl hc H (transition a b w ^ k) sol (db k)
  change profile a b w k * _ = _ at both; rw [hit] at both
  have vol : 0 < ∑ x, deg x := sum_pos (fun i _ => positive a b w hw hc i) univ_nonempty
  apply mul_right_cancel₀ vol.ne'; linear_combination both

omit [DecidableEq E] in
private lemma local_data (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected) :
    ∃ H : Matrix V V ℝ, (∀ j, IsHittingTimeSolution a b w hw hc j (fun x => H x j)) ∧
      transition a b w * H - H = diagonal (fun j => (∑ x, deg x) / deg j) - ones := by
  choose h sol using exists_isHittingTimeSolution a b hw hl hc
  let H : Matrix V V ℝ := Matrix.of fun x y => h y x
  refine ⟨H, sol, first_step _ _ _ (positive a b w hw hc) (stationary a b hw hc) ?_⟩
  intro x y ne; exact (sol y).2 x ne |>.trans (by rw [← step_action a b w]; rfl)

private lemma balance_inverse {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (m : S → ℝ) (db : ∀ x y, m x * P x y = m y * P y x) (z : ℝ) (unit : IsUnit (1 - z • P).det) :
    ∀ x y, m x * (1 - z • P)⁻¹ x y = m y * (1 - z • P)⁻¹ y x := by
  let D := diagonal m; let M := 1 - z • P
  have step : D * P = Pᵀ * D := intertwine P _ db
  have inter : D * M = Mᵀ * D := by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, transpose_sub, transpose_one,
      transpose_smul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, step]
  have inv : D * M⁻¹ = Mᵀ⁻¹ * D := by
    simpa [SemiconjBy, M] using (Matrix.SemiconjBy.zpow_right unit (isUnit_det_transpose M unit)
      (show SemiconjBy D M Mᵀ from inter) (-1 : ℤ))
  intro x y; have eq := congrFun (congrFun inv x) y
  rw [diagonal_mul, mul_diagonal, ← transpose_nonsing_inv, transpose_apply,
    mul_comm (M⁻¹ y x)] at eq
  exact eq

/-- **Geometrically discounted Foster identity.** On a finite connected loopless network with
positive conductances and at least two vertices, for $0\le z<1$ let $F=(I-zP)^{-1}$. The
degree-weighted sum of effective resistances against the stochastic kernel $(1-z)F$ is
$2z(\operatorname{tr} F-1/(1-z))$. At $z=0$ both sides vanish. No infinite network, aperiodicity,
or simulation of a stopped walk is assumed.

Source: Cinkir, [§4, Corollary 4.3, p. 7](https://arxiv.org/pdf/0907.3770v2#page=7), gives the
weighted identity and credits Bendito, Carmona, Encinas and Gesto, Proposition 2.3. His left
side is half the ordered sum here. Markowsky and Palacios, [Theorem 1, (4), and Theorem 3,
(22)](https://arxiv.org/pdf/1602.06002v4#page=5), give the unit-resistance walk formula and the
stationary hitting-time sum, the latter credited to Palacios and Renom. The resolvent formula is
the geometric discounting of the fixed-order rules, not a new fixed-order sum rule. -/
public theorem discounted_foster (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected) {z : ℝ} (lo : 0 ≤ z) (hi : z < 1) :
    let F := (1 - z • transition a b w)⁻¹
    (∑ x, ∑ y, deg x * ((1 - z) * F x y) * effectiveResistance a b w x y) =
      2 * z * (F.trace - 1 / (1 - z)) := by
  classical
  intro F; let P := transition a b w; let M := 1 - z • P; let A := (1 - z) • F
  let vol := ∑ i, deg i
  have pos := positive a b w hw hc
  have volpos : 0 < vol := sum_pos (fun i _ => pos i) univ_nonempty
  obtain ⟨sto, rev⟩ := reversible_powers a b w hw hc
  have unit : IsUnit M.det := (isUnit_iff_isUnit_det M).mp
    (isUnit_one_sub_smul_of_mem_rowStochastic sto (by simpa [abs_of_nonneg lo] using hi))
  have stochastic : A ∈ rowStochastic ℝ V := by
    have h := MathlibExt.Probability.AbelResolvent.smul_inv_one_sub_smul_mem_rowStochastic sto
      (u := 1 - z) (by linarith) (by linarith); simpa [A, F] using h
  have balance := balance_inverse P (weightedDegree a b w)
    (by simpa only [pow_one] using rev 1) z unit
  obtain ⟨H, sol, res⟩ := local_data a b hw hl hc
  have recv : F - z • (F * P) = 1 := by
    have h := nonsing_inv_mul M unit
    simpa only [M, Matrix.mul_sub, mul_one, Matrix.mul_smul] using h
  have fix : A - 1 = z • (F * P - F) := by
    rw [← recv]; dsimp only [A]; simp only [sub_smul, one_smul, smul_sub]; abel
  have localhit (x : V) : (A * H) x x = z * (F x x * (vol / deg x) - 1 / (1 - z)) := by
    have h : (A * H - H) x x = (z • (F * P * H - F * H)) x x := by
      have eq : A * H - H = z • (F * P * H - F * H) := calc
        _ = (A - 1) * H := by rw [Matrix.sub_mul, one_mul]
        _ = _ := by rw [fix, Matrix.smul_mul, Matrix.sub_mul]
      rw [eq]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      show H x x = 0 from (sol x).1, sub_zero,
      multiply_residual P H F _ res] at h
    have row := sum_row_of_mem_rowStochastic stochastic x
    change (∑ y, (1 - z) * F x y) = 1 at row; rw [← mul_sum] at row
    have div : ∑ y, F x y = 1 / (1 - z) :=
      (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hi))).mpr (by linarith)
    rw [div] at h
    exact h
  have both := pair_sum a b hw hl hc H A sol (fun x y => by
    change deg x * ((1 - z) * F x y) = deg y * ((1 - z) * F y x)
    linear_combination (1 - z) * balance x y)
  have cancel (x : V) : deg x * (vol / deg x) = vol := by field_simp [(pos x).ne']
  have target (x : V) : deg x * (A * H) x x = z * (vol * F x x - deg x / (1 - z)) := by
    rw [localhit]; linear_combination z * F x x * cancel x
  simp_rw [target] at both; rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_div] at both
  apply mul_right_cancel₀ volpos.ne'
  change _ * vol = 2 * (z * (vol * F.trace - vol / (1 - z))) at both
  linear_combination both

/-- **Successive resistance sums recover all return traces.** On a finite connected loopless
network with positive conductances and at least two vertices, half of the difference between the
profiles at orders $k+1$ and $k$, plus one, is the sum of the $k$-step return probabilities over
all vertices. In particular knowing every profile determines all trace moments of the walk.

Source: Cinkir, [§4, Corollary 4.3, p. 7](https://arxiv.org/pdf/0907.3770v2#page=7), gives the
weighted identity and credits Bendito, Carmona, Encinas and Gesto, Proposition 2.3. His left
side is half the ordered sum here. Klein, [Theorem G, pp.
639–641](https://hrcak.srce.hr/file/188316#page=8), gives the all-orders rule for unit edge
resistances. Differencing consecutive orders yields this trace formula. -/
public theorem return_trace (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected) (k : ℕ) : (transition a b w ^ k).trace =
      1 + (profile a b w (k + 1) - profile a b w k) / 2 := by
  rw [higher_foster a b hw hl hc, higher_foster a b hw hl hc, sum_range_succ, Nat.cast_add_one]
  ring

section Spectra
open Polynomial
private noncomputable abbrev rootsOf {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :=
  (A.charpoly.map (algebraMap ℝ ℂ)).roots

private lemma moments {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) (k : ℕ) :
    ((rootsOf A).map (fun z => z ^ k)).sum = ((A ^ k).trace : ℂ) := by
  have h := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ A.toLin' k
  rw [Matrix.charpoly_toLin'] at h
  have pw : A.toLin' ^ k = (A ^ k).toLin' := (map_pow Matrix.toLinAlgEquiv' A k).symm
  rw [pw, Matrix.trace_toLin'_eq] at h
  exact h

private lemma moment_unique (s t : Multiset ℂ)
    (h : ∀ k < s.card + t.card, (s.map (fun z => z ^ k)).sum = (t.map (fun z => z ^ k)).sum) :
    s = t := by
  classical
  let U := s.toFinset ∪ t.toFinset; let e := (Fintype.equivFin ↥U).symm
  let z (j : Fin (Fintype.card ↥U)) : ℂ := (e j).val
  let c (j : Fin (Fintype.card ↥U)) : ℂ := (s.count (z j) : ℂ) - t.count (z j)
  have inj : Function.Injective z := Subtype.val_injective.comp e.injective
  have sz : Fintype.card ↥U ≤ s.card + t.card := by
    rw [Fintype.card_coe]
    exact (card_union_le _ _).trans (add_le_add s.toFinset_card_le t.toFinset_card_le)
  have expand (r : Multiset ℂ) (sub : r.toFinset ⊆ U) (k : ℕ) :
      ∑ j, (r.count (z j) : ℂ) * z j ^ k = (r.map (fun v => v ^ k)).sum := by
    have re := e.sum_comp (fun v : U => (r.count v.val : ℂ) * v.val ^ k)
    change (∑ j, (r.count (e j).val : ℂ) * (e j).val ^ k) = _
    rw [re, Finset.sum_multiset_map_count]
    change (∑ i : U, (fun v : ℂ => (r.count v : ℂ) * v ^ k) i.val) = _
    trans ∑ v ∈ U, (r.count v : ℂ) * v ^ k
    · exact Finset.sum_coe_sort U (fun v : ℂ => (r.count v : ℂ) * v ^ k)
    simp only [nsmul_eq_mul]; symm; apply sum_subset sub; intro v _ off
    simp [Multiset.count_eq_zero.mpr (fun mem => off (Multiset.mem_toFinset.mpr mem))]
  -- Distinct roots index the Vandermonde columns; their coefficients are count differences.
  have zero : c = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj (fun i => by
    change ∑ j, ((s.count (z j) : ℂ) - t.count (z j)) * z j ^ i.val = 0
    simp only [sub_mul, sum_sub_distrib, expand s subset_union_left, expand t subset_union_right]
    exact sub_eq_zero.mpr (h i.val (i.isLt.trans_le sz)))
  apply Multiset.ext.mpr; intro v; by_cases mem : v ∈ U
  · obtain ⟨j, eq⟩ := e.surjective ⟨v, mem⟩
    have zj : z j = v := congrArg Subtype.val eq
    have val := congrFun zero j; change (s.count (z j) : ℂ) - t.count (z j) = 0 at val
    rw [zj, sub_eq_zero] at val; exact_mod_cast val
  · have hs : v ∉ s := fun h => mem (mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have ht : v ∉ t := fun h => mem (mem_union_right _ (Multiset.mem_toFinset.mpr h))
    simp [Multiset.count_eq_zero.mpr hs, Multiset.count_eq_zero.mpr ht]

private lemma roots_size {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    (rootsOf A).card = Fintype.card S := by
  rw [rootsOf, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, charpoly_natDegree_eq_dim]

/-- **Finite resistance profiles detect walk cospectrality.** For two finite connected
loopless networks with positive conductances and at least two vertices each, let $N$
be the sum of their vertex counts. Their transition matrices have equal characteristic
polynomials exactly when their degree-weighted resistance profiles agree at orders zero
through $N$. In that case the profiles agree at every order. This concerns the normalized
walk, not the adjacency spectrum; the edge labels and vertex types need not coincide.

Source: Cinkir, [§4, Corollary 4.3, p. 7](https://arxiv.org/pdf/0907.3770v2#page=7), gives the
weighted identity and credits Bendito, Carmona, Encinas and Gesto, Proposition 2.3. His left
side is half the ordered sum here. Markowsky and Palacios, [Theorem 1, (4), and Theorem 3,
(22)](https://arxiv.org/pdf/1602.06002v4#page=5), give the unit-resistance walk formula and the
stationary hitting-time sum, the latter credited to Palacios and Renom. Equality of the profiles
gives equality of the trace moments; the finite cutoff follows here by recovering root
multiplicities from power sums. -/
public theorem profile_cospectral_iff {W F : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    [Fintype F] [DecidableEq F] (a' b' : F → W) (w' : F → ℝ)
    (hw : ∀ e, 0 < w e) (hl : ∀ e, a e ≠ b e)
    (hc : (underlyingGraph a b).Connected)
    (hw' : ∀ e, 0 < w' e) (hl' : ∀ e, a' e ≠ b' e) (hc' : (underlyingGraph a' b').Connected) :
    let P := transition a b w; let Q := transition a' b' w'
    let s := profile a b w; let t := profile a' b' w'
    (P.charpoly = Q.charpoly ↔ ∀ k ≤ Fintype.card V + Fintype.card W, s k = t k) ∧
    (P.charpoly = Q.charpoly ↔ ∀ k, s k = t k) := by
  classical
  intro P Q s t
  have forward (eq : P.charpoly = Q.charpoly) (k : ℕ) : s k = t k := by
    have tr (i : ℕ) : (P ^ i).trace = (Q ^ i).trace := by
      apply (algebraMap ℝ ℂ).injective
      change ((P ^ i).trace : ℂ) = ((Q ^ i).trace : ℂ)
      rw [← moments P i, ← moments Q i]; simp only [rootsOf, eq]
    change profile a b w k = profile a' b' w' k
    rw [higher_foster a b hw hl hc, higher_foster a' b' hw' hl' hc']
    change 2 * ((∑ i ∈ range k, (P ^ i).trace) - _) = _
    simp only [tr]; rfl
  have back (eq : ∀ k ≤ Fintype.card V + Fintype.card W, s k = t k) : P.charpoly = Q.charpoly := by
    have same : rootsOf P = rootsOf Q := by
      apply moment_unique; intro k hk; rw [roots_size, roots_size] at hk
      have h₀ := eq k (by omega); have h₁ := eq (k + 1) (by omega)
      rw [moments, moments]; congr 1
      calc _ = 1 + (s (k + 1) - s k) / 2 := return_trace a b hw hl hc k
           _ = 1 + (t (k + 1) - t k) / 2 := by rw [h₀, h₁]
           _ = _ := (return_trace a' b' hw' hl' hc' k).symm
    apply Polynomial.map_injective _ (algebraMap ℝ ℂ).injective
    let f := algebraMap ℝ ℂ
    have fact (A : ℝ[X]) (mon : A.Monic) :
        ((A.map f).roots.map (fun x => X - C x)).prod = A.map f :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (mon.map f)
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    rw [← fact _ P.charpoly_monic, ← fact _ Q.charpoly_monic]
    exact congrArg (fun l : Multiset ℂ => (l.map (fun x => X - C x)).prod) same
  exact ⟨⟨fun h k _ => forward h k, back⟩, ⟨forward, fun h => back (fun k _ => h k)⟩⟩

end Spectra
end EndpointMapMultigraph.Foster
