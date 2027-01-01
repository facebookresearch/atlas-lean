/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.MarkovChain.AbsorptionPath
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.RingTheory.PowerSeries.Inverse
import all MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
import Mathlib.Tactic

/-!
# The first passage to the last level of an upward skip-free chain

Rows are starting states. A step can fall by any number of levels but can rise by at most one.
The final level is absorbing. The increments of the probability of being there are therefore
the first-passage masses. Their generating series is determined by the transient characteristic
polynomial, without any assumption that the eigenvalues are distinct or even real.

The first-step equations form a linear system in formal power series. Only one cofactor enters
its endpoint coordinate: deleting the last row and first column gives a lower triangular minor.
This computes the numerator without diagonalizing the transition matrix. In the other direction,
$d$ early passage masses suffice to recover the degree-$d$ transient characteristic polynomial
when the endpoint is accessible. The determinant at one supplies the final coefficient.

For the continuous-time history only: [Karlin and McGregor, pp. 1131–1133,
(45)](https://msp.org/pjm/1959/9-4/pjm-v9-n4-p12-s.pdf#page=26), factor the birth–death
hitting-time Laplace transform. [Diaconis and Miclo, Proposition 1 and Historical Note, pp.
2–4](https://perso.math.univ-toulouse.fr/miclo/files/2014/11/quasi.pdf#page=2), give a
probabilistic construction of independent exponential times and discuss Keilson’s analytic
proof. [Fill’s introduction](https://arxiv.org/pdf/0708.4258v2#page=2) credits Brown and Shao
for continuous-time skip-free passage with unrestricted downward jumps. These continuous-time
statements are not the discrete-time geometric law.
-/

noncomputable section
open Finset Matrix
namespace ProbabilityTheory.SkipFree

variable {R : Type*} [CommRing R] {n : ℕ}

private abbrev topState : Fin (n + 2) := Fin.last (n + 1)

/-- **Transient block of a chain with an absorbing endpoint.** Delete the last row and
column. With an accessible absorbing endpoint in a finite upward skip-free chain the remaining
states are transient. Without accessibility this is only the block away from the endpoint.

Source: W. Hong and K. Zhou, *Hitting Time Distribution for Skip-Free Markov Chains: A Simple
Proof*, [§2, p. 2](https://arxiv.org/pdf/1301.7180#page=2). -/
@[expose] public def transient (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := P.submatrix Fin.castSucc Fin.castSucc

/-- **Passage series at the endpoint.** For an absorbing row-stochastic matrix, the constant
term is zero and the coefficient of degree $t+1$ is the probability of first entering the last
state at step $t+1$ from state zero. It is the increment of the endpoint probability.

Source: Hong and Zhou, [Theorem 1.1, p. 2](https://arxiv.org/pdf/1301.7180#page=2), for the
discrete-time first passage. The formal series of increments is defined here. -/
@[expose] public def passage (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.mk (fun t ↦ (P ^ (t + 1)) 0 (Fin.last (n + 1)) -
    (P ^ t) 0 (Fin.last (n + 1)))

/-- **Weight of the shortest upward path.** This product takes one upward transition at
each level from zero to the absorbing state. No other path can reach the endpoint in this
many steps in an upward skip-free chain.

Source: Hong and Zhou, [§2, Lemma 2.1 and the proof of Theorem 1.1, p. 3](https://arxiv.org/pdf/1301.7180#page=3).
-/
@[expose] public def ascent (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : R :=
  ∏ i : Fin (n + 1), P i.castSucc i.succ

private lemma cut_pow (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (ha : ∀ j : Fin (n + 1), P topState j.castSucc = 0) (t : ℕ) (i j : Fin (n + 1)) :
    (P ^ t) i.castSucc j.castSucc = (transient P ^ t) i j := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Fin.sum_univ_castSucc, ha, mul_zero, add_zero]
    apply sum_congr rfl
    intro k _
    rw [ih]
    rfl

private lemma inc (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P topState j.castSucc = 0) (hb : P topState topState = 1)
    (t : ℕ) (i : Fin (n + 1)) : (P ^ (t + 1)) i.castSucc topState - (P ^ t) i.castSucc topState =
    (transient P ^ t) i (Fin.last n) * P (Fin.last n).castSucc topState := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hb, mul_one, add_sub_cancel_right]
  rw [Fin.sum_univ_castSucc]
  have hz (j : Fin n) : P j.castSucc.castSucc topState = 0 := h _ _ (by simp [topState])
  simp only [hz, mul_zero, sum_const_zero, zero_add, cut_pow P ha]

private def green {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m R) (z : m) :
    m → PowerSeries R := fun i ↦ PowerSeries.mk fun k ↦ (Q ^ k) i z

private lemma first_step {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m R) (z : m) :
    (1 - (PowerSeries.X : PowerSeries R) • Q.map PowerSeries.C) *ᵥ green Q z =
    fun i ↦ (if i = z then 1 else 0 : PowerSeries R) := by
  funext i
  change ((1 - (PowerSeries.X : PowerSeries R) • Q.map PowerSeries.C) * Matrix.resolvent Q) i z = _
  rw [Matrix.resolvent_left, Matrix.one_apply]

private lemma corner (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ i j, i.val + 1 < j.val → A i j = 0) (x : R) :
    (1 - x • A).adjugate 0 (Fin.last n) = x ^ n * ∏ i : Fin n, A i.castSucc i.succ := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, Fin.val_last, add_zero, Fin.succAbove_last]
  let B := (1 - x • A).submatrix Fin.castSucc Fin.succ
  have tri : B.IsLowerTriangular := by
    intro i j hij
    change (1 : Matrix _ _ R) i.castSucc j.succ - x * A i.castSucc j.succ = 0
    have hij' : i.val < j.val := hij
    have e : i.castSucc ≠ j.succ := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    rw [h _ _ (by simp; omega), Matrix.one_apply, ite_eq_right e]
    ring
  have diag (i : Fin n) : B i i = -(x * A i.castSucc i.succ) := by
    change (1 : Matrix _ _ R) i.castSucc i.succ - x * _ = _
    have e : i.castSucc ≠ i.succ := by
      intro he
      have := congrArg Fin.val he
      simp at this
    simp [e]
  change (-1 : R) ^ n * B.det = _
  rw [Matrix.det_of_isLowerTriangular B tri]
  simp only [diag, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow]; simp

private lemma cramer {m : Type*} [DecidableEq m] [Fintype m] (A : Matrix m m R)
    (u : m → R) (z : m) (b : R) (h : A *ᵥ u = fun j ↦ if j = z then b else 0) (i : m) :
    A.det * u i = A.adjugate i z * b := by
  have eq := congrArg (fun v : m → R ↦ (A.adjugate *ᵥ v) i) h
  change (A.adjugate *ᵥ (A *ᵥ u)) i = (A.adjugate *ᵥ fun j ↦ if j = z then b else 0) i at eq
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at eq
  simpa [Matrix.mulVec, dotProduct, mul_ite] using eq

private lemma pencil_map {S : Type*} [CommRing S] {m : Type*} [DecidableEq m]
    (A : Matrix m m R) (x : R) (f : R →+* S) : (1 - x • A).map f = 1 - f x • A.map f := by
  ext i j
  simp [Matrix.one_apply, apply_ite f]

private lemma det_pencil {m : Type*} [DecidableEq m] [Fintype m] (Q : Matrix m m R) :
    (1 - (PowerSeries.X : PowerSeries R) • Q.map PowerSeries.C).det =
      (Q.charpolyRev : PowerSeries R) := by
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  change _ = f ((1 - (Polynomial.X : Polynomial R) • Q.map Polynomial.C).det)
  rw [RingHom.map_det]
  congr 1
  change _ = (1 - (Polynomial.X : Polynomial R) • Q.map Polynomial.C).map f
  rw [pencil_map]
  ext i j : 2
  simp [f, Polynomial.coeToPowerSeries.ringHom]

private lemma series_eq (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P topState j.castSucc = 0) (hb : P topState topState = 1) :
    passage P = PowerSeries.X * (PowerSeries.C (P (Fin.last n).castSucc topState) *
      green (transient P) (Fin.last n) 0) := by
  unfold passage
  congr 1
  ext k
  simp only [PowerSeries.coeff_C_mul, green, PowerSeries.coeff_mk]
  simpa [mul_comm] using inc P h ha hb k 0

/-- **Determinant formula for endpoint passage.** Write $Q$ for the transient block and $F$
for the first-passage series from the bottom to the absorbing top of an upward skip-free
chain with $n+1$ transient states. Then $\det(I-zQ)F(z)$ is the weight of the shortest
ascent times $z^{n+1}$. As a formal identity it holds over any commutative ring, even when
an upward edge has zero weight.

Source: Fill, [*On hitting times and fastest strong stationary times for skip-free and more
general chains*, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives
the discrete-time passage law with positive upward steps and unrestricted downward jumps. Hong
and Zhou, [§2, Lemma 2.1, (2.2)–(2.5), and the proof of Theorem 1.1, pp.
3–4](https://arxiv.org/pdf/1301.7180#page=3), compute the determinant and product. The
arbitrary-ring identity includes zero upward weights. -/
public theorem charpolyRev_mul_passage (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (hb : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1) :
    ((transient P).charpolyRev : PowerSeries R) * passage P =
      PowerSeries.C (ascent P) * PowerSeries.X ^ (n + 1) := by
  let Q := transient P
  have G := cramer (1 - (PowerSeries.X : PowerSeries R) • Q.map PowerSeries.C)
    (green Q (Fin.last n))
    (Fin.last n) 1 (first_step Q _) 0
  rw [det_pencil, mul_one, corner] at G
  · rw [series_eq P h ha hb]
    change (Q.charpolyRev : PowerSeries R) * _ = _
    rw [mul_left_comm, mul_left_comm (Q.charpolyRev : PowerSeries R), G]
    simp only [ascent, Fin.prod_univ_castSucc, map_mul, map_prod, Matrix.map_apply, Q, transient,
      Matrix.submatrix_apply, pow_succ, Fin.succ_castSucc, Fin.succ_last]
    ring
  · intro i j hij
    change PowerSeries.C (P i.castSucc j.castSucc) = 0
    rw [h _ _ hij, map_zero]

private lemma row_pencil (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (hs : ∀ i : Fin (n + 1), ∑ j, P i.castSucc j = 1) : (1 - transient P) *ᵥ (fun _ ↦ 1) =
      fun i ↦ if i = Fin.last n then P (Fin.last n).castSucc topState else 0 := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_one]
  have eq := hs i
  rw [Fin.sum_univ_castSucc] at eq
  change 1 - ∑ j : Fin (n + 1), P i.castSucc j.castSucc = _
  by_cases hi : i = Fin.last n
  · subst i
    simp only [ite_true]
    linear_combination -eq
  · have hh : P i.castSucc topState = 0 := h _ _ (by
      have : i.val ≠ n := fun e ↦ hi (Fin.ext e)
      change i.val + 1 < n + 1
      omega)
    rw [ite_eq_right hi]
    rw [show P i.castSucc (Fin.last (n + 1)) = 0 from hh, add_zero] at eq
    rw [eq, sub_self]

/-- **Normalization by the transient determinant.** If every transient row has sum one and upward
jumps have size at most one, the product of all the upward steps is $\det(I-Q)$. In
particular the formula still records a missing upward edge as a zero determinant.

Source: Hong and Zhou, [§2, Lemma 2.1, (2.2)–(2.5), and the proof of Theorem 1.1, pp.
3–4](https://arxiv.org/pdf/1301.7180#page=3), compute the determinant and product. Fill, [*On
hitting times and fastest strong stationary times for skip-free and more general chains*,
Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives the discrete-time
passage law with positive upward steps and unrestricted downward jumps. -/
public theorem det_one_sub_transient (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0) (hs : ∀ i : Fin (n + 1), ∑ j, P i.castSucc j = 1) :
    (1 - transient P).det = ascent P := by
  have G := cramer _ _ _ _ (row_pencil P h hs) 0
  have C := corner (transient P) (fun i j hij ↦ h i.castSucc j.castSucc hij) 1
  simp only [one_smul, one_pow, one_mul] at C
  rw [mul_one, C] at G
  rw [G, ascent, Fin.prod_univ_castSucc]
  rfl

private def wait (a : R) : PowerSeries R := PowerSeries.mk fun k ↦ a ^ k * (1 - a)

private lemma den_wait (a : R) :
    (1 - PowerSeries.X * PowerSeries.C a) * wait a = PowerSeries.C (1 - a) := by
  ext k
  rw [sub_mul, one_mul, mul_assoc]
  cases k with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, wait, PowerSeries.coeff_mk,
      pow_zero, one_mul, PowerSeries.coeff_C, ite_true]
  | succ k =>
    simp [wait, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_succ]
    ring

private lemma diagonal_rev (v : Fin (n + 1) → R) :
    ((Matrix.diagonal v).charpolyRev : PowerSeries R) =
    ∏ i, (1 - PowerSeries.X * PowerSeries.C (v i)) := by
  rw [← det_pencil]
  have eq : (1 - (PowerSeries.X : PowerSeries R) • (Matrix.diagonal v).map PowerSeries.C) =
      Matrix.diagonal (fun i ↦ 1 - PowerSeries.X * PowerSeries.C (v i)) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [eq, Matrix.det_diagonal]

/-- **Factorization over the transient spectrum.** Let the matrix be upward skip-free (no entry from
$i$ to $j>i+1$), with absorbing last row and unit sums on the transient rows, and let $Q$ be its
transient block. If the characteristic polynomial of $Q$ is $\prod_i(x-\lambda_i)$, the full passage
series is the product of factors with coefficients $(1-\lambda_i)\lambda_i^k$, each shifted up by
one step. A repeated root gives a repeated factor; the statement does not require diagonalizability
or a division by root differences.

Source: Fill, [*On hitting times and fastest strong stationary times for skip-free and more
general chains*, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives
the discrete-time passage law with positive upward steps and unrestricted downward jumps. Hong
and Zhou, [§2, Lemma 2.1, (2.2)–(2.5), and the proof of Theorem 1.1, pp.
3–4](https://arxiv.org/pdf/1301.7180#page=3), compute the determinant and product. The formal
version here allows signed weights. -/
public theorem passage_eq_spectral_product
    (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (hb : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (hs : ∀ i : Fin (n + 1), ∑ j, P i.castSucc j = 1)
    (v : Fin (n + 1) → R) (hv : (transient P).charpoly = ∏ i, (Polynomial.X - Polynomial.C (v i))) :
    passage P = PowerSeries.X ^ (n + 1) * ∏ i, PowerSeries.mk (fun k ↦ v i ^ k * (1 - v i)) := by
  have poly : (transient P).charpoly = (Matrix.diagonal v).charpoly :=
    hv.trans (Matrix.charpoly_diagonal _).symm
  have rev : (transient P).charpolyRev = (Matrix.diagonal v).charpolyRev := by
    rw [← Matrix.reverse_charpoly, poly, Matrix.reverse_charpoly]
  have c : ascent P = ∏ i, (1 - v i) := by
    rw [← det_one_sub_transient P h hs]
    have e := congrArg (Polynomial.eval 1) hv
    simpa [Matrix.eval_charpoly, Polynomial.eval_prod] using e
  have hu : IsUnit ((transient P).charpolyRev : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
    exact isUnit_one
  apply hu.mul_right_inj.mp
  rw [charpolyRev_mul_passage P h ha hb, c, map_prod, rev, diagonal_rev, mul_left_comm]
  change _ = _ * ((∏ i, (1 - PowerSeries.X * PowerSeries.C (v i))) * ∏ i, wait (v i))
  rw [← prod_mul_distrib]
  simp_rw [den_wait]
  ring

open MeasureTheory
private lemma geometric_sum {m : Type*} [Fintype m]
    (p : m → unitInterval) (hp : ∀ i, p i ≠ 0) (t : ℕ) :
    (Measure.pi fun i ↦ geometricMeasure (p i)).real {g | ∑ i, g i = t} =
    PowerSeries.coeff t (∏ i, wait (1 - (p i : ℝ))) := by
  classical
  let e : (m →₀ ℕ) ≃ (m → ℕ) := Finsupp.equivFunOnFinite
  let S := finsuppAntidiag (univ : Finset m) t
  have seteq : {g : m → ℕ | ∑ i, g i = t} = (S.map e.toEmbedding : Finset (m → ℕ)) := by
    ext g
    change (∑ i, g i = t) ↔ g ∈ S.map e.toEmbedding
    constructor
    · intro hg
      apply mem_map.2 ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      exact mem_finsuppAntidiag.mpr ⟨hg, subset_univ _⟩
    · intro hg
      obtain ⟨l, hl, rfl⟩ := mem_map.1 hg
      exact (mem_finsuppAntidiag.1 hl).1
  rw [seteq, ← sum_measureReal_singleton, sum_map, PowerSeries.coeff_prod]
  apply sum_congr rfl
  intro l _
  rw [show e.toEmbedding l = e l by rfl, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  rw [← measureReal_def, geometricMeasure_real_singleton (hp i)]
  simp [wait, e]

/-- **Passage-series coefficients equal geometric-sum probabilities.** For a real
row-normalized matrix with absorbing endpoint and the upward skip-free zero pattern, suppose
that the transient characteristic roots, with multiplicity, are $1-p_i$ for success
probabilities $0<p_i\le1$. At every time $k$ the formal coefficient equals the product-law
probability that $n+1$ plus the sum of the independent geometric failure counts equals $k$.
Thus the waits count the successful steps too. A real matrix need not be stochastic; the
first-entry interpretation for a Markov process is stated separately.

Source: Fill, [*On hitting times and fastest strong stationary times for skip-free and more
general chains*, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives
the discrete-time passage law with positive upward steps and unrestricted downward jumps. Hong
and Zhou, [§2, Lemma 2.1, (2.2)–(2.5), and the proof of Theorem 1.1, pp.
3–4](https://arxiv.org/pdf/1301.7180#page=3), compute the determinant and product. -/
public theorem coeff_passage_eq_geometric_sum (P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (hb : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (hs : ∀ i : Fin (n + 1), ∑ j, P i.castSucc j = 1)
    (p : Fin (n + 1) → unitInterval) (hp : ∀ i, p i ≠ 0)
    (hv : (transient P).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 - (p i : ℝ)))) (k : ℕ) :
    PowerSeries.coeff k (passage P) = (Measure.pi fun i ↦ geometricMeasure (p i)).real
      {g | n + 1 + ∑ i, g i = k} := by
  rw [passage_eq_spectral_product P h ha hb hs _ hv, PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · have he : {g : Fin (n + 1) → ℕ | n + 1 + ∑ i, g i = k} = {g | ∑ i, g i = k - (n + 1)} := by
      ext g
      simp
      omega
    rw [he, geometric_sum p hp]
    rfl
  · have he : {g : Fin (n + 1) → ℕ | n + 1 + ∑ i, g i = k} = ∅ := by
      ext g
      simp
      omega
    simp [he]

open MathlibExt.Probability.FiniteMarkovChain Filter

/-- **Passage coefficients are first-entry probabilities on paths.** For any finite Markov chain
with at least two states, started almost surely at zero, whose last state is absorbing, the
coefficient at $k$ is the probability of being at the last state at time $k$ and not at any earlier
time. No skip-free hypothesis is needed for this interpretation.

Source: Fill, [*On hitting times and fastest strong stationary times for skip-free and more
general chains*, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives
the discrete-time passage law with positive upward steps and unrestricted downward jumps. Hong
and Zhou, [§2, Lemma 2.1, (2.2)–(2.5), and the proof of Theorem 1.1, pp.
3–4](https://arxiv.org/pdf/1301.7180#page=3), compute the determinant and product. -/
public theorem firstEntry_eq_coeff {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : StochasticMatrix (n + 1)} {Y : ℕ → Ω → Fin (n + 2)}
    {ℱ : Filtration ℕ m} (hY : IsFiniteMarkovChain Y P ℱ μ) (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0)
    (ha : P.prob (Fin.last (n + 1)) (Fin.last (n + 1)) = 1) (k : ℕ) :
    μ.real {ω | Y k ω = Fin.last (n + 1) ∧ ∀ j < k, Y j ω ≠ Fin.last (n + 1)} =
      PowerSeries.coeff k (passage P.toMatrix) := by
  let z := Fin.last (n + 1)
  let E (t : ℕ) := {ω | Y t ω = z}
  have law t : μ.real (E t) = (P.toMatrix ^ t) 0 z := by
    rw [← P.matPow_eq_pow]
    exact hY.measureReal_eq_matPow h0 t z
  have stay : ∀ᵐ ω ∂μ, ∀ t, Y t ω = z → Y (t + 1) ω = z :=
    ae_all_iff.2 (hY.ae_stay_of_prob_eq_one ha)
  cases k with
  | zero =>
    have hz : (0 : Fin (n + 2)) ≠ z := by
      intro he
      have := congrArg Fin.val he
      simp [z] at this
    change μ.real {ω | Y 0 ω = z ∧ _} = _
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    change μ.real (E 0) = _
    rw [law]
    simp [passage, hz]
  | succ k =>
    have eq : {ω | Y (k + 1) ω = z ∧ ∀ j < k + 1, Y j ω ≠ z} =ᵐ[μ] (E (k + 1) \ E k) := by
      filter_upwards [stay] with ω hw
      change (_ ∧ _) ↔ (_ ∧ _)
      constructor
      · exact fun ⟨e, h⟩ ↦ ⟨e, h k (by omega)⟩
      · rintro ⟨e, hn⟩
        refine ⟨e, fun j hj hit ↦ hn ?_⟩
        have hreach {a b : ℕ} (le : a ≤ b) (h : Y a ω = z) : Y b ω = z := by
          induction b, le using Nat.le_induction with
          | base => exact h
          | succ b _ ih => exact hw b ih
        exact hreach (Nat.le_of_lt_succ hj) hit
    have union : E (k + 1) ∪ E k =ᵐ[μ] E (k + 1) := by
      filter_upwards [stay] with ω hw
      exact ⟨fun h ↦ h.elim id (hw k), Or.inl⟩
    rw [measureReal_congr eq, measureReal_sdiff', measureReal_congr union, law, law]
    · simp [passage, PowerSeries.coeff_succ_X_mul, z]
    · exact ((hY.adapted k).mono (ℱ.le k) le_rfl) (measurableSet_singleton z)

/-- **First-entry events and independent geometric waits.** For an upward skip-free finite
Markov process started at zero with absorbing last state, suppose the transient block has
roots $1-p_i$ with multiplicity and $0<p_i\le1$. The probability of first arrival at step
$k$ is exactly the probability that independent positive geometric waiting times sum to $k$.
This is
equality in law, not a decomposition into waiting times on the original sample path.

Source: Hong and Zhou, [§1, Theorem 1.1, p. 2](https://arxiv.org/pdf/1301.7180#page=2).
-/
public theorem firstEntry_eq_geometric_sum {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : StochasticMatrix (n + 1)} {Y : ℕ → Ω → Fin (n + 2)}
    {ℱ : Filtration ℕ m} (hY : IsFiniteMarkovChain Y P ℱ μ) (h0 : ∀ᵐ ω ∂μ, Y 0 ω = 0)
    (ha : P.prob (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (hP : P.toMatrix.transpose.IsUpperHessenberg)
    (p : Fin (n + 1) → unitInterval) (hp : ∀ i, p i ≠ 0)
    (hv : (transient P.toMatrix).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 - (p i : ℝ))))
    (k : ℕ) :
    μ.real {ω | Y k ω = Fin.last (n + 1) ∧ ∀ j < k, Y j ω ≠ Fin.last (n + 1)} =
      (Measure.pi fun i ↦ geometricMeasure (p i)).real {g | n + 1 + ∑ i, g i = k} := by
  rw [firstEntry_eq_coeff hY h0 ha]
  apply coeff_passage_eq_geometric_sum _ _ _ ha (fun i ↦ P.row_sum i.castSucc) p hp hv
  · intro i j hij
    exact Matrix.isUpperHessenberg_fin_iff.1 hP j i hij
  · intro j
    change P.toMatrix _ _ = 0
    rw [Matrix.apply_of_absorbing P.toMatrix_mem_rowStochastic ha]
    simp

private lemma shifted {m : ℕ} {D F : PowerSeries R} {a : R} (h0 : PowerSeries.constantCoeff D = 1)
    (h : D * F = PowerSeries.C a * PowerSeries.X ^ m) :
    ∃ G : PowerSeries R, F = PowerSeries.X ^ m * G ∧ D * G = PowerSeries.C a := by
  have hu : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.2 (h0 ▸ isUnit_one)
  let G := ↑hu.unit⁻¹ * PowerSeries.C a
  have hg : D * G = PowerSeries.C a := by
    dsimp [G]
    rw [← mul_assoc]
    nth_rw 1 [← hu.unit_spec]
    simp
  refine ⟨G, hu.mul_right_inj.mp ?_, hg⟩
  rw [h, mul_left_comm, hg, mul_comm]

private lemma constant_rev {d : Type*} [Fintype d] [DecidableEq d] (Q : Matrix d d R) :
    PowerSeries.constantCoeff (Q.charpolyRev : PowerSeries R) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- **Earliest possible passage.** For an upward skip-free matrix with absorbing last row, all
coefficients before the number of upward steps vanish, and the coefficient at that number is
precisely the product of the upward weights.

Source: Hong and Zhou, [§2, Lemma 2.1, p. 3](https://arxiv.org/pdf/1301.7180#page=3),
for the stochastic generating function; the coefficient statement is derived here. -/
public theorem coeff_passage_initial (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (hb : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1) {k : ℕ} (hk : k ≤ n + 1) :
    PowerSeries.coeff k (passage P) = if k = n + 1 then ascent P else 0 := by
  obtain ⟨G, eq, hG⟩ := shifted (constant_rev _) (charpolyRev_mul_passage P h ha hb)
  rw [eq, PowerSeries.coeff_X_pow_mul']
  rcases hk.eq_or_lt with rfl | lt
  · have e := congrArg PowerSeries.constantCoeff hG
    simpa [PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_zero_eq_eval_zero] using e
  · simp [lt.not_ge, lt.ne]


/-- **When passage is impossible.** For an upward skip-free matrix with absorbing last row, the
whole endpoint first-passage series vanishes exactly when the product of the upward edge weights is
zero. For nonnegative real transition probabilities this means an upward edge is missing. No row
normalization is needed.

Source: Hong and Zhou, [§2, Lemma 2.1, p. 3](https://arxiv.org/pdf/1301.7180#page=3),
for the accessible stochastic case of the determinant formula. The zero case is proved here. -/
public theorem passage_eq_zero_iff (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (h : ∀ i j, i.val + 1 < j.val → P i j = 0)
    (ha : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (hb : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1) :
    passage P = 0 ↔ ascent P = 0 := by
  constructor
  · intro hz
    have e := coeff_passage_initial P h ha hb le_rfl
    simpa [hz] using e.symm
  · intro hz
    have hu : IsUnit ((transient P).charpolyRev : PowerSeries R) :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by rw [constant_rev]; exact isUnit_one)
    apply hu.mul_right_inj.mp
    rw [charpolyRev_mul_passage P h ha hb, hz, map_zero, zero_mul, mul_zero]

private lemma eval_one_rev {d : Type*} [Fintype d] [DecidableEq d] (Q : Matrix d d R) :
    Q.charpolyRev.eval 1 = (1 - Q).det := by
  change Polynomial.evalRingHom 1 ((1 - (Polynomial.X : Polynomial R) • Q.map Polynomial.C).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  by_cases e : i = j <;> simp [e]

private lemma equal_denominators [IsDomain R] {D E : Polynomial R} {F G : PowerSeries R} {m : ℕ}
    (hd : D.coeff 0 = 1) (he : E.coeff 0 = 1) (dd : D.natDegree ≤ m) (de : E.natDegree ≤ m)
    {a b : R} (ha : a ≠ 0) (hD : (D : PowerSeries R) * F = PowerSeries.C a * PowerSeries.X ^ m)
    (hE : (E : PowerSeries R) * G = PowerSeries.C b * PowerSeries.X ^ m)
    (h1 : D.eval 1 = a) (h2 : E.eval 1 = b)
    (hs : ∀ t < m, PowerSeries.coeff (t + m) F = PowerSeries.coeff (t + m) G)
    (hm : 0 < m) : D = E := by
  obtain ⟨U, fu, du⟩ :=
    shifted (by simpa using hd : PowerSeries.constantCoeff (D : PowerSeries R) = 1) hD
  obtain ⟨V, gv, ev⟩ :=
    shifted (by simpa using he : PowerSeries.constantCoeff (E : PowerSeries R) = 1) hE
  have eq t (ht : t < m) : PowerSeries.coeff t U = PowerSeries.coeff t V := by
    simpa [fu, gv] using hs t ht
  let W : PowerSeries R := (D : PowerSeries R) * (E : PowerSeries R)
  have cross t (ht : t < m) : E.coeff t * a = D.coeff t * b := by
    have c : PowerSeries.coeff t (W * U) = PowerSeries.coeff t (W * V) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply sum_congr rfl
      intro x hx
      rw [eq x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]
    have pu : W * U = (E : PowerSeries R) * PowerSeries.C a := by
      rw [← du]
      dsimp [W]
      ac_rfl
    have pv : W * V = (D : PowerSeries R) * PowerSeries.C b := by
      rw [← ev]
      dsimp [W]
      ac_rfl
    simpa [pu, pv, PowerSeries.coeff_mul_C] using c
  have ab : a = b := by simpa [hd, he] using cross 0 hm
  have small t (ht : t < m) : D.coeff t = E.coeff t := by
    apply mul_right_cancel₀ ha
    simpa [← ab] using (cross t ht).symm
  have all : ∑ k ∈ range (m + 1), D.coeff k = ∑ k ∈ range (m + 1), E.coeff k := by
    simpa [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le dd),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le de)] using h1.trans (ab.trans h2.symm)
  have low : ∑ k ∈ range m, D.coeff k = ∑ k ∈ range m, E.coeff k :=
    sum_congr rfl fun i hi ↦ small _ (mem_range.1 hi)
  ext t
  rcases lt_trichotomy t m with lt | rfl | gt
  · exact small t lt
  · rw [sum_range_succ, sum_range_succ, low] at all
    exact add_left_cancel all
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (dd.trans_lt gt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (de.trans_lt gt)]

/-- **Finite identification of the transient spectrum.** Take two upward skip-free matrices over an
integral domain, with absorbing last row, unit sums on the $d=n+1\ge1$ transient rows and nonzero
upward product of the first (for a stochastic matrix, an accessible endpoint). The $d$ first-passage
coefficients at times $d,\ldots,2d-1$ determine the transient characteristic polynomial, including
all algebraic multiplicities. No reality, distinctness or diagonalizability of the roots is needed.

Source: Hong and Zhou, [§2, Lemma 2.1 and Theorem 1.1](https://arxiv.org/pdf/1301.7180#page=3),
for the forward determinant formula. The finite inverse statement is proved here. -/
public theorem transient_charpoly_eq_of_passage_window [IsDomain R]
    (P Q : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hP : ∀ i j, i.val + 1 < j.val → P i j = 0) (hQ : ∀ i j, i.val + 1 < j.val → Q i j = 0)
    (aP : ∀ j : Fin (n + 1), P (Fin.last (n + 1)) j.castSucc = 0)
    (aQ : ∀ j : Fin (n + 1), Q (Fin.last (n + 1)) j.castSucc = 0)
    (bP : P (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (bQ : Q (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (sP : ∀ i : Fin (n + 1), ∑ j, P i.castSucc j = 1)
    (sQ : ∀ i : Fin (n + 1), ∑ j, Q i.castSucc j = 1) (ne : ascent P ≠ 0)
    (hm : ∀ t < n + 1, PowerSeries.coeff (t + (n + 1)) (passage P) =
      PowerSeries.coeff (t + (n + 1)) (passage Q)) :
    (transient P).charpoly = (transient Q).charpoly := by
  have deg (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : A.charpolyRev.natDegree ≤ n + 1 := by
    rw [← Matrix.reverse_charpoly]
    simpa using A.charpoly.reverse_natDegree_le
  have eq := equal_denominators (D := (transient P).charpolyRev) (E := (transient Q).charpolyRev)
    (by rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev])
    (by rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]) (deg _) (deg _) ne
    (charpolyRev_mul_passage P hP aP bP) (charpolyRev_mul_passage Q hQ aQ bQ)
    ((eval_one_rev _).trans (det_one_sub_transient P hP sP))
    ((eval_one_rev _).trans (det_one_sub_transient Q hQ sQ)) hm (Nat.succ_pos _)
  ext i
  have H := congrArg (fun p : Polynomial R ↦ p.coeff (Polynomial.revAt (n + 1) i)) eq
  simpa only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Polynomial.revAt_invol] using H

/-- **Accessible skip-free chains have no real transient root at or above one.** For a
nonnegative matrix with row sums one, every real characteristic root of the transient block
is at most one. If all the upward weights are nonzero, the endpoint determinant excludes
one itself. Thus a nonnegative real transient spectrum supplies valid geometric parameters.

Source: Fill, [*On hitting times and fastest strong stationary times for skip-free and more
general chains*, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/0708.4258v2#page=2), gives
the discrete-time passage law with positive upward steps and unrestricted downward jumps. Here
row stochasticity and nonzero ascent exclude real roots at or above one. -/
public theorem root_lt_one {P : StochasticMatrix (n + 1)}
    (h : P.toMatrix.transpose.IsUpperHessenberg)
    (ha : ascent P.toMatrix ≠ 0) {x : ℝ} (hx : (transient P.toMatrix).charpoly.IsRoot x) :
    x < 1 := by
  let Q := transient P.toMatrix
  have root : (Matrix.scalar _ x - Q).det = 0 := by simpa [Matrix.eval_charpoly, Q] using hx.eq_zero
  rcases lt_trichotomy x 1 with lt | rfl | gt
  · exact lt
  · exfalso
    apply ha
    rw [← det_one_sub_transient P.toMatrix
      (fun i j hij ↦ Matrix.isUpperHessenberg_fin_iff.1 h j i hij)
      (fun i ↦ P.row_sum i.castSucc)]
    simpa [Q, Matrix.scalar_apply] using root
  · exfalso
    apply det_ne_zero_of_sum_row_lt_diag (A := Matrix.scalar _ x - Q) _ root
    intro i
    have Qpos (j) : 0 ≤ Q i j := P.nonneg i.castSucc j.castSucc
    have sum_le : ∑ j, Q i j ≤ 1 := by
      have row := P.row_sum i.castSucc
      rw [Fin.sum_univ_castSucc] at row
      exact (le_add_of_nonneg_right (P.nonneg _ _) : (∑ j, Q i j) ≤ _).trans_eq row
    have pos : 0 < x - Q i i := by
      have hii := single_le_sum (f := fun j ↦ Q i j) (fun j _ ↦ Qpos j) (mem_univ i)
      linarith
    have off (j) (hj : j ∈ univ.erase i) : ‖(Matrix.scalar (Fin (n + 1)) x - Q) i j‖ = Q i j := by
      simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (mem_erase.1 hj).1.symm,
        Real.norm_eq_abs, abs_of_nonneg (Qpos j)]
    rw [sum_congr rfl off, sum_erase_eq_sub (mem_univ i)]
    simp [Matrix.scalar_apply, Real.norm_eq_abs, abs_of_pos pos]
    linarith

end ProbabilityTheory.SkipFree
