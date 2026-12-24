/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Lower unitriangular congruence for the shifted weighted Dyck Hankel matrix

A positive-length Dyck excursion starts with an up-step and ends with a down-step from height
one. Between those steps, pairs of steps act on odd heights. The resulting tridiagonal operator
has level weights $\lambda_{2j+1}+\lambda_{2j+2}$ and down weights $\lambda_{2j}\lambda_{2j+1}$.
Its monic recurrence gives the coefficient rows of the lower unitriangular change of basis.
-/

open Matrix Polynomial Finset DyckStep

namespace ShiftedDyck

variable {R : Type*}

/-- **Weight of a Dyck step word.**

Read the word from left to right starting at height $h$. An up-step has weight one, and a
down-step from height $k>0$ has weight $\lambda_k$. Take the product of the step weights if the
walk stays nonnegative and finishes at zero; otherwise return zero. The empty excursion has
weight one. The unused value $\lambda_0$ has no effect.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*,
Monatshefte für Mathematik 187 (2018), no. 1, 125–145
([DOI](https://doi.org/10.1007/s00605-017-1082-6)), read in
[arXiv:1704.03539v1, §3.1, Eq. (3), p. 2](https://arxiv.org/pdf/1704.03539v1#page=2).
This specializes the step weights to paths without level steps; invalid words contribute zero. -/
@[expose] public def wordWeight [MulZeroOneClass R] (l : ℕ → R) (h : ℕ) : List DyckStep → R
  | [] => if h = 0 then 1 else 0
  | U :: w => wordWeight l (h + 1) w
  | D :: w => match h with
    | 0 => 0
    | k + 1 => l (k + 1) * wordWeight l k w

/-- **Weighted Dyck excursion moments.**

For weights $\lambda_h$, the moment $C_r$ is the sum of the weights of the nonnegative
up/down paths from height zero back to zero in exactly $2r$ steps. Here the sum runs over
binary words of length $2r$; a word that is not an excursion contributes zero.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*,
Monatshefte für Mathematik 187 (2018), no. 1, 125–145
([DOI](https://doi.org/10.1007/s00605-017-1082-6)), read in
[arXiv:1704.03539v1, §3.1, Eqs. (3)–(4), pp. 2–3](https://arxiv.org/pdf/1704.03539v1#page=2).
These are the even moments with all level-step weights zero, indexed here by semilength. -/
@[expose] public def moment [NonAssocSemiring R] (l : ℕ → R) (r : ℕ) : R :=
  ∑ b : Fin (2 * r) → Bool, wordWeight l 0 (List.ofFn fun i => if b i then U else D)

variable [CommRing R]

private noncomputable def step (l : ℕ → R) : Module.End R (ℕ → R) where
  toFun g h := g (h + 1) + (match h with | 0 => 0 | k + 1 => l (k + 1) * g k)
  map_add' f g := by funext h; cases h <;> simp [mul_add]; ring
  map_smul' c g := by funext h; cases h <;> simp; ring

private noncomputable def jac (b l : ℕ → R) : Module.End R (ℕ → R) where
  toFun g h := g (h + 1) + b h * g h + (match h with | 0 => 0 | k + 1 => l (k + 1) * g k)
  map_add' f g := by funext h; cases h <;> simp [mul_add] <;> ring
  map_smul' c g := by funext h; cases h <;> simp <;> ring

private abbrev initial (h : ℕ) : R := if h = 0 then 1 else 0
private abbrev oddB (l : ℕ → R) (j : ℕ) : R := l (2 * j + 1) + l (2 * j + 2)
private abbrev oddL (l : ℕ → R) (j : ℕ) : R := l (2 * j) * l (2 * j + 1)

private theorem moment_eq_step (l : ℕ → R) (r : ℕ) :
    moment l r = (step l ^ (2 * r)) (initial (R := R)) 0 := by
  let weight {n : ℕ} (h : ℕ) (b : Fin n → Bool) :=
    wordWeight l h (List.ofFn fun i => if b i then U else D)
  suffices H : ∀ n h : ℕ, (∑ b : Fin n → Bool, weight h b) = (step l ^ n) initial h from
    H (2 * r) 0
  intro n
  induction n with
  | zero => intro h; simp [weight, wordWeight, initial]
  | succ n ih =>
    intro h
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp (weight h),
      Fintype.sum_prod_type, Fintype.sum_bool, pow_succ', mul_apply_eq_comp]
    cases h with
    | zero => simpa [weight, wordWeight, step] using ih 1
    | succ k =>
      simpa [weight, wordWeight, step, ← Finset.mul_sum] using
        congrArg₂ (fun a b => a + l (k + 1) * b) (ih (k + 1 + 1)) (ih k)

/- Two steps between odd heights give one step of the contracted Jacobi operator. -/
private theorem step_sq_odd (l : ℕ → R) (f : ℕ → R) (j : ℕ) :
    (step l ^ 2) f (2 * j + 1) = jac (oddB l) (oddL l) (fun h ↦ f (2 * h + 1)) j := by
  cases j with
  | zero =>
    change f 3 + l 2 * f 1 + l 1 * (f 1 + 0) = f 3 + (l 1 + l 2) * f 1 + 0
    ring
  | succ k =>
    change f (2 * k + 5) + l (2 * k + 4) * f (2 * k + 3) +
        l (2 * k + 3) * (f (2 * k + 3) + l (2 * k + 2) * f (2 * k + 1)) =
      f (2 * k + 5) + (l (2 * k + 3) + l (2 * k + 4)) * f (2 * k + 3) +
        (l (2 * k + 2) * l (2 * k + 3)) * f (2 * k + 1)
    ring

/- Removing the mandatory outer steps contracts the shifted moment, with weight `l 1`. -/
private theorem shift_eq_contracted (l : ℕ → R) (r : ℕ) :
    (step l ^ (2 * (r + 1))) (initial (R := R)) 0 =
      l 1 * (jac (oddB l) (oddL l) ^ r) initial 0 := by
  have iter (n : ℕ) (f : ℕ → R) (j : ℕ) : (step l ^ (2 * n)) f (2 * j + 1) =
      (jac (oddB l) (oddL l) ^ n) (fun h ↦ f (2 * h + 1)) j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, mul_apply_eq_comp,
        step_sq_odd, pow_succ' (jac _ _), mul_apply_eq_comp]
      simp_rw [ih]
  have first : (fun j ↦ (step l initial) (2 * j + 1)) = l 1 • (initial : ℕ → R) := by
    funext j
    cases j <;> simp [step, initial, Nat.mul_succ, Pi.smul_apply]
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ' _ (2 * r + 1),
    pow_succ _ (2 * r), mul_apply_eq_comp, mul_apply_eq_comp]
  change (step l ^ (2 * r)) (step l initial) (2 * 0 + 1) + 0 = _
  rw [add_zero, iter, first, map_smul]
  rfl

private noncomputable def jacobiPoly (b l : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => X - C (b 0)
  | k + 2 => (X - C (b (k + 1))) * jacobiPoly b l (k + 1) - C (l (k + 1)) * jacobiPoly b l k

/-- **Odd-height recurrence polynomials.**

Let $\beta_j=\lambda_{2j+1}+\lambda_{2j+2}$ and $\gamma_j=\lambda_{2j}\lambda_{2j+1}$.
The monic polynomials are $o_0=1$, $o_1=X-\beta_0$, and
$o_{j+1}=(X-\beta_j)o_j-\gamma_j o_{j-1}$ for $j\ge1$.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*,
Monatshefte für Mathematik 187 (2018), no. 1, 125–145
([DOI](https://doi.org/10.1007/s00605-017-1082-6)), read in
[arXiv:1704.03539v1, §4.7, Prop. 2(ii), p. 6](https://arxiv.org/pdf/1704.03539v1#page=6).
The recurrence is stated there for the odd subsequence in Eq. (20). -/
@[expose] public noncomputable def oddPolynomial (l : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => X - C (l 1 + l 2)
  | k + 2 => (X - C (l (2 * (k + 1) + 1) + l (2 * (k + 1) + 2))) * oddPolynomial l (k + 1) -
      C (l (2 * (k + 1)) * l (2 * (k + 1) + 1)) * oddPolynomial l k

private lemma oddPolynomial_eq (l : ℕ → R) (i : ℕ) :
    oddPolynomial l i = jacobiPoly (oddB l) (oddL l) i := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i h₀ h₁ => simp only [oddPolynomial, jacobiPoly, h₀, h₁, oddB, oddL]

private lemma jacobiPoly_monic [Nontrivial R] (b l : ℕ → R) :
    ∀ i, (jacobiPoly b l i).IsMonicOfDegree i
  | 0 => by simp [jacobiPoly]
  | 1 => isMonicOfDegree_X_sub_one (b 0)
  | k + 2 => by
    rw [jacobiPoly]
    have h : ((X - C (b (k + 1))) * jacobiPoly b l (k + 1)).IsMonicOfDegree (k + 2) := by
      simpa only [Nat.one_add] using
        (isMonicOfDegree_X_sub_one (b (k + 1))).mul (jacobiPoly_monic b l (k + 1))
    apply h.sub
    calc
      _ ≤ (jacobiPoly b l k).natDegree := natDegree_C_mul_le ..
      _ = k := (jacobiPoly_monic b l k).natDegree_eq
      _ < k + 2 := by omega

private noncomputable abbrev evalJac (b l : ℕ → R) (p : R[X]) := aeval (jac b l) p

private lemma evalJac_shift (b l : ℕ → R) (c : R) (g : ℕ → R) (h : ℕ) :
    evalJac b l (X - C c) g h = jac b l g h - c * g h := by
  simp only [evalJac, map_sub, aeval_X, aeval_C]
  rfl

-- In the zeroth row, the lower-height and level terms cancel against the recurrence.
private lemma jacobiPoly_row (b l : ℕ → R) (i : ℕ) (g : ℕ → R) :
    evalJac b l (jacobiPoly b l i) g 0 = g i := by
  induction i using Nat.twoStepInduction generalizing g with
  | zero => simp [jacobiPoly, evalJac]
  | one => simp [jacobiPoly, jac]
  | more k ih₀ ih₁ =>
    rw [jacobiPoly, mul_comm (X - C _) (jacobiPoly b l (k + 1))]
    rw [evalJac, map_sub, map_mul, map_mul, aeval_C]
    change evalJac b l (jacobiPoly b l (k + 1)) (evalJac b l (X - C _) g) 0 -
      l (k + 1) * evalJac b l (jacobiPoly b l k) g 0 = _
    rw [ih₀, ih₁, evalJac_shift]
    change g (k + 2) + b (k + 1) * g (k + 1) + l (k + 1) * g k - _ - _ = _
    ring

-- In the zeroth column, only the newest height survives, gaining its departure weight.
private lemma jacobiPoly_col (b l : ℕ → R) (j h : ℕ) :
    evalJac b l (jacobiPoly b l j) (initial (R := R)) h =
      if h = j then ∏ k ∈ range j, l (k + 1) else 0 := by
  induction j using Nat.twoStepInduction generalizing h with
  | zero => simp [jacobiPoly, evalJac, initial]
  | one =>
    rw [jacobiPoly, evalJac_shift]
    cases h with
    | zero => simp [jac, initial]
    | succ s => cases s <;> simp [jac, initial]
  | more j ih₀ ih₁ =>
    rw [jacobiPoly, evalJac, map_sub, map_mul, map_mul, aeval_C]
    change evalJac b l (X - C (b (j + 1))) (evalJac b l (jacobiPoly b l (j + 1)) initial) h -
      l (j + 1) * evalJac b l (jacobiPoly b l j) initial h = _
    rw [evalJac_shift, ih₀]
    cases h with
    | zero => cases j <;> simp [jac, ih₁]
    | succ s =>
      simp only [jac, LinearMap.coe_mk, AddHom.coe_mk, ih₁, Nat.add_right_cancel_iff]
      split_ifs <;> first | omega | (subst_vars; simp_all [prod_range_succ, mul_comm])

-- Truncated coefficient sums are exact when the truncation exceeds the degree.
private lemma evalJac_coeff {N : ℕ} (b l : ℕ → R) (p : R[X]) (hp : p.natDegree < N) :
    evalJac b l p = ∑ i : Fin N, p.coeff i.val • jac b l ^ i.val := by
  classical
  have hm := congrArg (aeval (jac b l)) (p.as_sum_range_C_mul_X_pow' hp)
  rw [map_sum] at hm
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i • jac b l ^ i) N]
  refine hm.trans (sum_congr rfl fun i _ ↦ ?_)
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma jacobiPairing {N : ℕ} (b l : ℕ → R) (p q : R[X])
    (hp : p.natDegree < N) (hq : q.natDegree < N) :
    evalJac b l p (evalJac b l q initial) 0 =
      ∑ j : Fin N, (∑ i : Fin N, p.coeff i.val * ((jac b l ^ (i.val + j.val)) initial) 0) *
        q.coeff j.val := by
  classical
  have he : evalJac b l q initial = ∑ j : Fin N, q.coeff j.val • (jac b l ^ j.val) initial := by
    rw [evalJac_coeff b l q hq, LinearMap.sum_apply]
    rfl
  rw [he, map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, evalJac_coeff b l p hp,
    LinearMap.sum_apply, Finset.sum_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  rfl

/- The coefficient rows of the monic Jacobi recurrence diagonalize the Hankel matrix of moments.
No invertibility of the departure weights is required. -/
private theorem jacobi_congruence [Nontrivial R] (b l : ℕ → R) (n : ℕ) :
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      of fun i j ↦ (jacobiPoly b l i.val).coeff j.val
    Q.IsLowerTriangular ∧ (∀ i, Q i i = 1) ∧ Q.det = 1 ∧
        Q * Matrix.hankelFin (n + 1) (fun r ↦ ((jac b l) ^ r) (initial (R := R)) 0) * Qᵀ =
          Matrix.diagonal (fun i ↦ ∏ k ∈ Finset.range i.val, l (k + 1)) := by
  classical
  intro Q
  have hdeg (i : ℕ) := (jacobiPoly_monic b l i).natDegree_eq
  have htri : Q.IsLowerTriangular := by
    intro i j hij
    apply coeff_eq_zero_of_natDegree_lt
    rwa [hdeg]
  have hdiag (i : Fin (n + 1)) : Q i i = 1 := by
    simpa only [Q, of_apply, hdeg] using (jacobiPoly_monic b l i.val).monic.coeff_natDegree
  refine ⟨htri, hdiag, ?_, ?_⟩
  · rw [det_of_isLowerTriangular _ htri]
    exact prod_eq_one fun i _ ↦ hdiag i
  · ext i j
    have hd (k : Fin (n + 1)) : (jacobiPoly b l k.val).natDegree < n + 1 := by
      simpa only [hdeg] using k.isLt
    change (∑ v : Fin (n + 1), (∑ u : Fin (n + 1), (jacobiPoly b l i.val).coeff u.val *
      ((jac b l ^ (u.val + v.val)) initial) 0) * (jacobiPoly b l j.val).coeff v.val) = _
    rw [← jacobiPairing b l _ _ (hd i) (hd j), jacobiPoly_row, jacobiPoly_col]
    by_cases h : i = j
    · subst j
      simp
    · have hn : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hn]

private lemma odd_product (l : ℕ → R) (i : ℕ) :
    l 1 * (∏ j ∈ range i, oddL l (j + 1)) = ∏ h ∈ range (2 * i + 1), l (h + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    rw [show 2 * (i + 1) + 1 = (2 * i + 1 + 1) + 1 by omega,
      Finset.prod_range_succ _ (2 * i + 1 + 1), Finset.prod_range_succ _ (2 * i + 1)]
    unfold oddL
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, mul_assoc]

/-- **Lower unitriangular congruence for shifted Dyck moments.**

Let $R$ be a nontrivial commutative ring. Give up-steps weight one and each down-step from
height $h$ weight $\lambda_h\in R$. Let $C_r$ be the total weight of Dyck excursions of length
$2r$, and set $H_{ij}=C_{i+j+1}$ for $0\le i,j\le n$. Write
$\beta_j=\lambda_{2j+1}+\lambda_{2j+2}$ and $\gamma_j=\lambda_{2j}\lambda_{2j+1}$. Define
$o_0=1$, $o_1=X-\beta_0$, and $o_{j+1}=(X-\beta_j)o_j-\gamma_j o_{j-1}$ for $j\ge1$.
Then the coefficient matrix $Q_{ij}=[X^j]o_i(X)$ is lower triangular, has diagonal entries one
and determinant one, and $QHQ^{\mathsf T}$ is diagonal with entry $\prod_{h=1}^{2i+1}\lambda_h$
at index $i$. No step weight is assumed invertible.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*,
Monatshefte für Mathematik 187 (2018), no. 1, 125–145
([DOI](https://doi.org/10.1007/s00605-017-1082-6)), read in
[arXiv:1704.03539v1, §4.7, Theorem 2(iii), p. 6](https://arxiv.org/pdf/1704.03539v1#page=6).
Theorem 2(iii) states the special Smith form over the universal integer polynomial ring. Its proof
uses Corollary 8(ii) and the odd recurrence of Proposition 2(ii); the general coefficient-matrix
congruence is [Eq. (6), p. 3](https://arxiv.org/pdf/1704.03539v1#page=3). The proof here uses the
two-step transfer and specializes the congruence to $R$. -/
public theorem shifted_hankel_congruence [Nontrivial R] (l : ℕ → R) (n : ℕ) :
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      of fun i j ↦ (oddPolynomial l i.val).coeff j.val
    Q.IsLowerTriangular ∧ (∀ i, Q i i = 1) ∧ Q.det = 1 ∧
        Q * hankelFin (n + 1) (fun r ↦ moment l (r + 1)) * Qᵀ =
          diagonal (fun i ↦ ∏ h ∈ range (2 * i.val + 1), l (h + 1)) := by
  simp only [oddPolynomial_eq]
  obtain ⟨htri, hd, hdet, hgram⟩ := jacobi_congruence (oddB l) (oddL l) n
  refine ⟨htri, hd, hdet, ?_⟩
  have hH : hankelFin (n + 1) (fun r ↦ moment l (r + 1)) = l 1 • hankelFin (n + 1)
      (fun r ↦ (jac (oddB l) (oddL l) ^ r) initial 0) := by
    ext i j
    exact (moment_eq_step l _).trans (shift_eq_contracted l _)
  rw [hH, Matrix.mul_smul, Matrix.smul_mul, hgram, ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  exact odd_product l i.val

end ShiftedDyck
