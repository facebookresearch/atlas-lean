/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# Sum of expectations over distinct tuples of points

For a prime `p`, `f ∈ ℤ[x, y]` with no singular point on `C_f(𝔽_p)` and `k ≥ 1`,
the sum over the distinct `k`-tuples of points of the common lift count divided by `p²`
equals the rank-two tuple count divided by `p²` plus the rank-one tuple count divided by `p`
(`MetaMathlibExt.sum_expectation_distinct_tuples_eq`). The points of `C_f(𝔽_p)`
(`MetaMathlibExt.valuationCurvePoints`), the valuation rows
(`MetaMathlibExt.valuationRow`), the distinct tuples
(`MetaMathlibExt.valuationDistinctTuples`), the rank-two and rank-one tuple counts
(`MetaMathlibExt.valuationRankTwoTupleCount`, `MetaMathlibExt.valuationRankOneTupleCount`)
and the common lift count (`MetaMathlibExt.valuationCommonLiftCount`) move here with the
proof.

Statements from Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for
a Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82.

`ν_p(v) > 1` is written `p² ∣ v` (so `v = 0` has valuation `> 1`). A polynomial
`f ∈ ℤ[x, y]` is an `MvPolynomial (Fin 2) ℤ` evaluated at `![x, y]`,
with partial derivatives `f_x = pderiv 0 f`, `f_y = pderiv 1 f`; a point of `C_f(𝔽_p)` is a pair
`0 ≤ r, s < p` with `p ∣ f(r, s)`, and its lifts are `(r + kp, s + lp)`, `0 ≤ k, l < p`.

Section 3 onwards: the paper's random variables live on the uniform probability space
`(k, l) ∈ 𝔽_p²`, so an expectation or probability is a count over `range p ×ˢ range p` divided by
`p²`.
-/

namespace MetaMathlibExt

@[expose] public section


/-- **Points of $C_f(\mathbb{F}_p)$.** For $f \in \mathbb{Z}[x, y]$ and a natural number $p$,
$C_f(\mathbb{F}_p)$ is the set of pairs $(r, s)$ of natural numbers with $r, s < p$ such that $p$
divides $f(r, s)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1 (definition of
`C_f(𝔽_p)` and `m = |C_f(𝔽_p)|`). -/
public noncomputable def valuationCurvePoints (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) :
    Finset (ℕ × ℕ) := by
  classical exact
    (Finset.range p ×ˢ Finset.range p).filter fun rs : ℕ × ℕ =>
      (p : ℤ) ∣ MvPolynomial.eval ![(rs.1 : ℤ), rs.2] f

/-- **Valuation row of a point.** For $f \in \mathbb{Z}[x, y]$ with partial derivatives $f_x$ and
$f_y$, a natural number $p$ and a pair $(r, s)$ of natural numbers, the valuation row at $(r, s)$
is the vector $(f_x(r, s), f_y(r, s), q)$ reduced modulo $p$, an element of
$(\mathbb{Z}/p\mathbb{Z})^3$, where $q$ is $f(r, s)/p$ rounded down ($q = 0$ when $p = 0$).
These are the rows of the matrix in the paper's eq. (2); when $p$ divides $f(r, s)$, the
division by $p$ is exact.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1, eq. (2). -/
public noncomputable def valuationRow (f : MvPolynomial (Fin 2) ℤ) (p : ℕ) (rs : ℕ × ℕ) :
    Fin 3 → ZMod p :=
  ![((MvPolynomial.eval ![(rs.1 : ℤ), rs.2] (MvPolynomial.pderiv 0 f) : ℤ) : ZMod p),
    ((MvPolynomial.eval ![(rs.1 : ℤ), rs.2] (MvPolynomial.pderiv 1 f) : ℤ) : ZMod p),
    ((MvPolynomial.eval ![(rs.1 : ℤ), rs.2] f / p : ℤ) : ZMod p)]

/-- **Distinct $k$-tuples of points of $C_f(\mathbb{F}_p)$.** For $f \in \mathbb{Z}[x, y]$ and
natural numbers $p$ and $k$, let $C_f(\mathbb{F}_p)$ be the set of pairs $(r, s)$ of natural
numbers with $r, s < p$ such that $p$ divides $f(r, s)$. The distinct $k$-tuples of points of
$C_f(\mathbb{F}_p)$ are the $k$-tuples $(P_1, \dots, P_k)$ with every $P_i$ in $C_f(\mathbb{F}_p)$
and $P_i \ne P_j$ for $i \ne j$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1 (definition of
`m_k(f, p)`) and Section 3 (sums over `l₁ ≠ l₂ ≠ ⋯ ≠ l_k`). -/
public noncomputable def valuationDistinctTuples (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ) :
    Finset (Fin k → ℕ × ℕ) := by
  classical exact
    (Fintype.piFinset fun _ : Fin k => valuationCurvePoints f p).filter Function.Injective

/-- **Rank-two tuple count $m_k(f, p)$.** For $f \in \mathbb{Z}[x, y]$ and natural numbers $p$
and $k$, let $C_f(\mathbb{F}_p)$ be the set of pairs $(r, s)$ of natural numbers with $r, s < p$
such that $p$ divides $f(r, s)$. Then $m_k(f, p)$ is the number of $k$-tuples
$P = (P_1, \dots, P_k)$ of pairwise distinct points of $C_f(\mathbb{F}_p)$ such that the
$k \times 3$ matrix $B_k(P)$ over $\mathbb{Z}/p\mathbb{Z}$ whose $i$-th row is the valuation row
at $P_i$ has rank $2$ and the $k \times 2$ submatrix of its first two columns also has
rank $2$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 1 (definition of
`m_k(f, p)` after eq. (2)). -/
public noncomputable def valuationRankTwoTupleCount (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ) :
    ℕ := by
  classical exact
    ((valuationDistinctTuples f p k).filter fun P =>
      (Matrix.of fun i j => valuationRow f p (P i) j).rank = 2 ∧
        (Matrix.of fun i (j : Fin 2) => valuationRow f p (P i) j.castSucc).rank = 2).card

/-- **Rank-one tuple count $o_k(f, p)$.** For $f \in \mathbb{Z}[x, y]$ and natural numbers $p$
and $k$, let $C_f(\mathbb{F}_p)$ be the set of pairs $(r, s)$ of natural numbers with $r, s < p$
such that $p$ divides $f(r, s)$. Then $o_k(f, p)$ is the number of $k$-tuples
$P = (P_1, \dots, P_k)$ of pairwise distinct points of $C_f(\mathbb{F}_p)$ such that the
$k \times 3$ matrix $B_k(P)$ over $\mathbb{Z}/p\mathbb{Z}$ whose $i$-th row is the valuation row
at $P_i$ has rank $1$ and the first two columns of $B_k(P)$ are not both zero.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 3 (definition of
`o_k(f, p)` before Proposition 6). -/
public noncomputable def valuationRankOneTupleCount (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ) :
    ℕ := by
  classical exact
    ((valuationDistinctTuples f p k).filter fun P =>
      (Matrix.of fun i j => valuationRow f p (P i) j).rank = 1 ∧
        (Matrix.of fun i (j : Fin 2) => valuationRow f p (P i) j.castSucc) ≠ 0).card

/-- **Common lift count.** Let $f \in \mathbb{Z}[x, y]$, let $p$ and $k$ be natural numbers and
let $P = ((r_1, s_1), \dots, (r_k, s_k))$ be a $k$-tuple of pairs of natural numbers. The common
lift count of $P$ is the number of pairs $(a, b)$ of natural numbers with $a, b < p$ such that
$p^2$ divides $f(r_i + ap, s_i + bp)$ for every $i$.

For a prime $p$ this says that every lift $(r_i + ap, s_i + bp)$ has $p$-adic valuation of $f$
greater than $1$ (a zero value counts as valuation greater than $1$); divided by $p^2$, the count
is the probability of this event for a uniformly random $(a, b) \in \mathbb{F}_p^2$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Section 3 (definition of the
indicator random variables `Y_{x,y}`). -/
public noncomputable def valuationCommonLiftCount (f : MvPolynomial (Fin 2) ℤ) (p k : ℕ)
    (P : Fin k → ℕ × ℕ) : ℕ := by
  classical exact
    ((Finset.range p ×ˢ Finset.range p).filter fun kl : ℕ × ℕ => ∀ i,
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![((P i).1 : ℤ) + kl.1 * p, ((P i).2 : ℤ) + kl.2 * p] f).card

/-- The linear terms of a lift account for its change in value up to a multiple of `p²`. -/
private lemma exists_eval_lift_remainder (f : MvPolynomial (Fin 2) ℤ) (r s k l p : ℤ) :
    ∃ q : ℤ, MvPolynomial.eval ![r + k * p, s + l * p] f = MvPolynomial.eval ![r, s] f +
      p * (k * MvPolynomial.eval ![r, s] (MvPolynomial.pderiv 0 f) +
        l * MvPolynomial.eval ![r, s] (MvPolynomial.pderiv 1 f)) + p ^ 2 * q := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by simp only [map_add, ha, hb]; ring⟩
  | mul_X f i ih =>
    obtain ⟨q, hq⟩ := ih
    let d := k * MvPolynomial.eval ![r, s] (MvPolynomial.pderiv 0 f) +
      l * MvPolynomial.eval ![r, s] (MvPolynomial.pderiv 1 f)
    refine ⟨q * ![r + k * p, s + l * p] i + d * ![k, l] i, ?_⟩
    fin_cases i <;> simp [d, hq] <;> ring

/-- A lift is divisible by `p²` iff its linear part vanishes modulo `p`. -/
private lemma lift_iff {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 2) ℤ) (r s a b : ℕ)
    (c : ℤ) (hc : MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] f = (p : ℤ) * c) :
    (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![((r : ℤ)) + a * p, ((s : ℤ)) + b * p] f ↔
      (a : ZMod p) * MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 0 f) +
        (b : ZMod p) * MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 1 f) +
        (c : ZMod p) = 0 := by
  obtain ⟨q, hq⟩ := exists_eval_lift_remainder f r s a b p
  have hpp : p.Prime := Fact.out
  have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hmod : (p : ℤ) * ((a : ℤ) *
      MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 0 f) + (b : ℤ) *
      MvPolynomial.eval ![((r : ℤ)), ((s : ℤ))] (MvPolynomial.pderiv 1 f) + c) ≡
      MvPolynomial.eval ![((r : ℤ)) + a * p, ((s : ℤ)) + b * p] f [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd, hq, hc]
    exact ⟨q, by ring⟩
  rw [← hmod.dvd_iff, pow_two, mul_dvd_mul_iff_left hp₀, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

/-- The entries of the valuation matrices at a row. -/
private theorem valRow_apply {p : ℕ} (f : MvPolynomial (Fin 2) ℤ) {k : ℕ} (P : Fin k → ℕ × ℕ)
    (B : Matrix (Fin k) (Fin 3) (ZMod p)) (C : Matrix (Fin k) (Fin 2) (ZMod p))
    (hB : B = Matrix.of fun i j => valuationRow f p (P i) j)
    (hC : C = Matrix.of fun i (j : Fin 2) => valuationRow f p (P i) j.castSucc) (i : Fin k) :
    B i 0 = ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) :
      ℤ) : ZMod p) ∧
    B i 1 = ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) :
      ℤ) : ZMod p) ∧
    B i 2 = ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f / (p : ℤ) : ℤ) :
      ZMod p) ∧
    C i 0 = ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) :
      ℤ) : ZMod p) ∧
    C i 1 = ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) :
      ℤ) : ZMod p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hB]; rfl
  · rw [hC, Matrix.of_apply, Fin.castSucc_zero]; rfl
  · rw [hC, Matrix.of_apply, Fin.castSucc_one]; rfl

/-- A nonzero matrix has rank at least one. -/
private theorem one_le_rank_of_ne_zero {m n : Type*} [Fintype n] {p : ℕ} [Fact p.Prime]
    {A : Matrix m n (ZMod p)} (hA : A ≠ 0) : 1 ≤ A.rank := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j => by simpa using h i j)
  have hdet : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simpa using hij
  have h1 : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  calc 1 = (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).rank := h1.symm
    _ ≤ A.rank := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)

/-- The column space only grows when a column is added. -/
private theorem range_le_of_submatrix {k : ℕ} {p : ℕ}
    {B : Matrix (Fin k) (Fin 3) (ZMod p)} {C : Matrix (Fin k) (Fin 2) (ZMod p)}
    (hCB : C = B.submatrix id Fin.castSucc) :
    LinearMap.range C.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  have c0 : ∀ i, C i 0 = B i 0 := fun i => by
    rw [hCB, Matrix.submatrix_apply, Fin.castSucc_zero]; rfl
  have c1 : ∀ i, C i 1 = B i 1 := fun i => by
    rw [hCB, Matrix.submatrix_apply, Fin.castSucc_one]; rfl
  intro y hy
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  rw [LinearMap.mem_range]
  refine ⟨![x 0, x 1, 0], ?_⟩
  rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
    Fin.sum_univ_two]
  have e0 : (![x 0, x 1, 0] : Fin 3 → ZMod p) 0 = x 0 := rfl
  have e1 : (![x 0, x 1, 0] : Fin 3 → ZMod p) 1 = x 1 := rfl
  have e2 : (![x 0, x 1, 0] : Fin 3 → ZMod p) 2 = 0 := rfl
  rw [e0, e1, e2, c0, c1]
  ring

open scoped Matrix in
/-- A solvable system has equal ranks for the matrix and its augmentation. -/
private theorem rank_eq_of_exists_mulVec_eq {k : ℕ} {p : ℕ}
    {B : Matrix (Fin k) (Fin 3) (ZMod p)} {C : Matrix (Fin k) (Fin 2) (ZMod p)}
    (hCB : C = B.submatrix id Fin.castSucc) (d : Fin k → ZMod p) (hd : d = B.col 2)
    (v : Fin 2 → ZMod p) (hv : C *ᵥ v = -d) : B.rank = C.rank := by
  have hCle := range_le_of_submatrix hCB
  have hv_neg : C.mulVecLin (-v) = d := by
    rw [map_neg, Matrix.mulVecLin_apply, hv, neg_neg]
  have c0 : ∀ i, C i 0 = B i 0 := fun i => by
    rw [hCB, Matrix.submatrix_apply, Fin.castSucc_zero]; rfl
  have c1 : ∀ i, C i 1 = B i 1 := fun i => by
    rw [hCB, Matrix.submatrix_apply, Fin.castSucc_one]; rfl
  have dd : ∀ i, d i = B i 2 := fun i => by rw [hd]; rfl
  have hCge : LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin := by
    intro y hy
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hy
    have e : B.mulVecLin w = C.mulVecLin (fun j => w j.castSucc) + w 2 • d := by
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
        Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.castSucc_zero, Fin.castSucc_one, c0, c1, dd]
      ring
    have hsmul : w 2 • d ∈ LinearMap.range C.mulVecLin :=
      LinearMap.mem_range.mpr ⟨w 2 • (-v), by rw [map_smul, hv_neg]⟩
    rw [← hw, e]
    exact add_mem (LinearMap.mem_range.mpr ⟨_, rfl⟩) hsmul
  have hrr : LinearMap.range B.mulVecLin = LinearMap.range C.mulVecLin :=
    le_antisymm hCge hCle
  rw [← Matrix.finrank_range_mulVecLin B, ← Matrix.finrank_range_mulVecLin C, hrr]

open scoped Matrix in
/-- Equal ranks for a matrix and its augmentation give a solution. -/
private theorem exists_mulVec_eq_of_rank_eq {k : ℕ} {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin k) (Fin 3) (ZMod p)} {C : Matrix (Fin k) (Fin 2) (ZMod p)}
    (hCB : C = B.submatrix id Fin.castSucc) (d : Fin k → ZMod p) (hd : d = B.col 2)
    (h : B.rank = C.rank) : ∃ v, C *ᵥ v = -d := by
  have hCle := range_le_of_submatrix hCB
  have hrr : LinearMap.range C.mulVecLin = LinearMap.range B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hCle (by
      simpa only [Matrix.finrank_range_mulVecLin] using h.symm)
  have hdB : d ∈ LinearMap.range B.mulVecLin := by
    rw [LinearMap.mem_range]
    refine ⟨Pi.single 2 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, ← hd]
  rw [← hrr] at hdB
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hdB
  exact ⟨-v, by rw [← Matrix.mulVecLin_apply, map_neg, hv]⟩

open scoped Matrix in
/-- A solvable system in two variables has `p ^ (2 - rank)` solutions. -/
private theorem card_sol_eq_pow {k : ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    (C : Matrix (Fin k) (Fin 2) (ZMod p)) (e : Fin k → ZMod p) (v₀ : Fin 2 → ZMod p)
    (hv₀ : C *ᵥ v₀ = e) :
    (Finset.univ.filter (fun v : Fin 2 → ZMod p => C *ᵥ v = e)).card = p ^ (2 - C.rank) := by
  let : Fintype { v : Fin 2 → ZMod p // C *ᵥ v = e } := Subtype.fintype _
  let : Fintype ↥(LinearMap.ker C.mulVecLin) := Fintype.ofFinite _
  have hsub : (Finset.univ.filter (fun v : Fin 2 → ZMod p => C *ᵥ v = e)).card =
      Fintype.card { v : Fin 2 → ZMod p // C *ᵥ v = e } := (Fintype.card_subtype _).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hrank : C.rank = Module.finrank (ZMod p) ↥(LinearMap.range C.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin C).symm
  have hker : Module.finrank (ZMod p) ↥(LinearMap.ker C.mulVecLin) = 2 - C.rank := by omega
  let σ : { v : Fin 2 → ZMod p // C *ᵥ v = e } ≃ ↥(LinearMap.ker C.mulVecLin) :=
    { toFun := fun v => ⟨v.1 - v₀, by
        rw [LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, v.2,
          hv₀]
        exact sub_self _⟩,
      invFun := fun w => ⟨w.1 + v₀, by
        rw [← Matrix.mulVecLin_apply, map_add, LinearMap.mem_ker.mp w.2, zero_add,
          Matrix.mulVecLin_apply, hv₀]⟩,
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _),
      right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _) }
  rw [hsub]
  calc Fintype.card { v : Fin 2 → ZMod p // C *ᵥ v = e }
      = Fintype.card ↥(LinearMap.ker C.mulVecLin) := Fintype.card_congr σ
    _ = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) ↥(LinearMap.ker C.mulVecLin) :=
        Module.card_eq_pow_finrank
    _ = p ^ (2 - C.rank) := by rw [ZMod.card, hker]

open scoped Matrix in
/-- The common lift count is the number of solutions of the linear system. -/
private theorem commonLiftCount_eq_card_sol {p : ℕ} [NeZero p] (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ) {k : ℕ} (P : Fin k → ℕ × ℕ)
    (hP : ∀ i, (P i).1 < p ∧ (P i).2 < p ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f)
    (B : Matrix (Fin k) (Fin 3) (ZMod p)) (C : Matrix (Fin k) (Fin 2) (ZMod p))
    (hB : B = Matrix.of fun i j => valuationRow f p (P i) j)
    (hC : C = Matrix.of fun i (j : Fin 2) => valuationRow f p (P i) j.castSucc) :
    valuationCommonLiftCount f p k P =
      (Finset.univ.filter (fun v : Fin 2 → ZMod p => C *ᵥ v = -B.col 2)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have r0 : ∀ i, B i 0 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).1
  have r1 : ∀ i, B i 1 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.1
  have r2 : ∀ i, B i 2 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f / (p : ℤ) : ℤ) : ZMod p) :=
    fun i => (valRow_apply f P B C hB hC i).2.2.1
  have c0 : ∀ i, C i 0 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.2.2.1
  have c1 : ∀ i, C i 1 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.2.2.2
  have cb0 : ∀ i, C i 0 = B i 0 := fun i => (c0 i).trans (r0 i).symm
  have cb1 : ∀ i, C i 1 = B i 1 := fun i => (c1 i).trans (r1 i).symm
  have dd : ∀ i, B.col 2 i = B i 2 := fun i => Matrix.col_apply B 2 i
  have hdiv : ∀ i, MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f =
      (p : ℤ) * (MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f / (p : ℤ)) := by
    intro i
    have h := (hP i).2.2
    rw [mul_comm]
    exact (Int.ediv_mul_cancel h).symm
  have hlift : ∀ (i : Fin k) (a b : ℕ),
      ((p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(((P i).1 : ℤ)) + a * p, (((P i).2 : ℤ)) + b * p] f) ↔
        (a : ZMod p) * B i 0 + (b : ZMod p) * B i 1 + B i 2 = 0 := by
    intro i a b
    have h2 := lift_iff f (P i).1 (P i).2 a b _ (hdiv i)
    rw [← r0 i, ← r1 i, ← r2 i] at h2
    exact h2
  have hmem : ∀ kl ∈ (Finset.range p ×ˢ Finset.range p).filter (fun kl : ℕ × ℕ => ∀ i,
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval ![(((P i).1 : ℤ)) + kl.1 * p, (((P i).2 : ℤ)) + kl.2 * p] f),
      C *ᵥ ![(kl.1 : ZMod p), (kl.2 : ZMod p)] = -B.col 2 := by
    intro kl hkl
    rw [Finset.mem_filter] at hkl
    funext i
    have hi := (hlift i kl.1 kl.2).mp (hkl.2 i)
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    have e0 : (![(kl.1 : ZMod p), (kl.2 : ZMod p)] : Fin 2 → ZMod p) 0 = (kl.1 : ZMod p) := rfl
    have e1 : (![(kl.1 : ZMod p), (kl.2 : ZMod p)] : Fin 2 → ZMod p) 1 = (kl.2 : ZMod p) := rfl
    rw [e0, e1]
    simp only [Pi.neg_apply]
    rw [cb0 i, cb1 i, dd i, eq_neg_iff_add_eq_zero]
    linear_combination hi
  have hback : ∀ v : Fin 2 → ZMod p, C *ᵥ v = -B.col 2 → ((v 0).val, (v 1).val) ∈
      (Finset.range p ×ˢ Finset.range p).filter (fun kl : ℕ × ℕ => ∀ i, (p : ℤ) ^ 2 ∣
        MvPolynomial.eval ![(((P i).1 : ℤ)) + kl.1 * p, (((P i).2 : ℤ)) + kl.2 * p] f) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, fun i => ?_⟩
    rw [hlift i _ _]
    have hx := congrFun hv i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at hx
    simp only [Pi.neg_apply] at hx
    rw [cb0 i, cb1 i, dd i, ← ZMod.natCast_zmod_val (v 0), ← ZMod.natCast_zmod_val (v 1)] at hx
    linear_combination hx
  unfold valuationCommonLiftCount
  refine Finset.card_bij (fun kl _ => ![(kl.1 : ZMod p), (kl.2 : ZMod p)]) ?_ ?_ ?_
  · intro kl hkl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem kl hkl⟩
  · intro a₁ ha₁ a₂ ha₂ h
    have h0 : ((a₁.1 : ℕ) : ZMod p) = ((a₂.1 : ℕ) : ZMod p) := congrFun h 0
    have h1 : ((a₁.2 : ℕ) : ZMod p) = ((a₂.2 : ℕ) : ZMod p) := congrFun h 1
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha₁ ha₂
    obtain ⟨⟨ha11, ha12⟩, -⟩ := ha₁
    obtain ⟨⟨ha21, ha22⟩, -⟩ := ha₂
    have g1 : a₁.1 = a₂.1 := by
      have hval := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt ha11, ZMod.val_natCast_of_lt ha21] at hval
    have g2 : a₁.2 = a₂.2 := by
      have hval := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt ha12, ZMod.val_natCast_of_lt ha22] at hval
    exact Prod.ext_iff.mpr ⟨g1, g2⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨((b 0).val, (b 1).val), hback b hb.2, ?_⟩
    change ![(((b 0).val : ℕ) : ZMod p), (((b 1).val : ℕ) : ZMod p)] = b
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ext j
    fin_cases j <;> rfl

open scoped Matrix in
/-- A distinct tuple contributes `1`, `p` or `0` according to the ranks. -/
private theorem classify_tuple {p : ℕ} (hp : p.Prime) (f : MvPolynomial (Fin 2) ℤ)
    (hns : ∀ r < p, ∀ s < p, (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] f →
      ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f)))
    {k : ℕ} (hk : 1 ≤ k) (P : Fin k → ℕ × ℕ)
    (B : Matrix (Fin k) (Fin 3) (ZMod p)) (C : Matrix (Fin k) (Fin 2) (ZMod p))
    (hB : B = Matrix.of fun i j => valuationRow f p (P i) j)
    (hC : C = Matrix.of fun i (j : Fin 2) => valuationRow f p (P i) j.castSucc)
    (hP : P ∈ valuationDistinctTuples f p k) :
    (valuationCommonLiftCount f p k P = 1 ∧ (B.rank = 2 ∧ C.rank = 2) ∧
      ¬ (B.rank = 1 ∧ C ≠ 0)) ∨
    (valuationCommonLiftCount f p k P = p ∧ (B.rank = 1 ∧ C ≠ 0) ∧
      ¬ (B.rank = 2 ∧ C.rank = 2)) ∨
    (valuationCommonLiftCount f p k P = 0 ∧ ¬ (B.rank = 2 ∧ C.rank = 2) ∧
      ¬ (B.rank = 1 ∧ C ≠ 0)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold valuationDistinctTuples at hP
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hP
  have hmem := hP.1
  have hpt : ∀ i, (P i).1 < p ∧ (P i).2 < p ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] f := by
    intro i
    have hi := hmem i
    unfold valuationCurvePoints at hi
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have hns_i : ∀ i, ¬ ((p : ℤ) ∣
      MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) ∧
      (p : ℤ) ∣ MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))]
        (MvPolynomial.pderiv 1 f)) :=
    fun i => hns _ (hpt i).1 _ (hpt i).2.1 (hpt i).2.2
  have r0 : ∀ i, B i 0 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).1
  have r1 : ∀ i, B i 1 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.1
  have c0 : ∀ i, C i 0 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 0 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.2.2.1
  have c1 : ∀ i, C i 1 =
      ((MvPolynomial.eval ![(((P i).1 : ℤ)), (((P i).2 : ℤ))] (MvPolynomial.pderiv 1 f) : ℤ) :
        ZMod p) := fun i => (valRow_apply f P B C hB hC i).2.2.2.2
  have hrow : ∀ i, B i 0 ≠ 0 ∨ B i 1 ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hns_i i ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((r0 i).symm.trans h.1),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((r1 i).symm.trans h.2)⟩
  obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hC0 : C ≠ 0 := by
    intro hC0
    have z0 : C i0 0 = 0 := by rw [hC0]; rfl
    have z1 : C i0 1 = 0 := by rw [hC0]; rfl
    have e0 : B i0 0 = 0 := (r0 i0).trans ((c0 i0).symm.trans z0)
    have e1 : B i0 1 = 0 := (r1 i0).trans ((c1 i0).symm.trans z1)
    rcases hrow i0 with h | h
    · exact h e0
    · exact h e1
  have hB0 : B ≠ 0 := by
    intro hB0
    have e0 : B i0 0 = 0 := by rw [hB0]; rfl
    have e1 : B i0 1 = 0 := by rw [hB0]; rfl
    rcases hrow i0 with h | h
    · exact h e0
    · exact h e1
  have rC : 1 ≤ C.rank := one_le_rank_of_ne_zero hC0
  have rB : 1 ≤ B.rank := one_le_rank_of_ne_zero hB0
  have rC2 : C.rank ≤ 2 := Matrix.rank_le_width C
  have hCB : C = B.submatrix id Fin.castSucc := by rw [hB, hC]; rfl
  have hle : C.rank ≤ B.rank := by
    rw [hCB]
    exact Matrix.rank_submatrix_le _ _ _
  have hN : valuationCommonLiftCount f p k P =
      (Finset.univ.filter (fun v : Fin 2 → ZMod p => C *ᵥ v = -B.col 2)).card :=
    commonLiftCount_eq_card_sol hp f P hpt B C hB hC
  by_cases hm : B.rank = 2 ∧ C.rank = 2
  · obtain ⟨hm1, hm2⟩ := hm
    obtain ⟨v₀, hv₀⟩ := exists_mulVec_eq_of_rank_eq hCB (B.col 2) rfl (hm1.trans hm2.symm)
    have hcard := card_sol_eq_pow C (-B.col 2) v₀ hv₀
    have hN1 : valuationCommonLiftCount f p k P = 1 := by
      rw [hN, hcard, hm2]
      simp
    exact Or.inl ⟨hN1, ⟨hm1, hm2⟩, by rintro ⟨h1, -⟩; omega⟩
  · by_cases ho : B.rank = 1
    · have rc1 : C.rank = 1 := by omega
      obtain ⟨v₀, hv₀⟩ := exists_mulVec_eq_of_rank_eq hCB (B.col 2) rfl (ho.trans rc1.symm)
      have hcard := card_sol_eq_pow C (-B.col 2) v₀ hv₀
      have hNp : valuationCommonLiftCount f p k P = p := by
        rw [hN, hcard, rc1]
        simp
      exact Or.inr (Or.inl ⟨hNp, ⟨ho, hC0⟩, hm⟩)
    · have hne : B.rank ≠ C.rank := by
        intro heq
        have h12 : B.rank = 1 ∨ B.rank = 2 := by omega
        rcases h12 with h1 | h2
        · exact ho h1
        · exact hm ⟨h2, heq.symm.trans h2⟩
      have hnex : ¬∃ v, C *ᵥ v = -B.col 2 := by
        rintro ⟨v, hv⟩
        exact hne (rank_eq_of_exists_mulVec_eq hCB (B.col 2) rfl v hv)
      have hN0 : valuationCommonLiftCount f p k P = 0 := by
        rw [hN, Finset.filter_false_of_mem (fun v _ hv => hnex ⟨v, hv⟩)]
        exact Finset.card_empty
      exact Or.inr (Or.inr ⟨hN0, hm, fun h => ho h.1⟩)

/-- A sum of `1`s, `p`s and `0`s splits by the two predicates. -/
private theorem sum_combine {α : Type*} (D : Finset α) (mP oP : α → Prop) [DecidablePred mP]
    [DecidablePred oP] (N : α → ℕ) (p : ℕ) (hp0 : (p : ℝ) ≠ 0)
    (h : ∀ P ∈ D, (N P = 1 ∧ mP P ∧ ¬oP P) ∨ (N P = p ∧ oP P ∧ ¬mP P) ∨
      (N P = 0 ∧ ¬mP P ∧ ¬oP P)) :
    ∑ P ∈ D, ((N P : ℝ) / (p : ℝ) ^ 2) =
      ((D.filter mP).card : ℝ) / (p : ℝ) ^ 2 + ((D.filter oP).card : ℝ) / (p : ℝ) := by
  have hp2 : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hper : ∀ P ∈ D, ((N P : ℝ) / (p : ℝ) ^ 2) =
      (if mP P then (1 : ℝ) else 0) / (p : ℝ) ^ 2 + (if oP P then (1 : ℝ) else 0) / (p : ℝ) := by
    intro P hP
    rcases h P hP with ⟨hN, hm, ho⟩ | ⟨hN, ho, hm⟩ | ⟨hN, hm, ho⟩
    · rw [hN]
      simp [ite_eq_left hm, ite_eq_right ho]
    · rw [hN]
      simp only [ite_eq_right hm, ite_eq_left ho, zero_div, zero_add]
      field_simp [hp0, hp2]
    · rw [hN]
      simp [ite_eq_right hm, ite_eq_right ho]
  have hmT : (∑ P ∈ D, (if mP P then (1 : ℝ) else 0) / (p : ℝ) ^ 2) =
      ((D.filter mP).card : ℝ) / (p : ℝ) ^ 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_boole]
  have hoT : (∑ P ∈ D, (if oP P then (1 : ℝ) else 0) / (p : ℝ)) =
      ((D.filter oP).card : ℝ) / (p : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_boole]
  calc ∑ P ∈ D, ((N P : ℝ) / (p : ℝ) ^ 2)
      = ∑ P ∈ D, ((if mP P then (1 : ℝ) else 0) / (p : ℝ) ^ 2 +
          (if oP P then (1 : ℝ) else 0) / (p : ℝ)) := Finset.sum_congr rfl hper
    _ = (∑ P ∈ D, (if mP P then (1 : ℝ) else 0) / (p : ℝ) ^ 2) +
          (∑ P ∈ D, (if oP P then (1 : ℝ) else 0) / (p : ℝ)) := Finset.sum_add_distrib
    _ = ((D.filter mP).card : ℝ) / (p : ℝ) ^ 2 + ((D.filter oP).card : ℝ) / (p : ℝ) := by
        rw [hmT, hoT]

/-- **Sum of expectations over distinct tuples of points.** Let $p$ be a prime, let
$f \in \mathbb{Z}[x, y]$ have partial derivatives $f_x$ and $f_y$, and let $C_f(\mathbb{F}_p)$
be the set of pairs of integers $0 \le r, s < p$ with $p \mid f(r, s)$. Suppose that no
$(r, s) \in C_f(\mathbb{F}_p)$ has $p \mid f_x(r, s)$ and $p \mid f_y(r, s)$, and let $k \ge 1$.
For a $k$-tuple $P$ of points of $C_f(\mathbb{F}_p)$, let $N(P)$ be the number of pairs
$(a, b)$ with $0 \le a, b < p$ such that $p^2 \mid f(r + ap, s + bp)$ for every point $(r, s)$
of $P$. Then
$$
\sum_P \frac{N(P)}{p^2} = \frac{m_k(f, p)}{p^2} + \frac{o_k(f, p)}{p},
$$
where $P$ runs over the $k$-tuples of pairwise distinct points of $C_f(\mathbb{F}_p)$. Here
$m_k(f, p)$ is the number of such $P$ whose matrix $B_k(P)$, with rows
$(f_x(r, s), f_y(r, s), f(r, s)/p)$ modulo $p$ at the points of $P$, has rank $2$ and whose first
two columns have rank $2$, and $o_k(f, p)$ is the number of such $P$ for which $B_k(P)$ has rank
$1$ and its first two columns are not both zero.

In the paper's notation the left side is $\sum_{l_1 \ne \dots \ne l_k} E[Y_{l_1} \cdots Y_{l_k}]$
(eq. (15)). The hypothesis is the paper's standing assumption of Section 3 at this $p$; its
proof uses it to rule out rank $0$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Proposition 6, eq. (15)
(`integers-2026-A82-prop-6`). -/
public theorem sum_expectation_distinct_tuples_eq {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial (Fin 2) ℤ)
    (hns : ∀ r < p, ∀ s < p, (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] f →
      ¬ ((p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 0 f) ∧
        (p : ℤ) ∣ MvPolynomial.eval ![(r : ℤ), s] (MvPolynomial.pderiv 1 f)))
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ P ∈ valuationDistinctTuples f p k, (valuationCommonLiftCount f p k P : ℝ) / (p : ℝ) ^ 2 =
      (valuationRankTwoTupleCount f p k : ℝ) / (p : ℝ) ^ 2 +
        (valuationRankOneTupleCount f p k : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcl := fun P hP => classify_tuple hp f hns hk P _ _ rfl rfl hP
  exact sum_combine _ _ _ _ _ hp0 hcl

end

end MetaMathlibExt
