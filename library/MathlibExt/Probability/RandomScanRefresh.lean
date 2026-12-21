/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import MathlibExt.LinearAlgebra.Matrix.Centering
import Mathlib.Tactic

/-!
# Spectrum of asynchronous coordinate refresh

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4, (12.22),
Lemma 12.12 and Corollary 12.13, pp. 169–171 (not read; unverified), for the random-scan kernel,
its weighted eigenvalues and its gap. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109. Vadhan treats simultaneous steps in a tensor product of regular
walks. The one-coordinate random-scan operation is different; its projectors, exact factors and
trace are calculated here.
-/

public section

namespace MathlibExt.Probability.RandomScan

open Finset Matrix MathlibExt.Combinatorics.SpectralExpander

variable {I : Type*} [Fintype I] [DecidableEq I] (A : I → Type*)
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
private abbrev W := (i : I) → A i
private abbrev Mat := Matrix (W A) (W A) ℝ
private noncomputable abbrev J (i : I) : Matrix (A i) (A i) ℝ :=
  fun _ _ ↦ (Fintype.card (A i) : ℝ)⁻¹
private noncomputable def H (i : I) : Matrix (A i) (A i) ℝ := Matrix.centering (A i)
omit [Fintype I] [DecidableEq I] in
private lemma H_def (i : I) : H A i = 1 - J A i := by
  ext x y; simp [H, J, Matrix.centering, Matrix.one_apply]
private abbrev box (M : (i : I) → Matrix (A i) (A i) ℝ) : Mat A := fun x y ↦ ∏ i, M i (x i) (y i)

/-- **Refresh one coordinate.** For a finite index set and finite coordinate alphabets
with decidable equalities, this row kernel samples coordinate $k$ uniformly from its alphabet,
including the previous value, and requires every other coordinate to stay fixed.

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4, (12.22),
pp. 169–171 (not read; unverified), for the one-coordinate kernel. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 p. 107 uses simultaneous moves. -/
@[expose] noncomputable def refresh (k : I) : Matrix ((i : I) → A i) ((i : I) → A i) ℝ :=
  fun x y ↦ ∏ i, if i = k then (Fintype.card (A i) : ℝ)⁻¹ else if x i = y i then 1 else 0

/-- **Random-scan matrix.** On a product of finite alphabets over a finite index set, all with
decidable equalities, for real weights $p$ this is $\sum_i p_i R_i$, where $R_i$ is `refresh`
of coordinate $i$. When the weights are nonnegative and sum to one, it is the transition matrix
that selects coordinate $i$ with probability $p_i$ and refreshes only it; zero weights are
allowed.

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4,
pp. 169–171 (not read; unverified), for the random-scan chain. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 p. 107 concerns the tensor product of walks, not this weighted sum of
coordinate operators. -/
@[expose] noncomputable def kernel (p : I → ℝ) := ∑ i, p i • refresh A i

/-- **Coordinate interaction projector.** On a finite product with finite nonempty alphabets
and decidable equalities, for a subset $S$ apply the local centering matrix $I-J_i$ in each
coordinate in $S$ and uniform averaging $J_i$ outside. The empty-sector matrix projects onto
constants. The product is entrywise across distinct coordinates, not matrix multiplication.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 separates uniform and centered directions in a tensor walk; the
subset-indexed refresh projectors are derived here. -/
@[expose] noncomputable def sector (S : Finset I) : Matrix ((i : I) → A i) ((i : I) → A i) ℝ :=
  fun x y ↦ ∏ i, if i ∈ S then (if x i = y i then 1 else 0) - (Fintype.card (A i) : ℝ)⁻¹
    else (Fintype.card (A i) : ℝ)⁻¹

private noncomputable abbrev R (k i : I) := if i = k then J A i else 1
private noncomputable abbrev E (S : Finset I) (i : I) := if i ∈ S then H A i else J A i
private lemma rf (k : I) : refresh A k = box A (R A k) := by
  ext x y; apply prod_congr rfl; intro i _; by_cases h : i = k <;> simp [R, h, J, Matrix.one_apply]
private lemma sf (S : Finset I) : sector A S = box A (E A S) := by
  ext x y; apply prod_congr rfl; intro i _
  by_cases h : i ∈ S <;> simp [E, H_def, h, J, Matrix.one_apply]
omit [∀ i, DecidableEq (A i)] in
private lemma bm (M N : (i : I) → Matrix (A i) (A i) ℝ) :
    box A M * box A N = box A (fun i ↦ M i * N i) := by
  ext x y; simp only [Matrix.mul_apply, box, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a ↦ M i (x i) a * N i a (y i))).symm
omit [DecidableEq I] [∀ i, Fintype (A i)] in
private lemma unitBox : box A (fun _ ↦ 1) = 1 := by
  ext x y; simp [box, Matrix.one_apply, prod_boole, funext_iff]
private lemma sym (S : Finset I) : (sector A S)ᵀ = sector A S := by
  ext x y; simp [sector, eq_comm]

variable [∀ i, Nonempty (A i)]
omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)] in
private lemma jj (i : I) : J A i * J A i = J A i := by
  ext x y; simp [Matrix.mul_apply, J, Fintype.card_ne_zero]
private lemma refresh_sector (k : I) (S : Finset I) : refresh A k * sector A S =
    if k ∈ S then 0 else sector A S := by
  rw [rf, sf, bm]; split_ifs with h
  · ext x y; apply prod_eq_zero (mem_univ k)
    simp [R, E, h, H_def, mul_sub, jj]
  · apply congrArg (box A); funext i; by_cases hi : i = k
    · subst i; simp [R, E, h, jj]
    · simp [R, hi]

/-- **Resolution of the identity by subsets.** In a finite product of finite nonempty alphabets
with decidable equalities, the sector matrices over all subsets sum to the identity, each is
idempotent, and the product of the matrices of two different subsets is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 concerns a two-factor tensor product. The full subset resolution
here is proved by factoring finite sums. -/
theorem resolution : (∑ S : Finset I, sector A S) = 1 ∧ ∀ S T : Finset I,
    sector A S * sector A T = if S = T then sector A S else 0 := by
  constructor
  · rw [← unitBox A]; ext x y; rw [Matrix.sum_apply]
    change _ = ∏ i, (1 : Matrix (A i) (A i) ℝ) (x i) (y i)
    have split i : (1 : Matrix (A i) (A i) ℝ) (x i) (y i) =
        H A i (x i) (y i) + J A i (x i) (y i) := by
      simp [H_def, Matrix.sub_apply]
    simp_rw [split]; rw [prod_add, powerset_univ]; apply sum_congr rfl; intro S _
    have setEq : (univ.filter fun i ↦ i ∉ S) = univ \ S := by ext; simp
    simp [sector, prod_ite, H_def, J, Matrix.one_apply, setEq]
  · intro S T; rw [sf, sf, bm]; split_ifs with e
    · subst T; apply congrArg (box A); funext i
      by_cases h : i ∈ S <;> simp [E, h, H_def, sub_mul, mul_sub, jj]
    · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by simpa [Finset.ext_iff] using e
      ext x y; apply prod_eq_zero (mem_univ i)
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [E, H_def, mul_sub, sub_mul, jj]

/-- **A scan step acts as a scalar on each interaction sector.** With finite nonempty
coordinate alphabets and decidable equalities, let $p$ be real weights summing to one (signs
are not restricted). Then the scan matrix times the $S$ sector matrix equals
$1-\sum_{i\in S}p_i$ times the $S$ sector matrix. The scalar need not be an eigenvalue: the
$S$ sector matrix is zero when a coordinate of $S$ has a one-letter alphabet.

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4,
Lemma 12.12, pp. 169–171 (not read; unverified), for the weighted eigenvalues. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 p. 107 gives the simultaneous-product gap. The sector
projector identity is proved here. -/
theorem action (p : I → ℝ) (hp : ∑ i, p i = 1) (S : Finset I) :
    kernel A p * sector A S = (1 - ∑ i ∈ S, p i) • sector A S := by
  rw [kernel, Matrix.sum_mul]; simp_rw [Matrix.smul_mul, refresh_sector]
  have eq i : p i • (if i ∈ S then (0 : Mat A) else sector A S) =
      (if i ∈ S then 0 else p i) • sector A S := by split_ifs <;> simp
  simp_rw [eq, ← sum_smul]; congr 1
  have := sum_compl_add_sum S p; rw [hp] at this
  rw [← eq_sub_of_add_eq this, ← univ_inter Sᶜ, ← sum_ite_mem]; simp [ite_not]

/-- **Products of centered coordinate signals.** On a finite product of finite nonempty
alphabets with decidable equalities, multiply real coordinate signals indexed by $S$, each
of uniform mean zero. The $S$ projector fixes this observable; thus `action` gives its scan
multiplier. The empty product is the constant one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 uses tensor directions; this verification identifies concrete
product signals in the asynchronous interaction spaces. -/
theorem product_mode (S : Finset I) (g : (i : I) → A i → ℝ) (hg : ∀ i ∈ S, ∑ a, g i a = 0) :
    let f (x : (i : I) → A i) := ∏ i, if i ∈ S then g i (x i) else 1
    sector A S *ᵥ f = f := by
  intro f; rw [sf]; funext x; simp only [mulVec, dotProduct, box, f, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ E A S i (x i) a * (if i ∈ S then g i a else 1))]
  apply prod_congr rfl; intro i _; by_cases h : i ∈ S
  · simp [E, H_def, J, h, Matrix.one_apply, sub_mul, ite_mul, sum_sub_distrib, ← mul_sum, hg i h]
  · simp [E, J, h, Fintype.card_ne_zero]

/-- **Matrix powers of the scan.** In a finite product of finite nonempty alphabets with
decidable equalities, for real weights $p$ summing to one (signs are not restricted) and every
$t\ge0$, the $t$th power of the scan matrix is the sum over all subsets $S$ of
$(1-\sum_{i\in S}p_i)^t$ times the $S$ sector matrix. For nonnegative weights it is the
$t$-step transition matrix; weights may be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 is about the tensor product; this finite power formula is for
the asynchronous kernel instead. -/
theorem powers (p : I → ℝ) (hp : ∑ i, p i = 1) (t : ℕ) : kernel A p ^ t =
    ∑ S : Finset I, (1 - ∑ i ∈ S, p i) ^ t • sector A S := by
  induction t with
  | zero => simp [(resolution A).1]
  | succ t ih =>
    rw [pow_succ', ih, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, action A p hp, smul_smul, pow_succ]

omit [∀ i, Nonempty (A i)] in
private lemma symK (p : I → ℝ) : (kernel A p)ᵀ = kernel A p := by
  ext x y; simp [kernel, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, refresh, eq_comm]

/-- **Random scan is doubly stochastic.** For a finite set of coordinates with finite nonempty
alphabets and decidable equalities, nonnegative weights summing to one produce a nonnegative
matrix whose row and column sums equal one, including with zero weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 p. 107 uses regular product walks; stochasticity here is verified for the
coordinate mixture. -/
theorem stochastic (p : I → ℝ) (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    kernel A p ∈ doublyStochastic ℝ ((i : I) → A i) := by
  have row (k : I) (x : W A) : (∑ y, refresh A k x y) = 1 := by
    rw [rf]; unfold box; rw [← Fintype.prod_sum (fun i a ↦ R A k i (x i) a)]
    apply prod_eq_one; intro i _
    by_cases hi : i = k <;> simp [R, hi, J, Matrix.one_apply, Fintype.card_ne_zero]
  have tot (x : W A) : (∑ y, kernel A p x y) = 1 := by
    simp only [kernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; rw [sum_comm]
    simp only [← mul_sum, row, mul_one, hp]
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_, tot, ?_⟩
  · intro x y; simp only [kernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, refresh]
    exact sum_nonneg fun k _ ↦ mul_nonneg (h k) (prod_nonneg fun i _ ↦ by split_ifs <;> positivity)
  · intro y; convert tot y using 1; apply sum_congr rfl; intro x _
    exact congrFun (congrFun (symK A p) y) x

private lemma diagform (S : Finset I) (x : W A) :
    Fintype.card (W A) * sector A S x x = ∏ i ∈ S, ((Fintype.card (A i) : ℝ) - 1) := by
  simp only [Fintype.card_pi, Nat.cast_prod, sector, ite_true, ← prod_mul_distrib]
  have eq i : (Fintype.card (A i) : ℝ) * (if i ∈ S then 1 - (Fintype.card (A i) : ℝ)⁻¹
      else (Fintype.card (A i) : ℝ)⁻¹) = if i ∈ S then (Fintype.card (A i) : ℝ) - 1 else 1 := by
    split_ifs <;> field_simp [Fintype.card_ne_zero]
  simp only [eq, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- **Exact finite trace of scan powers.** For a product of finite nonempty alphabets of sizes
$q_i$ with decidable equalities, real weights $p$ summing to one (signs are not restricted) and
$t\ge0$, the trace of the $t$th power of the scan matrix is the sum over all subsets $S$ of
$(1-\sum_{i\in S}p_i)^t\prod_{i\in S}(q_i-1)$. A subset containing a coordinate with a
one-letter alphabet contributes zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 discusses tensor directions. The exact trace and subset weights
of the asynchronous scan are calculated here. -/
theorem return_trace (p : I → ℝ) (hp : ∑ i, p i = 1) (t : ℕ) :
    (kernel A p ^ t).trace = ∑ S : Finset I, (1 - ∑ i ∈ S, p i) ^ t *
      ∏ i ∈ S, ((Fintype.card (A i) : ℝ) - 1) := by
  rw [powers A p hp, Matrix.trace_sum]; apply sum_congr rfl; intro S _
  rw [Matrix.trace_smul, smul_eq_mul]; congr 1
  have eq x : sector A S x x = (∏ i ∈ S, ((Fintype.card (A i) : ℝ) - 1)) / Fintype.card (W A) := by
    apply (eq_div_iff (by positivity : (Fintype.card (W A) : ℝ) ≠ 0)).mpr
    rw [mul_comm]; exact diagform A S x
  simp only [Matrix.trace, Matrix.diag, eq, sum_const, card_univ, nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero]

omit [∀ i, Nonempty (A i)] in
private lemma empty_act (x : W A → ℝ) (hx : ∑ z, x z = 0) : sector A ∅ *ᵥ x = 0 := by
  funext z; simp [mulVec, dotProduct, sector, ← mul_sum, hx]

private lemma en (S : Finset I) (x : W A → ℝ) : 0 ≤ x ⬝ᵥ (sector A S *ᵥ x) := by
  have e : sector A S * sector A S = sector A S := by simpa using (resolution A).2 S S
  conv_rhs => rw [← e, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, sym]
  exact sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma quad (p : I → ℝ) (hp : ∑ i, p i = 1) (x : W A → ℝ) (t : ℕ) :
    x ⬝ᵥ (kernel A p ^ t *ᵥ x) =
      ∑ S : Finset I, (1 - ∑ i ∈ S, p i) ^ t * (x ⬝ᵥ (sector A S *ᵥ x)) := by
  rw [powers A p hp]; simp [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]

private lemma witness [∀ i, Nontrivial (A i)] (S : Finset I) (hne : S.Nonempty) (p : I → ℝ)
    (hp : ∑ i, p i = 1) : ∃ f : W A → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧
      kernel A p *ᵥ f = (1 - ∑ i ∈ S, p i) • f := by
  let z : W A := Classical.arbitrary _
  let v : W A → ℝ := Pi.single z 1; let f := sector A S *ᵥ v
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h; have hz := congrFun h z
    change (sector A S *ᵥ Pi.single z 1) z = 0 at hz
    rw [mulVec_single_one] at hz; change sector A S z z = 0 at hz
    have d := diagform A S z; rw [hz, mul_zero] at d
    have ht i : (1 : ℝ) < Fintype.card (A i) := by exact_mod_cast (Fintype.one_lt_card (α := A i))
    exact (prod_pos (fun i _ ↦ sub_pos.mpr (ht i))).ne' d.symm
  · obtain ⟨j, hj⟩ := hne
    have e := refresh_sector A j S; rw [ite_eq_left hj] at e
    have zero : refresh A j *ᵥ f = 0 := by
      change refresh A j *ᵥ sector A S *ᵥ v = _; rw [mulVec_mulVec, e, zero_mulVec]
    have one : (∑ x, (refresh A j *ᵥ f) x) = ∑ x, f x := by
      have ds := stochastic A (fun i ↦ if i = j then 1 else 0)
        (by intro i; split_ifs <;> norm_num) (by simp)
      apply sum_mulVec_of_mem_doublyStochastic
      simpa [kernel, ite_smul] using ds
    simpa [zero] using one.symm
  · change kernel A p *ᵥ sector A S *ᵥ v = _; rw [mulVec_mulVec, action A p hp, smul_mulVec]

omit [∀ i, Nonempty (A i)] in
/-- **Full centered point spectrum.** For finitely many finite alphabets each of size at least
two, with decidable equalities, and real weights $p$ summing to one (signs are not
restricted), a real number $r$ satisfies $Kf=rf$ for some nonzero real function $f$ with sum
zero, $K$ the scan matrix, exactly when $r=1-\sum_{i\in S}p_i$ for a nonempty subset $S$.
If some coordinate has weight zero, $r=1$ occurs.

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4,
Lemma 12.12, pp. 169–171 (not read; unverified), for the weighted eigenvalues. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 treats simultaneous products. -/
theorem spectrum [∀ i, Nontrivial (A i)] (p : I → ℝ) (hp : ∑ i, p i = 1) (r : ℝ) :
    (∃ f : ((i : I) → A i) → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧ kernel A p *ᵥ f = r • f) ↔
      ∃ S : Finset I, S.Nonempty ∧ r = 1 - ∑ i ∈ S, p i := by
  constructor
  · rintro ⟨f, hf, hc, he⟩
    have somePart : ∃ S, sector A S *ᵥ f ≠ 0 := by
      by_contra! h; apply hf
      rw [← one_mulVec f, ← (resolution A).1, sum_mulVec]; simp [h]
    obtain ⟨S, hS⟩ := somePart
    refine ⟨S, nonempty_iff_ne_empty.mpr (fun e ↦ hS (e ▸ empty_act A f hc)), ?_⟩
    have left := congrArg Matrix.transpose (action A p hp S)
    rw [transpose_mul, sym, symK, transpose_smul, sym] at left
    have h := congrArg (fun v ↦ sector A S *ᵥ v) he
    simp only [mulVec_mulVec, left, smul_mulVec, mulVec_smul] at h
    exact (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self] :
      (1 - (∑ i ∈ S, p i) - r) • (sector A S *ᵥ f) = 0)).resolve_right hS)).symm
  · rintro ⟨S, hS, rfl⟩; exact witness A S hS p hp

omit [∀ i, Nonempty (A i)] in
/-- **Exact centered Euclidean gap of random scan.** On a finite product of finite alphabets
each of size at least two, with decidable equalities, let nonnegative weights sum to one and
let $j$ be a least-weight coordinate. Then $1-p_j$ is the least nonnegative $c$ such that
$\lVert Kx\rVert\le c\lVert x\rVert$ for every real function $x$ with sum zero, $K$ the scan
matrix; that is, the gap is exactly $p_j$. In particular it vanishes when a coordinate has
weight zero.

Sources: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., §12.4,
Corollary 12.13, pp. 169–171 (not read; unverified), for the weighted gap. Contrast: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 p. 107 gives a simultaneous-product gap. -/
theorem optimal [∀ i, Nontrivial (A i)] (p : I → ℝ) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (j : I) (hj : ∀ i, p j ≤ p i) :
    IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (kernel A p) l} (1 - p j) := by
  have mass S : (∑ i ∈ S, p i) ≤ 1 :=
    hp ▸ sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ ↦ hn i)
  have pos : 0 ≤ 1 - p j := sub_nonneg.mpr (by simpa using mass {j})
  refine ⟨⟨pos, ?_⟩, ?_⟩
  · intro x hx
    have tot := quad A p hp x 0; simp only [pow_zero, one_mulVec, one_mul] at tot
    have energy := quad A p hp x 2
    rw [sq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, symK] at energy
    rw [energy, tot, mul_sum]; apply sum_le_sum; intro S _
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp [empty_act A x hx]
    · obtain ⟨i, hi⟩ := ne
      have h := (hj i).trans (single_le_sum (fun a _ ↦ hn a) hi)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (mass S))
        (sub_le_sub_left h _) 2) (en A S x)
  · intro l hl; obtain ⟨f, hf, hc, he⟩ := witness A {j} (singleton_nonempty _) p hp
    simp only [sum_singleton] at he; have b := hl.2 f hc
    rw [he, smul_dotProduct, dotProduct_smul] at b
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have norm : 0 < f ⬝ᵥ f := sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨x, mem_univ _, mul_self_pos.mpr hx⟩
    apply (sq_le_sq₀ pos hl.1).mp; apply (mul_le_mul_iff_left₀ norm).mp
    simp only [smul_eq_mul] at b; linarith only [b]

end MathlibExt.Probability.RandomScan
