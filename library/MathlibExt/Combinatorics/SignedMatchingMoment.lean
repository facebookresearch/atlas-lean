/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PermanentCounting
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Moments of a determinant with independent fair entry signs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16. Vadhan uses the determinant polynomial to test whether a perfect
matching exists. The fair-sign estimator, whose squared determinant has expectation the number
of perfect matchings for a zero-one matrix, is credited to C. Godsil and I. Gutman,
*On the matching polynomial of a graph* (1981) (not read; unverified). The disjoint four-cycle
family and its moments $2^m$ and $8^m$ are in Chien, Rasmussen and Sinclair,
*Clifford algebras and approximating the permanent*, J. Comput. System Sci. 67 (2003), §3.2,
real case (not read; unverified).
The cancellation argument (a term in which some entry occurs an odd number of times contains an
independent fair sign, so its mean is zero) is given by Chien, Rasmussen and Sinclair (authors'
version of July 29, 2005) for zero-one matrices: for the second moment of the determinant in their
Introduction, and for the fourth moment in §3.3 (observation (iii) and equations (4)–(5) in the
proof of Theorem 3.7). The declarations here state it for real weights and every $r$. No
approximation-scheme runtime is claimed.
-/

open Matrix Equiv Finset

namespace MathlibExt.Combinatorics.SignedMatchingMoment

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Uniform finite expectation.** For a real-valued observable on a finite seed type,
divide its sum by the number of seeds (the value is $0$ on an empty type).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, samples field values for decision. This finite average instead
describes the sign experiment on a weighted real matrix. -/
@[expose] public noncomputable def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :=
  (∑ s, f s) / Fintype.card Ω

/-- **Entrywise signed matrix.** For a square matrix with entries in a commutative ring,
multiply each entry by the sign selected by its own bit. Missing edges, encoded by zero,
remain zero for every seed. The moment identities below use real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, attaches a variable to each edge. The fair-sign specialization is
credited to C. Godsil and I. Gutman, *On the matching polynomial of a graph* (1981)
(not read; unverified). -/
@[expose] public def signed {R : Type*} [CommRing R] (A : Matrix I I R) (s : I × I → Bool) :=
  Matrix.of fun i j ↦ (if s (i, j) then -1 else 1) * A i j

/-- **Multiplicity of an edge in a tuple of permutation terms.** For $r$ permutations of
the finite vertex set $I$, count how many use row $i$ in column $j$. A tuple need not be
feasible in a graph: zero weights already remove infeasible terms from the determinant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, explains single permutation terms. Here products of such terms are
grouped by their entry multiplicities. -/
@[expose] public def useCount {r : ℕ} (π : Fin r → Perm I) (e : I × I) :=
  ∑ k, if e.1 = π k e.2 then 1 else 0

/-- **Weighted Leibniz coefficient.** For a real square matrix and a permutation, take its
ordinary signed determinant term before applying the random entry signs. No restriction on
the signs of the input weights is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, expands a determinant over permutations. This coefficient retains
their signs in all of the moment formulas. -/
@[expose] public noncomputable def weight (A : Matrix I I ℝ) (σ : Perm I) : ℝ :=
  ((Perm.sign σ : ℤ) : ℝ) * ∏ j, A (σ j) j

private noncomputable def signBit (b : Bool) : ℝ := if b then -1 else 1

private theorem product_mean {J Ω : Type*} [Fintype J] [DecidableEq J] [Fintype Ω] (f : J → Ω → ℝ) :
    mean (fun s : J → Ω ↦ ∏ i, f i (s i)) = ∏ i, mean (f i) := by
  simp only [mean, ← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

private theorem parity {J : Type*} [Fintype J] [DecidableEq J] (n : J → ℕ) :
    mean (fun s : J → Bool ↦ ∏ i, signBit (s i) ^ n i) = if ∀ i, Even (n i) then 1 else 0 := by
  rw [product_mean (fun i b ↦ signBit b ^ n i)]
  have hh (i) : mean (fun b ↦ signBit b ^ n i) = if Even (n i) then 1 else 0 := by
    by_cases h : Even (n i)
    · simp [mean, signBit, h.neg_one_pow, h]
    · simp [mean, signBit, (Nat.not_even_iff_odd.mp h).neg_one_pow, h]
  simp [hh, prod_boole]

private theorem entry_prod (σ : Perm I) (s : I × I → Bool) :
    (∏ j, signBit (s (σ j, j))) =
      ∏ e : I × I, signBit (s e) ^ (if e.1 = σ e.2 then 1 else 0 : ℕ) := by
  rw [Fintype.prod_prod_type, prod_comm]; simp

private theorem raw (A : Matrix I I ℝ) (s : I × I → Bool) (r : ℕ) :
    (signed A s).det ^ r = ∑ π : Fin r → Perm I, (∏ k, weight A (π k)) *
        ∏ e, signBit (s e) ^ useCount π e := by
  have det : (signed A s).det = ∑ σ : Perm I, weight A σ * ∏ e : I × I,
      signBit (s e) ^ (if e.1 = σ e.2 then 1 else 0 : ℕ) := by
    rw [Matrix.det_apply]; apply Finset.sum_congr rfl; intro σ _; rw [← entry_prod]
    simp only [signed, Matrix.of_apply, Finset.prod_mul_distrib, weight, Units.smul_def,
      zsmul_eq_mul, signBit]; ring
  rw [det, ← Fin.prod_const r, Fintype.prod_sum]; apply Finset.sum_congr rfl; intro π _
  rw [Finset.prod_mul_distrib, prod_comm (s := univ) (t := univ) (f := fun k (e : I × I) ↦
    signBit (s e) ^ (if e.1 = π k e.2 then 1 else 0 : ℕ))]
  simp only [useCount, prod_pow_eq_pow_sum]

private theorem mean_sum {J Ω : Type*} [Fintype J] [Fintype Ω] (f : J → Ω → ℝ) :
    mean (fun s ↦ ∑ j, f j s) = ∑ j, mean (f j) := by unfold mean; rw [sum_comm, sum_div]

private theorem mean_scale {Ω : Type*} [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    mean (fun s ↦ a * f s) = a * mean f := by simp only [mean, ← mul_sum, mul_div_assoc]

/-- **Even-edge rule for every moment.** For real edge weights on a finite square index
set and independent fair Boolean entry signs, the $r$th raw moment of the determinant is
the sum of the original products of $r$ signed permutation terms over precisely those tuples
in which every edge occurs evenly many times. In particular $r=4$ gives the exact fourth
moment, not a bound in terms of the number of terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, uses determinant terms to decide existence. The cancellation argument is
given by Chien, Rasmussen and Sinclair (authors' version of July 29, 2005) for zero-one matrices, in
their Introduction for $r=2$ and in §3.3 (observation (iii) and equations (4)–(5) in the proof of
Theorem 3.7) for $r=4$; this declaration states it for real weights and every $r$. -/
public theorem moments (A : Matrix I I ℝ) (r : ℕ) :
    mean (fun s ↦ (signed A s).det ^ r) =
      ∑ π : Fin r → Perm I with ∀ e, Even (useCount π e), ∏ k, weight A (π k) := by
  simp_rw [raw A _ r]; rw [mean_sum, sum_filter]; apply Finset.sum_congr rfl; intro π _
  rw [mean_scale, parity]; by_cases h : ∀ e, Even (useCount π e) <;>
    simp only [h, implies_true, ite_true, ite_false, mul_one, mul_zero]

omit [Fintype I] in
private theorem double {π : Fin 2 → Perm I} : (∀ e, Even (useCount π e)) ↔ π 0 = π 1 := by
  constructor
  · intro h; ext j; by_contra hn
    have hh := h (π 0 j, j); simp only [useCount, Fin.sum_univ_two] at hh
    simp [hn] at hh
  · intro he e; simp only [useCount, Fin.sum_univ_two, he]; split_ifs <;> decide

/-- **Second moment equals the permanent of squared weights.** For any finite real square
matrix $A$, independently sign its entries and square the determinant. Its expectation is
$\sum_σ\prod_j A_{σ(j),j}^2$, the permanent of the entrywise squares. This includes the
empty matrix; the unique empty permutation contributes one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, notes that permutation terms encode matchings. For zero-one matrices
this is the unbiasedness credited to C. Godsil and I. Gutman, *On the matching polynomial of a
graph* (1981) (not read; unverified); the cancellation argument is in the Introduction of Chien,
Rasmussen and Sinclair (authors' version of July 29, 2005) for zero-one matrices, and this
declaration states it for real weights. -/
public theorem second (A : Matrix I I ℝ) : mean (fun s ↦ (signed A s).det ^ 2) =
    (Matrix.of fun i j ↦ A i j ^ 2).permanent := by
  rw [moments, sum_filter]; simp only [double, Fin.prod_univ_two]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Perm I))
    (fun x ↦ if x 0 = x 1 then weight A (x 0) * weight A (x 1) else 0)
    (fun e ↦ if e.1 = e.2 then weight A e.1 * weight A e.2 else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, Matrix.permanent, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro σ _
  rw [← sq, weight, mul_pow, ← Finset.prod_pow]
  rcases Int.units_eq_one_or (Perm.sign σ) with he | he <;> simp [he]

/-- **Unbiased count for a bipartite graph.** For two copies of a finite vertex set and
any decidable bipartite adjacency relation, put independent signs on present edges and
zeros elsewhere. The expected squared determinant counts exactly the permutations that give
perfect matchings, irrespective of signs or of how many matchings the graph has.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, uses matching terms for a decision identity. The counting identity
is credited to C. Godsil and I. Gutman, *On the matching polynomial of a graph* (1981)
(not read; unverified). -/
public theorem matchings (E : I → I → Prop) [DecidableRel E] :
    mean (fun s ↦ (signed (Matrix.of fun i j ↦ if E i j then (1 : ℝ) else 0) s).det ^ 2) =
      ((univ.filter fun σ : Perm I ↦ ∀ j, E (σ j) j).card : ℝ) := by
  rw [second]; simpa [apply_ite (fun z : ℝ ↦ z ^ 2)] using
    MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card (R := ℝ) E

private theorem transport {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (e : Ω ≃ Λ) (f : Λ → ℝ) :
    mean (fun s ↦ f (e s)) = mean f := by rw [mean, mean, e.sum_comp, Fintype.card_congr e]

private theorem restrict {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (ι : U ↪ V) (g : (U → Bool) → ℝ) : mean (fun s : V → Bool ↦ g (s ∘ ι)) = mean g := by
  classical
  let e := (Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ Set.range ι) (fun _ ↦ Bool)).trans
    ((Equiv.arrowCongr ι.toEquivRange.symm (Equiv.refl Bool)).prodCongr (Equiv.refl _))
  let f (s : (U → Bool) × ({i // i ∉ Set.range ι} → Bool)) := g s.1
  have he (s : V → Bool) : g (s ∘ ι) = f (e s) := rfl
  simp_rw [he]; rw [transport]; unfold mean; simp [f, Fintype.sum_prod_type, Fintype.card_prod,
    ← mul_sum]; field_simp

/-- **Variance from four permutation terms.** Under independent fair signs on a finite real
square matrix, the variance of the squared determinant equals the even-edge quadruple sum
minus the square of the permanent of the squared weights. The quadruple terms retain their
Leibniz signs; they are not independent copies of the signed matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, is a decision test, not an estimator variance claim. This identity
follows here by centering the exact second and fourth moments. The quadruple sum is equation (5) of
Chien, Rasmussen and Sinclair (authors' version of July 29, 2005), §3.3, in the proof of Theorem
3.7, for zero-one matrices. -/
public theorem variance (A : Matrix I I ℝ) :
    let μ := (Matrix.of fun i j ↦ A i j ^ 2).permanent
    mean (fun s ↦ ((signed A s).det ^ 2 - μ) ^ 2) =
      (∑ π : Fin 4 → Perm I with ∀ e, Even (useCount π e), ∏ k, weight A (π k)) - μ ^ 2 := by
  intro μ; rw [← moments]
  have expand (x : ℝ) : (x ^ 2 - μ) ^ 2 = x ^ 4 - 2 * μ * x ^ 2 + μ ^ 2 := by ring
  have hpos : (Fintype.card (I × I → Bool) : ℝ) ≠ 0 := by positivity
  have hs := second A; change mean (fun s ↦ (signed A s).det ^ 2) = μ at hs
  simp only [mean] at hs ⊢; simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_const, card_univ, nsmul_eq_mul, add_div, sub_div, mul_div_assoc, hs]; field_simp; ring

/-- **Disjoint four-cycles.** For each index in a finite set of blocks put a complete
two-by-two bipartite graph on its own rows and columns, with no edges between blocks.
This is a single zero-one matrix; signing it independently does not connect its components.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, encodes bipartite graphs by matrices. The same block-diagonal family
is used by Chien, Rasmussen and Sinclair, *Clifford algebras and approximating the permanent*,
J. Comput. System Sci. 67 (2003), §3.2, real case (not read; unverified). -/
@[expose] public def cycles (J : Type*) [DecidableEq J] : Matrix (Fin 2 × J) (Fin 2 × J) ℝ :=
  Matrix.blockDiagonal (fun _ ↦ Matrix.of fun _ _ ↦ 1)

private abbrev Local := Fin 2 × Fin 2 → Bool
private noncomputable def little (s : Local) := (signed (Matrix.of fun _ _ ↦ (1 : ℝ)) s).det

private theorem local_moments :
    mean (fun s ↦ little s ^ 2) = 2 ∧ mean (fun s ↦ little s ^ 4) = 8 := by
  have law : mean (fun s ↦ little s ^ 2) = 2 := by
    have h := matchings (I := Fin 2) (fun _ _ ↦ True)
    simpa [little, Fintype.card_perm] using h
  refine ⟨law, ?_⟩
  have h4 (s : Local) : little s ^ 4 = 4 * little s ^ 2 := by
    simp only [little, Matrix.det_fin_two, signed, Matrix.of_apply, mul_one]
    cases s (0, 0) <;> cases s (1, 1) <;> cases s (0, 1) <;> cases s (1, 0) <;> norm_num
  simp_rw [h4]; rw [mean_scale, law]; norm_num

private theorem block_law (J : Type*) [Fintype J] [DecidableEq J] (r : ℕ) :
    mean (fun s ↦ (signed (cycles J) s).det ^ r) =
      mean (fun s ↦ little s ^ r) ^ Fintype.card J := by
  let ι : J × (Fin 2 × Fin 2) ↪ ((Fin 2 × J) × (Fin 2 × J)) :=
    ⟨fun e ↦ ((e.2.1, e.1), (e.2.2, e.1)), fun a b he ↦ by simp only [Prod.ext_iff] at he ⊢; tauto⟩
  let g (s : J × (Fin 2 × Fin 2) → Bool) := ∏ j, little (fun e ↦ s (j, e)) ^ r
  have blk (s) : signed (cycles J) s = Matrix.blockDiagonal (fun j ↦
      signed (Matrix.of fun _ _ ↦ (1 : ℝ)) (fun e : Fin 2 × Fin 2 ↦ s (ι (j, e)))) := by
    ext ⟨a, i⟩ ⟨b, j⟩; by_cases h : i = j <;>
      simp [signed, cycles, Matrix.blockDiagonal_apply, h, ι]
    rfl
  have ev (s) : (signed (cycles J) s).det ^ r = g (s ∘ ι) := by
    rw [blk, Matrix.det_blockDiagonal, ← Finset.prod_pow]; rfl
  simp_rw [ev]; rw [restrict]
  let F (s : J → Local) := ∏ j, little (s j) ^ r
  have h : mean g = mean F := transport (Equiv.curry J (Fin 2 × Fin 2) Bool) F
  rw [h]; change mean (fun s : J → Local ↦ ∏ j, little (s j) ^ r) = _
  rw [product_mean (fun _ s ↦ little s ^ r)]; simp

/-- **Exponential relative variance on disjoint four-cycles.** With $m$ disjoint four-cycles,
let $Y$ be the squared determinant after signing *all* matrix entries independently. Its
mean is $2^m$ and its second raw moment is $8^m$. Thus its variance divided by its squared
mean is $2^m-1$. No runtime or approximate counting algorithm is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, uses a nonzero evaluation for decision. The moments $2^m$ and $8^m$
on this family are in Chien, Rasmussen and Sinclair, *Clifford algebras and approximating the
permanent*, J. Comput. System Sci. 67 (2003), §3.2, real case (not read; unverified). -/
public theorem relative_variance (m : ℕ) :
    let Y := fun s ↦ (signed (cycles (Fin m)) s).det ^ 2
    mean Y = 2 ^ m ∧ mean (fun s ↦ (Y s) ^ 2) = 8 ^ m ∧
      mean (fun s ↦ (Y s - mean Y) ^ 2) / (mean Y) ^ 2 = 2 ^ m - 1 := by
  intro Y
  have a : mean Y = 2 ^ m := by
    rw [show mean Y = _ from block_law (Fin m) 2, local_moments.1, Fintype.card_fin]
  have b : mean (fun s ↦ (Y s) ^ 2) = 8 ^ m := by
    simp only [Y, ← pow_mul]
    rw [show 2 * 2 = 4 by decide, block_law, local_moments.2, Fintype.card_fin]
  refine ⟨a, b,?_⟩
  have var := variance (cycles (Fin m)); rw [← moments] at var
  have hμ := second (cycles (Fin m)); rw [← hμ] at var
  change mean (fun s ↦ (Y s - mean Y) ^ 2) = _ at var
  rw [var, block_law, local_moments.2, Fintype.card_fin, a, ← pow_mul]
  have H : (8 : ℝ) ^ m = 2 ^ m * (2 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
  rw [H, pow_mul]; field_simp

/-- **The rare nonzero outcome on disjoint four-cycles.** For $m$ components and a full
independent fair sign table, the squared determinant takes only the values $0$ and $4^m$.
The probability of the latter is $2^{-m}$, including $m=0$, when the empty determinant is
one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, uses a different random evaluation. The rare-event law here is
specific to signing the disjoint four-cycles. -/
public theorem rare (m : ℕ) :
    let Y := fun s ↦ (signed (cycles (Fin m)) s).det ^ 2
    (∀ s, Y s = 0 ∨ Y s = 4 ^ m) ∧ mean (fun s ↦ if Y s = 4 ^ m then 1 else 0) = 1 / 2 ^ m := by
  classical
  intro Y
  have two (s : Local) : little s ^ 2 = 0 ∨ little s ^ 2 = 4 := by
    simp only [little, Matrix.det_fin_two, signed, Matrix.of_apply, mul_one]
    cases s (0, 0) <;> cases s (1, 1) <;> cases s (0, 1) <;> cases s (1, 0) <;> norm_num
  have outcomes (s) : Y s = 0 ∨ Y s = 4 ^ m := by
    let row (i : Fin m) (e : Fin 2 × Fin 2) := s ((e.1, i), (e.2, i))
    have blk : signed (cycles (Fin m)) s = Matrix.blockDiagonal (fun j ↦
        signed (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) (row j)) := by
      ext ⟨a, i⟩ ⟨b, j⟩; by_cases he : i = j <;>
        simp [signed, cycles, Matrix.blockDiagonal_apply, he, row]
    change (signed (cycles (Fin m)) s).det ^ 2 = 0 ∨ _
    dsimp only [Y]; rw [blk, Matrix.det_blockDiagonal, ← Finset.prod_pow]
    change (∏ j, little (row j) ^ 2) = 0 ∨ _
    by_cases hh : ∃ j, little (row j) ^ 2 = 0
    · obtain ⟨j, hj⟩ := hh; exact Or.inl (prod_eq_zero (mem_univ j) hj)
    · right; have H (j) : little (row j) ^ 2 = 4 := (two _).resolve_left fun h ↦ hh ⟨j, h⟩
      change (∏ j, little (row j) ^ 2) = _; simp [H]
  refine ⟨outcomes, ?_⟩
  have hh (s) : Y s = 4 ^ m * (if Y s = 4 ^ m then 1 else 0) := by
    split_ifs with h; · simp [h]
    simp [(outcomes s).resolve_right h]
  have eqn : mean Y = 4 ^ m * mean (fun s ↦ if Y s = 4 ^ m then 1 else 0) := by
    conv_lhs => rw [show Y = _ from funext hh, mean_scale]
  rw [(relative_variance m).1] at eqn
  have pos : (2 : ℝ) ^ m ≠ 0 := by positivity
  nth_rw 1 [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num] at eqn
  field_simp; apply mul_left_cancel₀ pos; linear_combination -eqn

end MathlibExt.Combinatorics.SignedMatchingMoment
