/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# A public-coin protocol for checking a permanent

At each step the verifier reduces a claimed permanent to one claim about a smaller matrix.
The prover's message is a bounded coefficient vector, chosen before the next challenge.
All expectation signs below are finite uniform averages, not oracle accuracy assumptions.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January
2007 web draft, Claim 8.32, pp. 169–170, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The draft gives perfect completeness and rejection at least $1/2$ for false claims when the field
size is at least $10n^3$ and $n$ is sufficiently large. We use arbitrary distinct field nodes
and bound cumulative acceptance error by a sum of per-round root counts divided by field size.
-/

public section

namespace Matrix.PermanentProtocol

open Polynomial Finset
open scoped Polynomial BigOperators

universe u

variable {R : Type*} {F : Type*} [Field F] {d : ℕ}
private abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

private theorem col_expansion (A : Mat F (d + 1)) : A.permanent =
    ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, ← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
    Fin (d + 1) × Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin (d + 1))), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, ← mul_sum]
  congr 1
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Matrix.permanent, Matrix.submatrix]
  · have he := Matrix.permanent_permute_cols (M := A.submatrix j.succ.succAbove Fin.succ)
      j.cycleRange
    simpa only [Matrix.permanent, Matrix.submatrix_apply, Fin.succAbove_cycleRange, id_eq] using he

private theorem row_expansion (A : Mat F (d + 1)) : A.permanent =
    ∑ j, A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, col_expansion]
  apply sum_congr rfl
  intro j _
  exact congrArg (A 0 j * ·) (Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove))

private noncomputable def entryPoly (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1))
    (i j : Fin d) : F[X] := Lagrange.interpolate univ v fun h ↦ A i.succ (h.succAbove j)

/-- **Minor interpolation at the verifier’s challenge.**
For a $(d+1)$-square matrix over a field, choose $d+1$ distinct nodes. At node $t_j$ prescribe
the $d$-square submatrix obtained by deleting row zero and column $j$, preserving index order.
Interpolate each entry and evaluate it at the challenge $r$ to get a $d$-square matrix.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 8.31, p. 169,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft prescribes $n$ minor values for
entries described as degree $n$; here distinct nodes determine entries of degree at most $n-1$. -/
noncomputable def minorAt (v : Fin (d + 1) ↪ F) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (r : F) : Matrix (Fin d) (Fin d) F :=
  fun i j ↦ (entryPoly v A i j).eval r

/-- **The interpolation curve visits every actual minor.**
For a $(d+1)$-square matrix $A$ over any field and $d+1$ distinct nodes $t_j$, the curve at
$t_j$ is exactly the $d$-square matrix obtained by deleting row zero and column $j$ in order.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 8.31, p. 169,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft interpolates $n$ prescribed
minor matrices at $n$ nodes. Here those nodes are supplied as an injection into the field. -/
theorem minorAt_node (v : Fin (d + 1) ↪ F) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (h : Fin (d + 1)) : minorAt v A (v h) = A.submatrix Fin.succ h.succAbove := by
  ext i j; exact Lagrange.eval_interpolate_at_node _ v.injective.injOn (mem_univ h)

private noncomputable def truth (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) : F[X] :=
  Matrix.permanent (entryPoly v A)

private theorem eval_truth (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) (r : F) :
    (truth v A).eval r = (minorAt v A r).permanent := by
  simp only [truth, Matrix.permanent, eval_finsetSum, eval_prod, minorAt]

private theorem consistent (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) :
    A.permanent = ∑ j, A 0 j * (truth v A).eval (v j) := by
  rw [row_expansion]; simp_rw [eval_truth, minorAt_node]

private theorem truth_degree (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) :
    (truth v A).natDegree ≤ (d + 1) * d := by
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin d, d := by
      apply sum_le_sum
      intro j _
      apply natDegree_le_of_degree_le
      simpa only [entryPoly, card_univ, Fintype.card_fin, Nat.add_one_sub_one] using
        Lagrange.degree_interpolate_le (fun h : Fin (d + 1) ↦ A (σ j).succ (h.succAbove j))
          (s := univ) v.injective.injOn
    _ ≤ _ := by simp [Nat.add_mul]

/-- **Reading a degree-capped coefficient message.**
For a semiring $R$, decode the $D+1$ coefficients at powers zero through $D$ to the represented
univariate polynomial. All higher coefficients vanish, including for an all-zero message.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.A.1, p. 169,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The protocol sends a field polynomial
of degree at most $j(j-1)$; here its coefficient vector enforces that bound by construction. -/
noncomputable def messagePoly [Semiring R] {D : ℕ} (c : Fin (D + 1) → R) : R[X] :=
  ((degreeLTEquiv R (D + 1)).symm c).val

private theorem decode_bound [Semiring R] {D : ℕ} (c : Fin (D + 1) → R) :
    (messagePoly c).natDegree ≤ D := by
  have h := mem_degreeLT.mp ((degreeLTEquiv R (D + 1)).symm c).property
  by_cases hz : messagePoly c = 0
  · simp [hz]
  · change (messagePoly c).degree < ↑(D + 1) at h
    rw [degree_eq_natDegree hz] at h
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h)

private noncomputable def coefficients (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) :
    Fin ((d + 1) * d + 1) → F := (degreeLTEquiv F _) ⟨truth v A, mem_degreeLT.mpr
      (degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <|
        Nat.lt_succ_of_le (truth_degree v A))⟩

private theorem decode_coefficients (v : Fin (d + 1) ↪ F) (A : Mat F (d + 1)) :
    messagePoly (coefficients v A) = truth v A := by simp [messagePoly, coefficients]

/-- **Adaptive polynomial messages for a permanent claim.**
For a finite field $F$ and a matrix dimension $n$, an unrestricted deterministic prover has
no moves if $n\le2$. At dimension $j\ge3$ it sends $j(j-1)+1$ field coefficients and supplies
a continuation for every possible field challenge at the next smaller dimension. In particular
the next message may depend on the whole preceding history, but not on a future challenge.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.A.1, Claim 8.32, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft sends a polynomial of degree
at most $j(j-1)$ before each uniform challenge; here the fixed vector enforces that cap. -/
@[expose] def Prover (F : Type u) : ℕ → Type u
  | 0 | 1 | 2 => PUnit
  | j + 3 => (Fin ((j + 3) * (j + 2) + 1) → F) × (F → Prover F (j + 2))

/-- **Acceptance probability of the minor-curve permanent verifier.**
Fix an $n$-square matrix $A$ over a finite field, a claimed permanent $k$, distinct nodes in
that field indexed by the $n$ columns, and an adaptive prover. At size at most two, compare
$k$ to the direct permanent. Otherwise check $k=\sum_j A_{0j}g(t_j)$ for the submitted
polynomial $g$. Reject on failure. On success draw a fresh uniform $r$ and recursively check
$g(r)$ at the entrywise interpolation of the first-row minors evaluated at $r$. Drop the last
node for the next dimension. No restriction on the characteristic is needed.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §8.A.1, Claim 8.32, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft describes the consistency check,
random challenge and direct two-square base; here the nodes need not be successive integers. -/
@[expose] noncomputable def acceptance [Fintype F] [DecidableEq F] : (n : ℕ) → (Fin n ↪ F) →
    Matrix (Fin n) (Fin n) F → F → Prover F n → ℝ
  | 0, _, A, k, _ | 1, _, A, k, _ | 2, _, A, k, _ => if A.permanent = k then 1 else 0
  | j + 3, v, A, k, P =>
    let g := messagePoly P.1
    if k = ∑ i, A 0 i * g.eval (v i) then
      𝔼 r, acceptance (j + 2) (Fin.castSuccEmb.trans v) (minorAt v A r) (g.eval r) (P.2 r)
    else 0

private noncomputable def honest : (n : ℕ) → (v : Fin n ↪ F) → Mat F n → Prover F n
  | 0, _, _ | 1, _, _ | 2, _, _ => PUnit.unit
  | j + 3, v, A =>
    (coefficients v A, fun r ↦ honest (j + 2) (Fin.castSuccEmb.trans v) (minorAt v A r))

private theorem honest_wins [Fintype F] [DecidableEq F] : ∀ (n : ℕ) (v : Fin n ↪ F) (A : Mat F n),
    acceptance n v A A.permanent (honest n v A) = 1
  | 0, _, _ | 1, _, _ | 2, _, _ => by simp [acceptance]
  | j + 3, v, A => by
    simp only [honest, acceptance, decode_coefficients]
    rw [ite_eq_left (consistent v A)]
    simp only [eval_truth]
    simpa only [Fintype.expect_const] using Finset.expect_congr (s := univ) rfl
      (fun r _ ↦ honest_wins (j + 2) (Fin.castSuccEmb.trans v) (minorAt v A r))

private theorem upper [Fintype F] [DecidableEq F] : ∀ (n : ℕ) (v : Fin n ↪ F) (A : Mat F n)
    (k : F) (P : Prover F n), acceptance n v A k P ≤ 1
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ => by simp [acceptance]; split <;> norm_num
  | j + 3, v, A, k, P => by
    rw [acceptance]
    dsimp only
    split
    · apply Finset.expect_le univ_nonempty
      intro r _; exact upper (j + 2) _ _ _ _
    · norm_num

private theorem agreement [Fintype F] [DecidableEq F] {g p : F[X]} {D : ℕ} (h : g ≠ p)
    (hg : g.natDegree ≤ D) (hp : p.natDegree ≤ D) :
    (𝔼 r : F, if g.eval r = p.eval r then (1 : ℝ) else 0) ≤ D / (Fintype.card F : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_degree_of_subset_roots (p := g-p) (by
    intro r hr; exact (mem_roots (sub_ne_zero.mpr h)).mpr (by
      simpa [IsRoot, eval_sub] using sub_eq_zero.mpr (mem_filter.mp hr).2))).trans
        (natDegree_sub_le .. |>.trans (max_le hg hp))

private def budget : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | j + 3 => (j + 3) * (j + 2) + budget (j + 2)

private theorem false_bound [Fintype F] [DecidableEq F] : ∀ (n : ℕ) (v : Fin n ↪ F) (A : Mat F n)
    (k : F) (P : Prover F n), k ≠ A.permanent →
    acceptance n v A k P ≤ budget n / (Fintype.card F : ℝ)
  | 0, _, _, _, _, hk | 1, _, _, _, _, hk | 2, _, _, _, _, hk => by
    simp only [acceptance, ite_eq_right hk.symm, budget, Nat.cast_zero, zero_div, le_refl]
  | j + 3, v, A, k, P, hk => by
    let g := messagePoly P.1
    let p := truth v A
    let c : ℝ := budget (j + 2) / (Fintype.card F : ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    rw [acceptance]
    dsimp only
    split
    · rename_i htest
      have hne : g ≠ p := by
        intro he
        change k = ∑ i, A 0 i * g.eval (v i) at htest
        rw [he] at htest; exact hk (htest.trans (consistent v A).symm)
      have hstep (r : F) : acceptance (j + 2) (Fin.castSuccEmb.trans v) (minorAt v A r) (g.eval r)
          (P.2 r) ≤ (if g.eval r = p.eval r then (1 : ℝ) else 0) + c := by
        split
        · exact (upper ..).trans (le_add_of_nonneg_right hc)
        · rename_i hn
          rw [zero_add]
          apply false_bound (j + 2)
          rwa [← eval_truth]
      calc
        _ ≤ _ := Finset.expect_le_expect fun r _ ↦ hstep r
        _ ≤ _ := by
          rw [Finset.expect_add_distrib, Fintype.expect_const, budget, Nat.cast_add, add_div]
          exact add_le_add (agreement hne (decode_bound _) (truth_degree v A)) le_rfl
    · positivity

private theorem budget_sum : ∀ n, budget n = ∑ j ∈ range n, if 2 ≤ j then (j + 1) * j else 0
  | 0 | 1 | 2 => by decide
  | j + 3 => by rw [sum_range_succ, budget, budget_sum (j + 2), ite_eq_left (by omega), add_comm]

private theorem budget_cubic : ∀ n, budget n ≤ n ^ 3
  | 0 | 1 | 2 => by decide
  | j + 3 => by
    rw [budget]
    exact (Nat.add_le_add_left (budget_cubic (j + 2)) _).trans (by nlinarith)

/-- **Symbol budgets for a branch of the minor-curve protocol.**
For any type $F$ of symbols, a dimension $n$, a prover strategy, and a tape of $n$ elements of
$F$, follow the branch determined by the successive challenges, without stopping at a failed
check. Return the total number of prover coefficients and the number of verifier challenges
along that branch. At size $j\ge3$ the message has $j(j-1)+1$ coefficients; the verifier uses
one challenge. At sizes at most two both counts are zero.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 8.32 and §8.A.1, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft sends a degree-$j(j-1)$
polynomial, followed by a random field point on consistency; here we count their field symbols. -/
@[expose] def branchSize {F : Type*} : (n : ℕ) → Prover F n → (Fin n → F) → ℕ × ℕ
  | 0, _, _ | 1, _, _ | 2, _, _ => (0, 0)
  | j + 3, P, r =>
    let b := branchSize (j + 2) (P.2 (r 0)) (Fin.tail r)
    (b.1 + Fintype.card (Fin ((j + 3) * (j + 2) + 1)), b.2 + 1)

private theorem branch_exact {F : Type*} : ∀ (n : ℕ) (P : Prover F n) (r : Fin n → F),
    branchSize n P r = (budget n + (n - 2), n - 2)
  | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  | j + 3, P, r => by
    rw [branchSize]
    dsimp only
    rw [branch_exact (j + 2), budget, Fintype.card_fin]
    congr 1 <;> omega

/-- **Cubic communication budget and linear challenge count.**
For any type $F$ of symbols and any $n$-square claim, on every full branch of the protocol the
prover sends at most $n^3+n$ coefficients in $F$ and the verifier uses exactly
$\max\{n-2,0\}$ challenges in $F$. The count does not charge the prover for computing the
messages and is not a Turing-machine running time.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 8.32 and §8.A.1, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft describes the polynomial messages
and the direct check at size two; these explicit branch counts are derived here. -/
theorem communication_bound {F : Type*} {n : ℕ} (P : Prover F n) (r : Fin n → F) :
    (branchSize n P r).1 ≤ n ^ 3 + n ∧ (branchSize n P r).2 = n - 2 := by
  rw [branch_exact]; exact ⟨Nat.add_le_add (budget_cubic n) (Nat.sub_le ..), rfl⟩

/-- **Perfect completeness and cumulative soundness of recursive permanent checking.**
Over a finite field $F$ of size $q$, use $n$ distinct field nodes to interpolate the first-row
minors of an $n$-square matrix $A$. A true claim about its permanent has a prover accepted
with probability one. For any false value $k$ and every prover choosing its polynomial from
previous challenges, the acceptance probability is at most $q^{-1}\sum_{j=3}^n j(j-1)$.
Each challenge is independent and uniform. At sizes zero, one and two, the sum is empty and
the verifier compares directly. Integer field casts are not used to select the nodes.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 8.32, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft proves perfect completeness
and bounds false-claim rejection from below by a product of factors $1-j(j-1)/q$, giving at
least $1/2$ for $q\ge10n^3$ and sufficiently large $n$. Here an additive bound on false
acceptance holds for every size with distinct nodes, even when the bound exceeds one. -/
theorem completeness_soundness [Fintype F] [DecidableEq F] {n : ℕ} (v : Fin n ↪ F)
    (A : Matrix (Fin n) (Fin n) F) :
    (∃ P, acceptance n v A A.permanent P = 1) ∧ ∀ k, k ≠ A.permanent → ∀ P,
      acceptance n v A k P ≤
        ((∑ i ∈ range n, if 2 ≤ i then (i + 1) * i else 0 : ℕ) : ℝ) / Fintype.card F := by
  rw [← budget_sum]; exact ⟨⟨honest n v A, honest_wins ..⟩, fun k hk P ↦ false_bound n v A k P hk⟩

/-- **Uniform soundness over a sufficiently large field.**
Let $F$ be a finite field with $q\ge10n^3$ elements. There exist $n$ distinct interpolation
nodes such that for every $n$-square target matrix an honest prover establishes its permanent
with certainty, whereas every adaptive prover asserting a false value is accepted with
probability at most $1/10$. This includes $n\le2$, where there is no random challenge.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 8.32, pp. 169–170,
<https://theory.cs.princeton.edu/complexity/book.pdf>. For $q\ge10n^3$ and sufficiently large
$n$ the draft gives rejection at least $1/2$ on false claims and acceptance one on true claims.
The $1/10$ acceptance bound and the all-size quantifier are derived here. -/
theorem exists_nodes_tenth [Fintype F] [DecidableEq F] {n : ℕ} (hq : 10 * n ^ 3 ≤ Fintype.card F) :
    ∃ v : Fin n ↪ F, ∀ A : Matrix (Fin n) (Fin n) F,
      (∃ P, acceptance n v A A.permanent P = 1) ∧
        ∀ k, k ≠ A.permanent → ∀ P, acceptance n v A k P ≤ 1 / 10 := by
  have hn : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  obtain ⟨v⟩ : Nonempty (Fin n ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)
  refine ⟨v, fun A ↦ ⟨(completeness_soundness v A).1,
    fun k hk P ↦ (false_bound n v A k P hk).trans ?_⟩⟩
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card F) (by norm_num),
    one_mul]
  exact_mod_cast (show budget n * 10 ≤ Fintype.card F by have := budget_cubic n; omega)

end Matrix.PermanentProtocol
