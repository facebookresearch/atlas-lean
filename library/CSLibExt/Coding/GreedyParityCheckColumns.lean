/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Algebra.BigOperators.Fin

/-!
# Greedy construction by parity-check columns

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for a parity-check matrix on the GV
bound in $q^{O(n)}$ time. Here a greedy column construction is certified by a finite counting
condition, without a runtime bound.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.GreedyParityCheckColumns

open LinearCode Finset Matrix Module

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h j n d : ℕ}

/-- **Forbidden column syndromes.**
For an $h$-by-$j$ matrix $H$ over a finite field and a nonnegative radius $r$, collect all
$Hx$ where $x$ has at most $r$ nonzero coefficients. The zero syndrome from the empty sum is
included. Different coefficient vectors may forbid the same column.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for a parity-check construction.
The forbidden-syndrome set, including the empty sum, is defined here. -/
def forbidden (r : ℕ) (H : Matrix (Fin h) (Fin j) F) : Finset (Fin h → F) :=
  (Hamming.ball (0 : Fin j → F) r).image (syndrome H)

/-- **Number of forbidden columns.**
Let $H$ have $h$ rows and $j$ columns over a finite $q$-element field with decidable equality.
The syndromes $Hx$ of words $x$ of Hamming weight at most $r$ form a set of size at most
$\sum_{i=0}^r\binom ji\max\{q-1,0\}^i$. No condition is imposed on the rank of $H$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for construction on the GV bound.
The upper bound on forbidden columns by the ball of sparse coefficient vectors is the finite
counting step proved here. -/
theorem card_forbidden_le (r : ℕ) (H : Matrix (Fin h) (Fin j) F) :
    (forbidden r H).card ≤ ∑ i ∈ range (r + 1), j.choose i * (Fintype.card F - 1) ^ i := by
  unfold forbidden
  simpa only [Hamming.card_ball, Fintype.card_fin] using
    (card_image_le (s := Hamming.ball (0 : Fin j → F) r) (f := syndrome H))

private def appendCol (H : Matrix (Fin h) (Fin j) F) (b : Fin h → F) :
    Matrix (Fin h) (Fin (j + 1)) F := Matrix.of fun a ↦ Fin.snoc (H a) (b a)

private def pick (order : List (Fin h → F)) (B : Finset (Fin h → F)) : Fin h → F :=
  (order.find? fun b ↦ decide (b ∉ B)).getD 0

/-- **Greedy parity-check matrix.**
Fix a finite field with decidable equality, a natural radius $r$, a height $h$, a length $n$,
and an ordered list of candidate columns of height $h$. Starting from zero columns, append the
first entry not obtainable as a syndrome of a word of weight at most $r$ for the current
matrix. If every entry is forbidden, append zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for a $q^{O(n)}$-time construction
but specifies no search order. The first-allowed candidate search and its fallback are defined
here. -/
def build (r : ℕ) (order : List (Fin h → F)) : (n : ℕ) → Matrix (Fin h) (Fin n) F
  | 0 => Matrix.of fun _ ↦ Fin.elim0
  | n + 1 =>
    let H := build r order n
    let B := forbidden r H
    let b := (order.find? fun v ↦ decide (v ∉ B)).getD 0
    Matrix.of fun a ↦ Fin.snoc (H a) (b a)

private lemma pick_outside (order : List (Fin h → F)) (all : ∀ b, b ∈ order)
    (B : Finset (Fin h → F)) (hb : B.card < Fintype.card F ^ h) : pick order B ∉ B := by
  unfold pick
  cases he : order.find? (fun b ↦ decide (b ∉ B)) with
  | some b => simpa using List.find?_some he
  | none =>
    have hu : B = univ := eq_univ_iff_forall.mpr fun b ↦ by
      simpa using List.find?_eq_none.mp he b (all b)
    simp [hu] at hb

omit [Fintype F] in
private lemma snoc_weight (x : Fin (j + 1) → F) :
    hammingNorm x = hammingNorm (x ∘ Fin.castSucc) + if x (Fin.last j) = 0 then 0 else 1 := by
  simp only [hammingNorm, card_filter, Function.comp_apply]
  rw [Fin.sum_univ_castSucc]; split_ifs <;> simp_all

private lemma extend_kernel (H : Matrix (Fin h) (Fin j) F) (b : Fin h → F) (r : ℕ)
    (hb : b ∉ forbidden r H)
    (hH : ∀ x, syndrome H x = 0 → hammingNorm x < r + 2 → x = 0)
    (x : Fin (j + 1) → F) (hx : syndrome (appendCol H b) x = 0) (hw : hammingNorm x < r + 2) :
    x = 0 := by
  let u := x ∘ Fin.castSucc
  let a := x (Fin.last j)
  have hs : syndrome H u + a • b = 0 := by
    apply Eq.trans _ hx
    funext i
    change (∑ c, H i c * x c.castSucc) + a * b i =
      ∑ c, Fin.snoc (α := fun _ ↦ F) (H i) (b i) c * x c
    rw [Fin.sum_univ_castSucc (fun c ↦ Fin.snoc (α := fun _ ↦ F) (H i) (b i) c * x c)]
    simp [a, mul_comm]
  rw [snoc_weight] at hw
  change hammingNorm u + (if a = 0 then 0 else 1) < r + 2 at hw
  by_cases ha : a = 0
  · have hu := hH u (by simpa [ha] using hs) (by simpa [ha] using hw)
    funext i
    exact Fin.lastCases ha (fun k ↦ congrFun hu k) i
  · exfalso
    apply hb
    apply mem_image.mpr
    refine ⟨(-a⁻¹) • u, Hamming.mem_ball.mpr ?_, ?_⟩
    · rw [hammingDist_zero_left]
      apply hammingNorm_smul_le_hammingNorm.trans
      rw [ite_eq_right ha] at hw; omega
    · change H *ᵥ ((-a⁻¹) • u) = b
      rw [Matrix.mulVec_smul, show H *ᵥ u = -(a • b) from eq_neg_of_add_eq_zero_left hs,
        smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ ha, neg_one_smul, neg_neg]

/-- **Parameters of the constructed kernel code.**
For a finite field of size $q$ with decidable equality, suppose the supplied list includes
every height-$h$ candidate. Let $n>0$, $d\ge2$, $m=\max\{n-1,0\}$, $r=\max\{d-2,0\}$ and
$u=\max\{q-1,0\}$. If $\sum_{i=0}^r\binom mi u^i<q^h$, the greedy check matrix has a kernel of
dimension at least $\max\{n-h,0\}$. All its nonzero words have at least $d$ nonzero
coordinates, so its minimum distance is at least $d$, with infinite distance for the zero
code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for construction on the GV bound in
$q^{O(n)}$ time. Here the strict ball-volume criterion proves the kernel dimension and distance
bounds, not running time.
-/
theorem parameters (order : List (Fin h → F)) (all : ∀ b, b ∈ order) (hn : 0 < n) (hd : 2 ≤ d)
    (hv : (∑ i ∈ range (d - 2 + 1), (n - 1).choose i * (Fintype.card F - 1) ^ i) <
      Fintype.card F ^ h) :
    let H := build (d - 2) order n
    let C := ofParityCheck H
    (∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) ∧ (d : ℕ∞) ≤ C.minDist ∧ n - h ≤ finrank F C := by
  intro H C
  let r := d - 2
  have hsmall (j : ℕ) (hj : j < n) : (forbidden r (build r order j)).card < Fintype.card F ^ h := by
    refine (card_forbidden_le ..).trans_lt (lt_of_le_of_lt (sum_le_sum fun i _ ↦ ?_) hv)
    exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))
  have inv (j : ℕ) (hj : j ≤ n) : ∀ x, syndrome (build r order j) x = 0 →
      hammingNorm x < r + 2 → x = 0 := by
    induction j with
    | zero => intros; exact Subsingleton.elim ..
    | succ j ih =>
      exact extend_kernel _ _ r (pick_outside order all _ (hsmall j (by omega))) (ih (by omega))
  have hw : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
    intro x hx hx₀
    by_contra! hlt
    exact hx₀ (inv n le_rfl x (mem_ofParityCheck.mp hx) (by dsimp [r]; omega))
  refine ⟨hw, ?_, ?_⟩
  · rw [minDist_eq_minWeight, le_minWeight_iff]
    exact fun x hx hn ↦ by exact_mod_cast hw x hx hn
  · change n - h ≤ finrank F (ofParityCheck H)
    rw [finrank_ofParityCheck, Fintype.card_fin]
    exact Nat.sub_le_sub_left (by simpa using H.rank_le_card_height) _

/-- **Existence without a prescribed search order.**
Take a finite field of $q$ elements with decidable equality and integers $n>0$ and $d\ge2$.
Suppose the ball of radius $\max\{d-2,0\}$ in length $\max\{n-1,0\}$ has size below $q^h$.
Then an $h$-row check matrix on $n$ coordinates defines a code of dimension at least
$\max\{n-h,0\}$ in which distinct words differ on at least $d$ coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for an algorithm with a time bound.
The finite matrix existence implication under the strict ball-size condition is proved here
without a complexity analysis. -/
theorem exists_matrix (hn : 0 < n) (hd : 2 ≤ d)
    (hv : (∑ i ∈ range (d - 2 + 1), (n - 1).choose i * (Fintype.card F - 1) ^ i) <
      Fintype.card F ^ h) : ∃ H : Matrix (Fin h) (Fin n) F,
      (d : ℕ∞) ≤ (ofParityCheck H).minDist ∧ n - h ≤ finrank F (ofParityCheck H) := by
  let candidates := (univ : Finset (Fin h → F)).toList
  exact ⟨_, (parameters candidates (fun b ↦ mem_toList.mpr (mem_univ b)) hn hd hv).2⟩

end Cslib.CodingTheory.GreedyParityCheckColumns
