/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Nash bargaining over finite contract lotteries -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ContractLotteryBargaining

open Finset

/-- **Product of expected contract gains.** A contract $i$ gives the two players gains $a_i,b_i$
over disagreement. For a probability law $q$ on contracts, evaluate the Nash product of the two
*expected gains*. This is different from the expected product of the two gains at the realized
contract. Only `certificate` below assumes that every contract has nonnegative gains, that is, meets
both players' disagreement values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the Nash gain
product. The finite-lottery objective is defined here. -/
def product {I : Type*} [Fintype I] (a b q : I → ℝ) := (∑ i, q i * a i) * (∑ i, q i * b i)

private theorem supports (A B x y : ℝ) (ha : 0 < A) (hb : 0 < B) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (h : B * x + A * y ≤ 2 * A * B) : x * y ≤ A * B ∧ (x * y=A * B → x=A ∧ y=B) := by
  have pos := mul_pos ha hb
  have left := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 2 * A * B + (B * x + A * y))
  have sq := sq_nonneg (B * x - A * y)
  constructor
  · by_contra! gt; nlinarith [mul_pos pos (sub_pos.mpr gt)]
  · intro eq; have bal : B * x - A * y=0 := by
      apply sq_eq_zero_iff.mp; nlinarith [congrArg ((4 * A * B) * ·) eq]
    have both : B * x + A * y=2 * A * B := by
      by_contra neq; have lt := lt_of_le_of_ne h neq
      have strict := mul_pos (sub_pos.mpr lt) (by positivity : 0 < 2 * A * B + (B * x + A * y))
      nlinarith [congrArg ((4 * A * B) * ·) eq, congrArg (· ^ 2) bal]
    constructor
    · apply mul_left_cancel₀ hb.ne'; linarith
    · apply mul_left_cancel₀ ha.ne'; linarith

/-- **A contractwise test for every lottery.** Let a proposed law have positive expected
gains $A,B$. It maximizes the Nash product over all lotteries on the same menu exactly when
$Ba_i+Ab_i≤2AB$ for every contract $i$. Under these inequalities another lottery is optimal
exactly when it has both of the same expected gains, even if it uses entirely different
contracts. Nonnegative individual gains and a strictly positive candidate pair are required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, defines the bargaining
objective. The test on a finite contract menu and the equality condition are proved here. -/
theorem certificate {I : Type*} [Fintype I] (a b p : I → ℝ) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (np : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1) : let A := ∑ i, p i * a i; let B := ∑ i, p i * b i
    let law := fun q : I → ℝ => (∀ i, 0 ≤ q i) ∧ (∑ i, q i)=1
    let test := ∀ i, B * a i + A * b i ≤ 2 * A * B
    0 < A → 0 < B → ((∀ q, law q → product a b q ≤ A * B) ↔ test) ∧ (test → ∀ q, law q →
      (product a b q = A * B ↔ (∑ i, q i * a i)=A ∧ (∑ i, q i * b i)=B)) := by
  classical
  intro A B law test ha hb
  have sufficesTest (h : test) (q) (ok : law q) := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (ok.1 i)
  have bound (h : test) (q) (ok : law q) :
      B * (∑ i, q i * a i) + A * (∑ i, q i * b i) ≤ 2 * A * B := by
    have m := sufficesTest h q ok
    simp_rw [mul_add, mul_left_comm (q _) B, mul_left_comm (q _) A, sum_add_distrib,← mul_sum] at m
    simpa only [← sum_mul, ok.2, one_mul] using m
  have compare (h : test) (q) (ok : law q) := supports A B _ _ ha hb
    (sum_nonneg (fun i _ => mul_nonneg (ok.1 i) (na i)))
    (sum_nonneg (fun i _ => mul_nonneg (ok.1 i) (nb i))) (bound h q ok)
  refine ⟨⟨?_, fun h q ok => (compare h q ok).1⟩, ?_⟩
  · intro opt i; by_contra! bad
    let dx := a i - A; let dy := b i - B; let G := B * dx + A * dy
    have gp : 0 < G := by dsimp [G, dx, dy]; linarith
    let den := G+|dx * dy|+1; have dp : 0 < den := by dsimp [den]; positivity
    let t := G / den; have tz : 0 < t := div_pos gp dp
    have tu : t ≤ 1 := (div_le_one dp).2 (by dsimp [den]; linarith [abs_nonneg (dx * dy)])
    have id : t * den=G := div_mul_cancel₀ _ dp.ne'
    let q := fun j => (1 - t) * p j + (if j=i then t else 0)
    have ok : law q := by
      constructor
      · intro j; dsimp [q]; split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.mpr tu) (np j)]
      · dsimp [q]; rw [sum_add_distrib,← mul_sum, mass]; simp
    have mix (f : I → ℝ) : (∑ j, q j * f j) = (1 - t) * (∑ j, p j * f j) + t * f i := by
      dsimp [q]; simp_rw [add_mul, mul_assoc, ite_mul, zero_mul, sum_add_distrib,← mul_sum]; simp
    have u := opt q ok; dsimp [product] at u; rw [mix, mix] at u
    change ((1 - t) * A + t * a i) * ((1 - t) * B + t * b i) ≤ A * B at u
    have good : 0 < G + t * (dx * dy) := by
      have absorb : 0 ≤ |dx * dy|+dx * dy := by linarith [neg_abs_le (dx * dy)]
      dsimp [den] at id; nlinarith [mul_nonneg tz.le absorb, mul_pos tz gp]
    have gain := mul_pos tz good
    dsimp [G, dx, dy] at gain; nlinarith
  · intro h q ok; refine ⟨(compare h q ok).2, ?_⟩; rintro ⟨X, Y⟩; dsimp [product]; rw [X, Y]

/-- **Optimal mixing on a crossing pair.** Move from contract $(a,b)$ to $(a+g,b-h)$ with
probability $t$, where $g,h>0$; the gains themselves may have any sign. The unique maximizer $t$ of
the product of expected gains on $[0,1]$ is $(gb-ha)/(2gh)$ clipped to the interval. A boundary
optimum may therefore be deterministic even when the two contracts are incomparable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, maximizes the gain
product. The crossing-contract lottery formula is proved here. -/
theorem crossing (a b g h : ℝ) (gp : 0 < g) (hp : 0 < h) : let k := (g * b - h * a) / (2 * g * h)
    let t := max 0 (min 1 k); let P := fun x : ℝ => (a + g * x) * (b - h * x)
    t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, P x ≤ P t ∧ (P x=P t ↔ x=t) := by
  intro k t P; have den : 0 < 2 * g * h := by positivity
  have id : k * (2 * g * h) = g * b - h * a := div_mul_cancel₀ _ den.ne'
  have diff (x y : ℝ) : P y - P x = (g * h) * ((x - k) ^ 2 - (y - k) ^ 2) := by
    dsimp [P]; nlinarith [congrArg (x * ·) id, congrArg (y * ·) id]
  refine ⟨⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩, ?_⟩
  intro x hx; have z : (x - t) * (t - k) ≥ 0 := by
    dsimp [t]; simp only [min_def, max_def]; split_ifs <;>
      first | apply mul_nonneg <;> linarith [hx.1, hx.2]
            | apply mul_nonneg_of_nonpos_of_nonpos <;> linarith [hx.1, hx.2]
            | ring_nf; simp
  have H : (x - t) ^ 2 ≤ (x - k) ^ 2 - (t - k) ^ 2 := by linarith
  constructor
  · linarith [diff x t, mul_nonneg (mul_pos gp hp).le ((sq_nonneg _).trans H)]
  · constructor
    · intro eq; by_contra neq
      have pos := mul_pos (mul_pos gp hp) ((sq_pos_of_ne_zero (sub_ne_zero.mpr neq)).trans_le H)
      linarith [diff x t]
    · rintro rfl; rfl

end MathlibExt.GameTheory.ContractLotteryBargaining
