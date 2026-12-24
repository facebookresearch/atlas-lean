/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Pooled anchor-return swaps control complete transcript errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies finite walk contraction. The
repeated-return survey and pathwise-payoff stability bound for persistent transition mixtures are
local.
-/

@[expose] public section

namespace MathlibExt.Probability.AnchoredSwapTranscriptBound
open Finset

/-- **Expected payoff of an entire finite walk transcript from a named start.**
For a real matrix $K$ on a finite set $I$, $h \in \mathbb{N}$, $i \in I$ and a real function
$f$ on finite lists of elements of $I$: $\mathrm{reward}_K(0,i,f) = f([\,])$ and
$\mathrm{reward}_K(h+1,i,f) = \sum_{j \in I} K(i,j)\,\mathrm{reward}_K(h,j,\,w \mapsto f(j :: w))$.
The start $i$ is not in the list. When $K$ has nonnegative entries and unit row sums, this is
the expected value of $f$ on the first $h$ states after $i$ of the Markov chain with transition
matrix $K$ started at $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies endpoint probabilities of finite
walks. Whole-transcript payoffs are used here for the comparison with independent draws. -/
def reward {I : Type*} [Fintype I] (K : I → I → ℝ) : ℕ → I → (List I → ℝ) → ℝ
  | 0,_,f => f []
  | h+1,i,f => ∑ j,K i j*reward K h j (fun w ↦ f (j::w))

private theorem propagate {I : Type*} [Fintype I] (A B : I → I → ℝ)
    (na : ∀ i j, 0 ≤ A i j) (sa : ∀ i, ∑ j, A i j = 1)
    (nb : ∀ i j, 0 ≤ B i j) (sb : ∀ i, ∑ j, B i j = 1) (D : ℝ)
    (gap : ∀ i, (∑ j, |A i j - B i j|) ≤ D) (t : ℕ) (i : I) (f : List I → ℝ) (ok : ∀ w, |f w| ≤ 1) :
    |reward A t i f-reward B t i f|≤t*D := by
  have bd (h j g) (cap : ∀ w,|g w|≤1) : |reward B h j g|≤1 := by
    induction h generalizing j g with
    | zero => exact cap []
    | succ h ih =>
      apply (abs_sum_le_sum_abs _ _).trans; rw [←sb j]; apply sum_le_sum; intro k _
      rw [abs_mul,abs_of_nonneg (nb j k)]
      exact mul_le_of_le_one_right (nb j k) (ih _ _ (fun w ↦ cap (k::w)))
  induction t generalizing i f with
  | zero => simp [reward]
  | succ t ih =>
    let U := fun j ↦ reward A t j (fun w ↦ f (j::w))
    let V := fun j ↦ reward B t j (fun w ↦ f (j::w))
    have localGap (j) : |A i j*U j-B i j*V j|≤A i j*(t*D)+|A i j-B i j| := by
      rw [show A i j*U j-B i j*V j=A i j*(U j-V j)+(A i j-B i j)*V j by ring]
      apply (abs_add_le ..).trans; rw [abs_mul,abs_mul,abs_of_nonneg (na i j)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih j _ (fun w ↦ ok (j::w))) (na i j))
        (mul_le_of_le_one_right (abs_nonneg _) (bd _ j _ (fun w ↦ ok (j::w))))
    change |(∑ j,A i j*U j)-(∑ j,B i j*V j)|≤_
    rw [←sum_sub_distrib]; apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun j _ ↦ localGap j)).trans
    rw [sum_add_distrib,←sum_mul,sa,one_mul,Nat.cast_succ]; linarith only [gap i]

private theorem oneTable {I : Type*} [Fintype I] (K : I → I → ℝ) (a : I) (δ : ℝ) (dp : 0 < δ)
    (pos : ∀ i j, 0 ≤ K i j) (st : ∀ i, ∑ j, K i j = 1) (links : ∀ i, δ ≤ K a i ∧ δ ≤ K i a) :
    let H := fun (j b : I) ↦ K a j*K b a*(K a a*K j b-K j a*K a b)
    ∀ j, δ^3*(∑ b,|K j b-K a b|)≤2*∑ e : I × I, |H e.1 e.2| := by
  intro H j
  let d := fun b ↦ K a a*K j b-K j a*K a b
  let T := ∑ b,|d b|
  have id : (∑ b,d b)=K a a-K j a := by simp only [d,sum_sub_distrib,←mul_sum,st,mul_one]
  have cap : |K a a-K j a|≤T := by rw [←id]; exact abs_sum_le_sum_abs ..
  have entry (b) : δ*|K j b-K a b|≤|d b|+K a b*T := by
    apply (mul_le_mul_of_nonneg_right (links a).1 (abs_nonneg _)).trans
    rw [←abs_of_nonneg (pos a a),←abs_mul]
    have e : K a a*(K j b-K a b)=d b-K a b*(K a a-K j a) := by dsimp [d]; ring
    rw [e]; apply (abs_sub ..).trans; rw [abs_mul,abs_of_nonneg (pos a b)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (pos a b))
  have scale : δ*(∑ b,|K j b-K a b|)≤2*T := by
    have s := sum_le_sum (s:=univ) (fun b _ ↦ entry b)
    rw [←mul_sum,sum_add_distrib,←sum_mul,st,one_mul] at s; dsimp only [T]; linarith only [s]
  have lower (b) : δ^2*|d b|≤|H j b| := by
    change _≤|K a j*K b a*d b|; rw [abs_mul,abs_of_nonneg (mul_nonneg (pos a j) (pos b a)),pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (links j).1 (links b).2 dp.le (pos a j))
        (abs_nonneg _)
  have localSum := sum_le_sum (s:=univ) (fun b _ ↦ lower b); rw [←mul_sum] at localSum
  have full : (∑ b,|H j b|)≤∑ e : I × I, |H e.1 e.2| := by
    rw [Fintype.sum_prod_type]
    exact single_le_sum (fun k _ ↦ sum_nonneg (fun b _ ↦ abs_nonneg (H k b))) (mem_univ j)
  nlinarith only [mul_le_mul_of_nonneg_left scale (sq_nonneg δ),localSum.trans full]

/-- **A pooled eight-step anchor audit bounds memory in transcripts of every horizon.**
Let $I$ and $E$ be finite sets, $a \in I$, $\delta > 0$, $w_e \ge 0$ for $e \in E$, and for
each $e$ let $K_e$ be a matrix on $I$ with nonnegative entries, unit row sums, and
$K_e(a,i) \ge \delta$, $K_e(i,a) \ge \delta$ for all $i \in I$. Put
$P_e(j,b) = K_e(a,a)K_e(a,j)K_e(j,b)K_e(b,a)$ and $Q_e(j,b) = K_e(a,j)K_e(j,a)K_e(a,b)K_e(b,a)$,
and let $\bar K_e(i',j) = K_e(a,j)$ (independent draws from the anchor row). Then for every
$h \in \mathbb{N}$, every $i \in I$ and every $f$ with $|f(p)| \le 1$ for all lists $p$,

$$\delta^6 \sum_{e \in E} w_e \big(\mathrm{reward}_{K_e}(h,i,f) -
\mathrm{reward}_{\bar K_e}(h,i,f)\big)^2 \le 4h^2|I|^2 \sum_{e \in E} w_e
\sum_{j,b \in I} \big(P_e(j,b)^2 + Q_e(j,b)^2 - 2P_e(j,b)Q_e(j,b)\big).$$

Here $P_e(j,b)$ and $Q_e(j,b)$ are the probabilities, in environment $e$, of the four-step
returns through the states $(a,a,j,b,a)$ and $(a,j,a,b,a)$, so the right side pools
eight-step measurements taken under a common environment. The weights $w_e$ need not sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies contraction of finite walks. The
repeated anchor-return audit and its control of hidden-environment transcript errors are derived
here. -/
theorem audit {I E : Type*} [Fintype I] [Fintype E] (a : I) (w : E → ℝ) (K : E → I → I → ℝ)
    (δ : ℝ) (dp : 0 < δ) (weight : ∀ e, 0 ≤ w e) (pos : ∀ e i j, 0 ≤ K e i j)
    (rows : ∀ e i, ∑ j, K e i j = 1) (links : ∀ e i, δ ≤ K e a i ∧ δ ≤ K e i a)
    (t : ℕ) (i : I) (f : List I → ℝ) (cap : ∀ p, |f p| ≤ 1) :
    let P := fun e (j b : I) ↦ K e a a*K e a j*K e j b*K e b a
    let Q := fun e (j b : I) ↦ K e a j*K e j a*K e a b*K e b a
    let diff := fun e ↦ reward (K e) t i f-reward (fun _ ↦ K e a) t i f
    δ^6*(∑ e,w e*(diff e)^2) ≤ 4*(t:ℝ)^2*(Fintype.card I:ℝ)^2*
      (∑ e,w e*(∑ u : I × I, ((P e u.1 u.2)^2+(Q e u.1 u.2)^2-2*(P e u.1 u.2)*(Q e u.1 u.2)))) := by
  intro P Q diff
  let h := fun e (v : I × I) ↦ P e v.1 v.2-Q e v.1 v.2
  have bound (e) : δ^6*(diff e)^2≤4*(t:ℝ)^2*(Fintype.card I:ℝ)^2*(∑ u,(h e u)^2) := by
    let L := ∑ u,|h e u|
    have eq (j b) : K e a j*K e b a*(K e a a*K e j b-K e j a*K e a b)=h e (j,b) := by
      dsimp only [h,P,Q]
      ring
    let D := 2*L/δ^3
    have limit (j) : (∑ b,|K e j b-K e a b|)≤D := by
      apply (le_div_iff₀ (pow_pos dp 3)).2; rw [mul_comm]
      simpa only [eq,L] using oneTable (K e) a δ dp (pos e) (rows e) (links e) j
    have price := propagate (K e) (fun _ ↦ K e a) (pos e) (rows e) (fun _ ↦ pos e a) (fun _ ↦
        rows e a) D limit t i f cap
    change |diff e|≤(t:ℝ)*(2*L/δ^3) at price
    have raw : δ^3*|diff e|≤2*t*L := by
      rw [mul_div_assoc',le_div_iff₀ (pow_pos dp 3)] at price; linarith only [price]
    have cs := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (I×I))) (f:=fun v ↦ |h e v|)
    simp only [card_univ,Fintype.card_prod,Nat.cast_mul,sq_abs] at cs
    have ll : 0≤L := sum_nonneg (fun _ _ ↦ abs_nonneg _)
    have sq := mul_self_le_mul_self (mul_nonneg (pow_nonneg dp.le _) (abs_nonneg _)) raw
    have x : δ^6*(diff e)^2=(δ^3*|diff e|)^2 := by rw [mul_pow,sq_abs]; ring
    rw [x]; nlinarith only [sq,mul_le_mul_of_nonneg_left cs (show 0≤4*(t:ℝ)^2 by positivity)]
  rw [mul_sum,mul_sum]; apply sum_le_sum; intro e _
  have id (u) : (P e u.1 u.2)^2+(Q e u.1 u.2)^2-2*(P e u.1 u.2)*(Q e u.1 u.2)=(h e u)^2 := by
    dsimp only [h]
    ring
  simp_rw [id]; nlinarith only [mul_le_mul_of_nonneg_left (bound e) (weight e)]

end MathlibExt.Probability.AnchoredSwapTranscriptBound
