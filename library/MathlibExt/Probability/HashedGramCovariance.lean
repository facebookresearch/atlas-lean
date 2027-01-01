/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Covariance of inner products from one shared signed bucket sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. The exercise asks about estimating a single second frequency moment
using signed counters. Multiple shared buckets and the exact cross-query covariance formula are
proved here, not stated in the exercise.
-/

open Finset

namespace MathlibExt.Probability.HashedGramCovariance
open MathlibExt.Probability.FiniteProbability (expectation)

variable {I B H S : Type*} [Fintype I] [Fintype B] [DecidableEq B]
variable [Fintype H] [Fintype S]

private def sg {R : Type*} [Ring R] (b : Bool) : R := if b then -1 else 1

/-- **Signed bucket accumulator.** For finite keys $I$, a bucket assignment $h$, a sign bit
per key and a vector $x$, sum its signed entries within each bucket. True encodes minus one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76, uses unbucketed signed counters. The separate bucket indices here
allow several vectors to share one sketch map. -/
@[expose] public def sketch {R : Type*} [CommRing R] (h : I → B) (s : I → Bool) (x : I → R)
    (b : B) : R := ∑ i ∈ univ.filter (fun i ↦ h i = b), (if s i then -1 else 1) * x i

/-- **Bilinear Gram estimator.** Sketch both input vectors with the *same* buckets and
signs, then take the ordinary dot product in bucket space.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76, squares a single signed counter. Here the output is a bucketed inner
product for two possibly different vectors. -/
@[expose] public def gram {R : Type*} [CommRing R] (h : I → B) (s : I → Bool) (x y : I → R) :=
  ∑ b, sketch h s x b * sketch h s y b

omit [Fintype B] in
/-- **Merge and point updates.** With fixed buckets and signs, add summaries bucketwise.
An increment $d$ at key $i$ changes only bucket $h(i)$, by its signed increment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76, updates signed counters on arrival. Here the update and merge are
proved for arbitrary increments and bucket assignments. -/
public theorem updates [DecidableEq I] {R : Type*} [CommRing R] (h : I → B) (s : I → Bool)
    (x y : I → R) (i : I) (d : R) (b : B) : sketch h s (x + y) b = sketch h s x b + sketch h s y b ∧
    sketch h s (fun j ↦ if j = i then d else 0) b =
      if h i = b then (if s i then -1 else 1) * d else 0 := by
  constructor
  · simp [sketch, mul_add, sum_add_distrib]
  · simp [sketch, mul_ite]

/-- **Finite weighted expectation.** For real weights $p$ and a real function $f$ on a finite
type, the value is the weighted sum $\sum_s p(s)f(s)$. It is the expectation of $f$ when $p$ is
nonnegative with sum one; then nesting one such sum over bucket seeds and one over sign seeds,
as below, is the expectation under the product law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76, asks about expectation over sign hashes. Here finite real weights
permit arbitrary independent bucket and sign seed distributions. -/
public noncomputable abbrev mean {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) :=
  MathlibExt.Probability.FiniteProbability.expectation p f

/-- **Four-wise fair sign bits.** For every set of at most four distinct keys each Boolean
assignment has probability $2^{-|T|}$. Seed weights are nonnegative; the empty prescription
ensures normalization. This requires no higher independence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76, prescribes four-wise signs. Here their finite marginals are made
explicit for the shared-sketch calculation. -/
@[expose] public def FourWise (p : S → ℝ) (s : S → I → Bool) : Prop := (∀ z, 0 ≤ p z) ∧
  ∀ (T : Finset I), T.card ≤ 4 → ∀ a : T → Bool,
    ∑ z ∈ univ.filter (fun z ↦ (fun i : T ↦ s z i) = a), p z = 1 / 2 ^ T.card

private theorem avg_sum {Ω J : Type*} [Fintype Ω] (p : Ω → ℝ) (T : Finset J) (f : J → Ω → ℝ) :
    mean p (fun s ↦ ∑ j ∈ T, f j s) = ∑ j ∈ T, mean p (f j) := by
  simp only [mean, expectation, mul_sum]; rw [sum_comm]

private theorem avg_scale {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) (r : ℝ) :
    mean p (fun s ↦ r * f s) = r * mean p f := by
  simp only [mean, expectation, mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

omit [Fintype I] in
private theorem factor {p : S → ℝ} {s : S → I → Bool} (h : FourWise p s)
    (U : Finset I) (hu : U.card ≤ 4) (f : I → Bool → ℝ) :
    mean p (fun z ↦ ∏ i ∈ U, f i (s z i)) = ∏ i ∈ U, ((f i true + f i false) / 2) := by
  classical
  let r (z : S) (i : U) := s z i
  unfold mean expectation; rw [← sum_fiberwise univ r]
  calc _ = ∑ a : U → Bool, (1 / 2 ^ U.card) * ∏ i : U, f i (a i) := by
             apply Finset.sum_congr rfl; intro a _; rw [← h.2 U hu a, sum_mul]
             apply Finset.sum_congr rfl; intro z hz; congr 1
             rw [← (mem_filter.mp hz).2]; exact (prod_attach U _).symm
       _ = _ := by
         rw [← mul_sum, ← Fintype.prod_sum, prod_div_distrib]
         simp [div_eq_mul_inv, mul_comm, prod_attach U (fun i ↦ f i true + f i false)]

private def pairs [LinearOrder I] := (univ : Finset (I × I)).filter fun e ↦ e.1 < e.2

private def bit (e : I × I) (s : I → Bool) : ℝ := sg (s e.1) * sg (s e.2)
private def coeff (e : I × I) (x y : I → ℝ) := x e.1 * y e.2 + x e.2 * y e.1
private def col (h : I → B) (e : I × I) : ℝ := if h e.1 = h e.2 then 1 else 0

omit [Fintype I] in
private theorem pair_orth [LinearOrder I] {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s)
    {e f : I × I} (he : e.1 < e.2) (hf : f.1 < f.2) :
    mean p (fun z ↦ bit e (s z) * bit f (s z)) = if e = f then 1 else 0 := by
  classical
  let U : Finset I := {e.1, e.2, f.1, f.2}
  let v (j : I) (i : I) (b : Bool) : ℝ := if i = j then sg b else 1
  have each (j : I) (hj : j ∈ U) (z : S) : (∏ i ∈ U, v j i (s z i)) = sg (s z j) := by simp [v, hj]
  have H (z) : bit e (s z) * bit f (s z) = ∏ i ∈ U,
      ((v e.1 i (s z i) * v e.2 i (s z i)) * (v f.1 i (s z i) * v f.2 i (s z i))) := by
    simp only [prod_mul_distrib, bit]; simp [each, U] at *
  have card : U.card ≤ 4 := by dsimp [U]; grw [card_insert_le, card_insert_le, card_insert_le]; simp
  simp_rw [H]; rw [factor hp U card (fun i b ↦ (v e.1 i b * v e.2 i b) * (v f.1 i b * v f.2 i b))]
  by_cases hh : e = f
  · subst f; simp only [ite_true]; apply Finset.prod_eq_one; intro i _
    by_cases h1 : i = e.1 <;> by_cases h2 : i = e.2 <;> norm_num [v, sg, h1, h2, he.ne, he.ne']
  · rw [ite_eq_right hh]; have hn : e.1 ≠ f.1 ∨ e.2 ≠ f.2 := by grind
    rcases hn with h1 | h2
    · rcases lt_or_gt_of_ne h1 with hl | hl
      · apply prod_eq_zero (show e.1 ∈ U by simp [U]); simp [v, sg, he.ne, hl.ne, (hl.trans hf).ne]
      · apply prod_eq_zero (show f.1 ∈ U by simp [U]); simp [v, sg, hf.ne, hl.ne, (hl.trans he).ne]
    · rcases lt_or_gt_of_ne h2 with hl | hl
      · apply prod_eq_zero (show f.2 ∈ U by simp [U])
        simp [v, sg, hf.ne', hl.ne', (he.trans hl).ne']
      · apply prod_eq_zero (show e.2 ∈ U by simp [U])
        simp [v, sg, he.ne', hl.ne', (hf.trans hl).ne']

omit [Fintype I] in
private theorem centered {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s) {e : I × I}
    (he : e.1 ≠ e.2) : mean p (fun z ↦ bit e (s z)) = 0 := by
  classical
  let U : Finset I := {e.1, e.2}
  have H (z) : bit e (s z) = ∏ i ∈ U, (sg (s z i) : ℝ) := by simp [U, bit, he]
  simp_rw [H]; rw [factor hp U (by dsimp [U]; grw [card_insert_le]; simp) (fun _ b ↦ sg b)]
  exact prod_eq_zero (show e.1 ∈ U by simp [U]) (by norm_num [sg])

private theorem split_pairs [LinearOrder I] (f : I × I → ℝ) :
    (∑ e, f e) = (∑ i, f (i, i)) + ∑ e ∈ pairs, (f e + f e.swap) := by
  have diag : (∑ e : I × I, if e.1 = e.2 then f e else 0) = ∑ i, f (i, i) := by
    rw [Fintype.sum_prod_type]; simp
  have rev : (∑ e : I × I, if e.1 < e.2 then f e.swap else 0) =
      ∑ e : I × I, if e.2 < e.1 then f e else 0 :=
    Equiv.sum_comp (Equiv.prodComm I I) (fun e ↦ if e.2 < e.1 then f e else 0)
  rw [← diag, sum_add_distrib, pairs, sum_filter, sum_filter, rev, ← sum_add_distrib,
    ← sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _; split_ifs <;> grind

private theorem expand [LinearOrder I] (h : I → B) (s : I → Bool) (x y : I → ℝ) :
    gram h s x y - (∑ i, x i * y i) = ∑ e ∈ pairs, (coeff e x y * col h e) * bit e s := by
  let f (e : I × I) := if h e.1 = h e.2 then (sg (s e.1) * x e.1) * (sg (s e.2) * y e.2) else 0
  have full : gram h s x y = ∑ e, f e := by
    rw [Fintype.sum_prod_type, ← sum_fiberwise univ h]; unfold gram; apply Finset.sum_congr rfl
    intro b _; unfold sketch; rw [sum_mul]; apply Finset.sum_congr rfl; intro i hi
    rw [mul_sum, sum_filter]; apply Finset.sum_congr rfl; intro j _
    have hb := (mem_filter.mp hi).2; simp only [f, sg, hb]; by_cases he : h j = b
    · simp [he]
    · simp [he, Ne.symm he]
  have diag (i) : f (i, i) = x i * y i := by cases hh : s i <;> simp [f, sg, hh]
  have flip (e : I × I) : f e + f e.swap = (coeff e x y * col h e) * bit e s := by
    by_cases hh : h e.1 = h e.2 <;> simp [f, coeff, col, bit, hh, eq_comm]; ring
  rw [full, split_pairs]; simp only [diag, flip, add_sub_cancel_left]

private theorem energy [LinearOrder I] {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s)
    (A D : I × I → ℝ) : mean p (fun z ↦ (∑ e ∈ pairs, A e * bit e (s z)) *
      ∑ f ∈ pairs, D f * bit f (s z)) = ∑ e ∈ pairs, A e * D e := by
  have moment (e f : I × I) (he : e ∈ pairs) (hf : f ∈ pairs) :
      mean p (fun z ↦ A e * bit e (s z) * (D f * bit f (s z))) =
        if f = e then A e * D f else 0 := by
    simp_rw [mul_mul_mul_comm (A e) _ (D f)]
    rw [avg_scale, pair_orth hp (mem_filter.mp he).2 (mem_filter.mp hf).2]
    by_cases hh : e = f
    · subst f; simp
    · simp [hh, Ne.symm hh]
  simp only [Finset.sum_mul_sum]; simp_rw [avg_sum]; apply Finset.sum_congr rfl; intro e he
  calc _ = ∑ f ∈ pairs, if f = e then A e * D f else 0 := Finset.sum_congr rfl (moment e · he ·)
       _ = _ := by simp [he]

/-- **Unbiased for every fixed bucket assignment.** On any finite ordered key set, sketch
two real vectors with the same four-wise sign hash. Their estimated inner product has mean
their true inner product, even if the bucket assignment is fixed adversarially in advance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6(1), p. 76, asks for the mean of a squared signed counter. Here the
corresponding bilinear identity holds for an arbitrary fixed bucket map. -/
public theorem unbiased [LinearOrder I] {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s)
    (h : I → B) (x y : I → ℝ) : mean p (fun z ↦ gram h (s z) x y) = ∑ i, x i * y i := by
  have norm : ∑ z, p z = 1 := by simpa [funext_iff] using hp.2 ∅ (by simp) (fun _ ↦ false)
  have herr : mean p (fun z ↦ gram h (s z) x y - ∑ i, x i * y i) = 0 := by
    simp_rw [expand, avg_sum, avg_scale]; apply sum_eq_zero; intro e he
    rw [centered hp (ne_of_lt (mem_filter.mp he).2), mul_zero]
  simpa only [mean, expectation, mul_sub, sum_sub_distrib, ← sum_mul, norm, one_mul, sub_eq_zero] using herr

/-- **Mean with a shared random bucket map.** Let the sign seed weights $p$ be four-wise fair
and let the bucket seed weights $q$ be real numbers with sum one, not necessarily nonnegative.
For any two real vectors $x,y$ on the finite ordered key set, the $q$-weighted sum over bucket
seeds of the $p$-expectation of their sketch inner product equals $\sum_i x_iy_i$. When $q$ is
also nonnegative, this is the expected estimate under the product of the two laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6(1), p. 76, asks for scalar unbiasedness. Here independent bucket randomization
preserves conditional bilinear unbiasedness. -/
public theorem joint_mean [LinearOrder I] {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s)
    (q : H → ℝ) (hq : ∑ b, q b = 1) (h : H → I → B) (x y : I → ℝ) :
    mean q (fun b ↦ mean p (fun z ↦ gram (h b) (s z) x y)) = ∑ i, x i * y i := by
  simp_rw [unbiased hp]; simp only [mean, expectation, ← sum_mul, hq, one_mul]

/-- **Weighted covariance identity for two queries on one sketch.** For finite ordered keys
and finite buckets, let the sign seed weights $p$ be four-wise fair and let $q$ be arbitrary
real weights on the bucket seeds. For keys $i<j$ let $c_{ij}$ be the total $q$-weight of the
bucket seeds under which $i$ and $j$ share a bucket, and write $\mathrm{gram}(x,y)$ for the
sketch inner product of $x$ and $y$. For any four real vectors $x,y,u,v$, the
$q$-weighted sum over bucket seeds of the $p$-expectation of
$(\mathrm{gram}(x,y)-\sum_k x_ky_k)(\mathrm{gram}(u,v)-\sum_k u_kv_k)$ equals
$\sum_{i<j}c_{ij}(x_iy_j+x_jy_i)(u_iv_j+u_jv_i)$. When $q$ is nonnegative with sum one, the left
side is the covariance of the two estimates under the product law and $c_{ij}$ is the collision
probability of $i$ and $j$. Nothing is assumed about how collisions of different pairs
relate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6(1)–(2), p. 76, asks about a scalar second moment and variance bound. The exact
shared-bucket covariance for distinct vector pairs is proved here. -/
public theorem covariance [LinearOrder I] {p : S → ℝ} {s : S → I → Bool} (hp : FourWise p s)
    (q : H → ℝ) (h : H → I → B) (x y u v : I → ℝ) :
    mean q (fun b ↦ mean p (fun z ↦ (gram (h b) (s z) x y - ∑ i, x i * y i) *
      (gram (h b) (s z) u v - ∑ i, u i * v i))) =
    ∑ e ∈ (univ : Finset (I × I)).filter (fun e ↦ e.1 < e.2),
      (mean q (fun b ↦ if h b e.1 = h b e.2 then 1 else 0)) *
      (x e.1 * y e.2 + x e.2 * y e.1) * (u e.1 * v e.2 + u e.2 * v e.1) := by
  simp_rw [expand, energy hp, avg_sum]; apply Finset.sum_congr rfl; intro e _
  have he (b) : coeff e x y * col (h b) e * (coeff e u v * col (h b) e) =
      (coeff e x y * coeff e u v) * col (h b) e := by unfold col; split_ifs <;> ring
  simp_rw [he, avg_scale]; unfold col coeff; ring

omit [Fintype I] in
/-- **Pairwise uniform buckets give collision weight $1/m$.** Let $q$ be real weights on the
bucket seeds, let $i,j$ be two keys and let the bucket alphabet be nonempty and finite of size
$m$. If, for every ordered pair of bucket values $(b,c)$, the seeds with $h(i)=b$ and $h(j)=c$
have total $q$-weight $1/m^2$, then the seeds with $h(i)=h(j)$ have total $q$-weight $1/m$.
Nothing is assumed about the bucket values at any other key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76, uses random signs without buckets. The bucket hypothesis here is
separate from the four-wise sign law. -/
public theorem uniform_collision [Nonempty B] (q : H → ℝ) (h : H → I → B) (i j : I)
    (hu : ∀ b c, mean q (fun a ↦ if h a i = b ∧ h a j = c then 1 else 0) =
      1 / (Fintype.card B : ℝ) ^ 2) :
    mean q (fun a ↦ if h a i = h a j then 1 else 0) = 1 / (Fintype.card B : ℝ) := by
  have split (a) : (if h a i = h a j then (1 : ℝ) else 0) =
      ∑ b, if h a i = b ∧ h a j = b then 1 else 0 := by
    simp [ite_and, eq_comm]
  simp_rw [split, avg_sum, hu]; simp [div_eq_mul_inv]; field_simp

/-- **Weighted squared Frobenius error of a whole Gram matrix.** Sketch a finite family of
real vectors $X_r$ with one bucket map and one sign seed for all entries, where the sign seed
weights $p$ are four-wise fair and the bucket seed weights $q$ are arbitrary reals. For keys
$i<j$ let $c_{ij}$ be the total $q$-weight of the bucket seeds under which $i$ and $j$ share a
bucket, and let $X_{\cdot i}=(X_r(i))_r$ be the column at $i$. Then the $q$-weighted sum over
bucket seeds of the $p$-expectation of $\sum_{r,t}(\mathrm{gram}(X_r,X_t)-\sum_k X_r(k)X_t(k))^2$
equals
$\sum_{i<j}2c_{ij}(\|X_{\cdot i}\|^2\|X_{\cdot j}\|^2+\langle X_{\cdot i},X_{\cdot j}\rangle^2)$.
When $q$ is nonnegative with sum one, the left side is the expected squared Frobenius error
and $c_{ij}$ is the collision probability of $i$ and $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6(2), p. 76, asks for a scalar variance bound. The Gram matrix formula here
instead sums the exact mean-square errors of shared queries. -/
public theorem frobenius [LinearOrder I] {J : Type*} [Fintype J] {p : S → ℝ} {s : S → I → Bool}
    (hp : FourWise p s) (q : H → ℝ) (h : H → I → B) (X : J → I → ℝ) :
    mean q (fun b ↦ mean p (fun z ↦ ∑ r, ∑ t,
      (gram (h b) (s z) (X r) (X t) - ∑ i, X r i * X t i) ^ 2)) =
    ∑ e ∈ (univ : Finset (I × I)).filter (fun e ↦ e.1 < e.2),
      2 * mean q (fun b ↦ if h b e.1 = h b e.2 then 1 else 0) *
      ((∑ r, X r e.1 ^ 2) * (∑ r, X r e.2 ^ 2) + (∑ r, X r e.1 * X r e.2) ^ 2) := by
  simp_rw [avg_sum, sq, covariance hp]
  conv_lhs => arg 2; intro r; rw [sum_comm]
  rw [sum_comm]; apply Finset.sum_congr rfl; intro e _
  let c := mean q (fun b ↦ if h b e.1 = h b e.2 then 1 else 0)
  let A (r) := X r e.1; let B (r) := X r e.2
  change (∑ r, ∑ t, c * (A r * B t + B r * A t) * (A r * B t + B r * A t)) = _
  have sep (f g : J → ℝ) : (∑ r, ∑ t, f r * g t) = (∑ r, f r) * ∑ t, g t :=
    (Fintype.sum_mul_sum ..).symm
  have expand (r t) : c * (A r * B t + B r * A t) * (A r * B t + B r * A t) =
      c * ((A r * A r) * (B t * B t) + (B r * B r) * (A t * A t) +
        2 * ((A r * B r) * (A t * B t))) := by ring
  simp_rw [expand, ← mul_sum (a := c), sum_add_distrib, ← mul_sum (a := (2 : ℝ))]
  simp only [sep]; dsimp [c, A, B]; ring

/-- **One simultaneous error bound.** Sketch all rows $X_r$ of a finite real data matrix with
shared buckets and signs, and let $p$ (sign seeds) and $q$ (bucket seeds) be nonnegative real
weights, not necessarily summing to one. For every $\varepsilon>0$, $\varepsilon^2$ times the
total weight of the seed pairs for which some Gram entry errs by at least $\varepsilon$ in
absolute value is at most the weighted sum of the squared Frobenius errors
$\sum_{r,t}(\mathrm{gram}(X_r,X_t)-\sum_k X_r(k)X_t(k))^2$. When $p$ and $q$ also sum to one,
this bounds $\varepsilon^2$ times the probability, under the product law, that some entry errs
by at least $\varepsilon$ by the expected squared Frobenius error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6(3), p. 76, asks for accuracy of a scalar estimate. This simultaneous
absolute-error statement instead covers a whole Gram matrix. -/
public theorem simultaneous {J : Type*} [Fintype J] (p : S → ℝ) (q : H → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ b, 0 ≤ q b) (s : S → I → Bool) (h : H → I → B)
    (X : J → I → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let D (b z) (r t : J) := gram (h b) (s z) (X r) (X t) - ∑ i, X r i * X t i
    ε ^ 2 * mean q (fun b ↦ mean p (fun z ↦ if ∃ r t, ε ≤ |D b z r t| then 1 else 0)) ≤
      mean q (fun b ↦ mean p (fun z ↦ ∑ r, ∑ t, (D b z r t) ^ 2)) := by
  intro D
  rw [← avg_scale]; unfold mean expectation; apply sum_le_sum; intro b _
  apply mul_le_mul_of_nonneg_left _ (hq b)
  dsimp only; rw [mul_sum]; apply sum_le_sum; intro z _; rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  split_ifs with he
  · obtain ⟨r, t, hh⟩ := he; rw [mul_one]
    have ht := single_le_sum (s := univ) (fun j _ ↦ sq_nonneg (D b z r j)) (mem_univ t)
    have hr := single_le_sum (s := univ)
      (fun i _ ↦ sum_nonneg (s := univ) (fun j _ ↦ sq_nonneg (D b z i j))) (mem_univ r)
    have hl : ε ^ 2 ≤ (D b z r t) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ hε.le hh 2
    exact hl.trans (ht.trans hr)
  · simp only [mul_zero]; exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _

end MathlibExt.Probability.HashedGramCovariance
