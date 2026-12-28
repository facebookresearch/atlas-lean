/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# High-rate parameter design for multilevel concatenation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, asks for large-alphabet code
families. Here numerical threshold designs and finite conditional distance/rate bounds are
proved; the constituent codes and their existence are not constructed.
-/

public section

namespace InformationTheory.MultilevelTradeoff

open Finset Real Set

/-- **Multilevel concatenated word.**
There are $c$ layers, with message types $M_i$ and outer symbol types $A_i$. Apply each
outer map to its message and pass the resulting symbol tuple at each of the $n$ positions
through one common length-$T$ inner encoder. Output indices pair outer and inner positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12, pp. 197–198, defines the encoder with linear
finite-field component codes. Here the coordinate map is defined more generally for message and
symbol types with supplied maps. -/
@[expose] def compose {c n T : ℕ} {M A : Fin c → Type*} {B : Type*}
    (outer : ∀ i, M i → Fin n → A i) (inner : ((i : Fin c) → A i) → Fin T → B)
    (m : (i : Fin c) → M i) (z : Fin n × Fin T) : B := inner (fun i ↦ outer i (m i) z.1) z.2

private lemma hd_sum {ι : Type*} [Fintype ι] {B : Type*} [DecidableEq B] (x y : ι → B) :
    (hammingDist x y : ℝ) = ∑ i, if x i ≠ y i then (1 : ℝ) else 0 := by
  rw [sum_boole]; rfl

-- Apply the component guarantees at the first layer in which the messages differ.
private theorem distance_product {c n T : ℕ} {M A : Fin c → Type*} {B : Type*} [DecidableEq B]
    [∀ i, DecidableEq (A i)] (outer : ∀ i, M i → Fin n → A i)
    (inner : ((i : Fin c) → A i) → Fin T → B) {b D : Fin c → ℝ} {a : ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (ho : ∀ i (x y : M i), x ≠ y → D i * n ≤ hammingDist (outer i x) (outer i y))
    (hi : ∀ i (x y : (j : Fin c) → A j), (∀ j < i, x j = y j) → x i ≠ y i →
      b i * T ≤ hammingDist (inner x) (inner y)) (hprod : ∀ i, a ≤ b i * D i)
    {m m' : (i : Fin c) → M i} (hne : m ≠ m') :
    a * n * T ≤ hammingDist (compose outer inner m) (compose outer inner m') := by
  classical
  let S := univ.filter (fun i ↦ m i ≠ m' i)
  have hS : S.Nonempty := by
    by_contra! h; apply hne; funext i; by_contra hn
    have hm : i ∈ S := by simp [S, hn]
    simp [h] at hm
  let i := S.min' hS
  have hdiff : m i ≠ m' i := (mem_filter.mp (S.min'_mem hS)).2
  have hearly (j) (hj : j < i) : m j = m' j := by
    by_contra hn; exact hj.not_ge (S.min'_le j (by simp [S, hn]))
  let X (k : Fin n) (j : Fin c) := outer j (m j) k
  let Y (k : Fin n) (j : Fin c) := outer j (m' j) k
  have h₁ := ho i _ _ hdiff
  rw [hd_sum] at h₁
  have h₂ (k) : (if X k i ≠ Y k i then 1 else 0 : ℝ) * (b i * T) ≤
      ∑ t, if inner (X k) t ≠ inner (Y k) t then (1 : ℝ) else 0 := by
    by_cases h : X k i ≠ Y k i
    · simpa [h, hd_sum] using hi i (X k) (Y k) (fun j hj ↦ by simp [X, Y, hearly j hj]) h
    · simp only [ite_eq_right h, zero_mul]
      exact sum_nonneg fun t _ ↦ by split <;> norm_num
  rw [hd_sum, Fintype.sum_prod_type]
  have h₃ := mul_le_mul_of_nonneg_right (hprod i)
    (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg T) : (0 : ℝ) ≤ n * T)
  calc a * n * T ≤ (D i * n) * (b i * T) := by nlinarith only [h₃]
       _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (hb i) (Nat.cast_nonneg T))).trans
         (by rw [sum_mul]; exact sum_le_sum fun k _ ↦ h₂ k)

/-- **Sum of design losses.**
For $c$ layers with positive nested redundancy thresholds $b_0,\ldots,b_c$ ending at $b_c=1$,
use $b_0$ plus the sum of $\delta b_{i+1}/b_i$. The $i$th inner layer occupies a fraction
$b_{i+1}-b_i$ of an inner block. `ideal_redundancy` relates this sum to the redundancy at ideal
outer rates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, gives a two-level hint and
asks for a multilevel code-rate extension. The nested-threshold sum and its $c\delta$
correction are the numerical design used here. -/
@[expose] noncomputable def loss (c : ℕ) (δ : ℝ) (b : ℕ → ℝ) :=
  b 0 + ∑ i ∈ range c, δ * b (i + 1) / b i

/-- **Rate bound from layer widths and outer rates.**
Let $0<b_0\le\cdots\le b_c=1$. Layer $i$ occupies $b_{i+1}-b_i$ of the inner block and its
outer rate is $R_i\ge1-\delta/b_i-\eta$. Redundancy of the resulting weighted total rate is
at most the design loss minus $c\delta$, plus $(1-b_0)\eta$. The latter is the rate slack
paid on occupied coordinates, not a separate full penalty for each layer.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(1),(5)–(6), p. 198, asks for the linear-code
rate identity and for high-rate families. The bound with finite constituent slack $(1-b_0)\eta$
is derived here under the specified layer assumptions. -/
theorem rate_from_layers (c : ℕ) (δ η : ℝ) (b R : ℕ → ℝ) (hend : b c = 1)
    (hb : ∀ i < c, 0 < b i) (hmono : ∀ i < c, b i ≤ b (i + 1))
    (hr : ∀ i < c, 1 - δ / b i - η ≤ R i) :
    1 - ∑ i ∈ range c, (b (i + 1) - b i) * R i ≤ loss c δ b - c * δ + (1 - b 0) * η := by
  have hw := sum_range_sub b c
  rw [hend] at hw
  have h (i) (hi : i ∈ range c) : (b (i + 1) - b i) * (1 - δ / b i - η) ≤
      (b (i + 1) - b i) * R i := mul_le_mul_of_nonneg_left (hr i (mem_range.mp hi))
        (sub_nonneg.mpr (hmono i (mem_range.mp hi)))
  have he (i) (hi : i ∈ range c) : (b (i + 1) - b i) * (1 - δ / b i - η) =
      (b (i + 1) - b i) - δ * b (i + 1) / b i + δ - (b (i + 1) - b i) * η := by
    field_simp [(hb i (mem_range.mp hi)).ne']; ring
  have hh := sum_le_sum h
  simp only [sum_congr rfl he, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul, hw] at hh
  unfold loss; linarith

/-- **Exact redundancy with ideal normalized rates.**
For positive thresholds $b_0,\ldots,b_c$ with $b_c=1$ and target $\delta$, use ideal
outer rates $R_i=1-\delta/b_i$. The redundancy of their width-weighted sum is exactly the
loss objective minus $c\delta$. For a feasible rate design the thresholds are nondecreasing
and each $b_i$ is at least $\delta$; the algebraic identity itself does not require these.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, motivates an ideal
Singleton-rate calculation. Equality to the normalized loss minus $c\delta$ is an algebraic
identity derived here, not a code-existence statement. -/
theorem ideal_redundancy (c : ℕ) (δ : ℝ) (b : ℕ → ℝ) (hb : ∀ i < c, 0 < b i) (hend : b c = 1) :
    1 - ∑ i ∈ range c, (b (i + 1) - b i) * (1 - δ / b i) = loss c δ b - c * δ := by
  have he (i) (hi : i ∈ range c) : (b (i + 1) - b i) * (1 - δ / b i) =
      (b (i + 1) - b i) - δ * b (i + 1) / b i + δ := by
    field_simp [(hb i (mem_range.mp hi)).ne']; ring
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, sum_range_sub, hend, loss]
  simp; ring

private noncomputable def term (δ : ℝ) (b : ℕ → ℝ) (c i : ℕ) :=
  if i = c then b 0 else δ * b (i + 1) / b i

/-- **Telescoping product of the design losses.**
For $c$ levels, target $\delta$ and positive thresholds $b_0,\dots,b_c$, multiply the first
loss $b_0$ by each $\delta b_{i+1}/b_i$. All intermediate thresholds cancel, leaving
$\delta^c b_c$, or just $\delta^c$ at the usual endpoint $b_c=1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, asks for rate guarantees. The
telescoping product of the particular nested-threshold loss terms is an auxiliary identity
proved here. -/
theorem telescope (δ : ℝ) (b : ℕ → ℝ) (c : ℕ) (hp : ∀ i ≤ c, 0 < b i) :
    b 0 * (∏ i ∈ range c, δ * b (i + 1) / b i) = δ ^ c * b c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [prod_range_succ, ← mul_assoc, ih (fun i h ↦ hp i (by omega)), pow_succ]
    field_simp [(hp c (by omega)).ne']

/-- **Optimality of the balanced design bound.**
For $\delta>0$ and positive thresholds $b_0,\dots,b_c$ with $b_c=1$, the sum of the $c+1$
losses is at least $(c+1)\delta^{c/(c+1)}$. The proof combines `telescope` with the AM–GM
inequality. This lower bound concerns
the design expression itself; it is not a lower bound on redundancy of arbitrary codes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, asks for code-rate lower
bounds. The lower bound $(c+1)\delta^{c/(c+1)}$ is proved here only for the chosen sum of
design losses, not for code redundancy in general. -/
theorem loss_lower (c : ℕ) {δ : ℝ} (hd : 0 < δ) (b : ℕ → ℝ) (hp : ∀ i ≤ c, 0 < b i)
    (hend : b c = 1) : (c + 1 : ℕ) * δ ^ ((c : ℝ) / (c + 1)) ≤ loss c δ b := by
  have hs : ∑ i ∈ range (c + 1), term δ b c i = loss c δ b := by
    rw [sum_range_succ, loss]; simp only [term, ite_true, eq_self]; rw [add_comm]
    congr 1; apply sum_congr rfl; intro i hi; simp [(mem_range.mp hi).ne]
  have ht : ∏ i ∈ range (c + 1), term δ b c i = δ ^ c := by
    rw [prod_range_succ]; simp only [term, ite_true, eq_self]
    rw [mul_comm, ← mul_one (δ ^ c), ← hend]
    convert telescope δ b c hp using 2
    apply prod_congr rfl; intro i hi; simp [(mem_range.mp hi).ne]
  have hm := Real.geom_mean_le_arith_mean (range (c + 1)) (fun _ ↦ (1 : ℝ)) (term δ b c)
    (by intros; positivity)
    (by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; positivity) (fun i hi ↦ by
      have hh := mem_range.mp hi; unfold term; split_ifs with he
      · exact (hp 0 (by omega)).le
      · exact div_nonneg (mul_nonneg hd.le (hp _ (by omega)).le) (hp i (by omega)).le)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_mul, Real.rpow_one, hs, ht] at hm
  have hc : 0 < ((c + 1 : ℕ) : ℝ) := by positivity
  have he : δ ^ ((c : ℝ) / (c + 1)) = ((δ ^ c : ℝ) ^ (((c + 1 : ℕ) : ℝ)⁻¹) : ℝ) := by
    rw [← Real.rpow_natCast δ c, ← Real.rpow_mul hd.le]; push_cast; rw [div_eq_mul_inv]
  rw [he, mul_comm]; exact (le_div_iff₀ hc).mp hm

/-- **Balanced nested thresholds.**
For $c$ levels, $0<u\le1$ and indices $0\le i\le c$, take $b_i=u^{c-i}$. The last threshold
is one and the first is $u^c$. For indices beyond $c$ the natural difference is clipped to
zero, so the definition stays at one; only the indices through $c$ enter the design.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, suggests optimizing the
two-level envelope and asks for a multilevel extension. The balanced sequence $b_i=u^{c-i}$ is
chosen here. -/
@[expose] noncomputable def balanced (c : ℕ) (u : ℝ) (i : ℕ) := u ^ (c - i)

private lemma equal_term {c i : ℕ} (hi : i < c) {u : ℝ} (hu : 0 < u) :
    u ^ (c + 1) * balanced c u (i + 1) / balanced c u i = u ^ c := by
  apply (div_eq_iff (pow_pos hu _).ne').mpr
  unfold balanced; rw [← pow_add, ← pow_add]; congr 1; omega

/-- **Balanced loss at a given distance.**
For $0<\delta\le1$, let $u=\delta^{1/(c+1)}$. The balanced thresholds start at
$\delta^{c/(c+1)}$, end at one, and attain total loss $(c+1)\delta^{c/(c+1)}$ exactly.
This proves attainability for the numerical design objective, not for a family of codes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, asks for code families; part
(6) prints the exponent $1-1/c$. For the $c$ layers and $c+1$ losses used here the attained
numerical objective is $(c+1)\delta^{c/(c+1)}$, not an existence claim. -/
theorem balanced_optimum (c : ℕ) {δ : ℝ} (hd : δ ∈ Set.Ioc 0 1) :
    let u := δ ^ (((c + 1 : ℕ) : ℝ)⁻¹)
    0 < u ∧ u ≤ 1 ∧ u ^ (c + 1) = δ ∧ balanced c u 0 = δ ^ ((c : ℝ) / (c + 1)) ∧
      loss c δ (balanced c u) = (c + 1 : ℕ) * δ ^ ((c : ℝ) / (c + 1)) := by
  intro u
  have hu : 0 < u := rpow_pos_of_pos hd.1 _
  have hδ : u ^ (c + 1) = δ := rpow_inv_natCast_pow hd.1.le (by omega)
  have he : u ^ c = δ ^ ((c : ℝ) / (c + 1)) := by
    dsimp [u]; rw [← rpow_mul_natCast hd.1.le]; push_cast; rw [div_eq_mul_inv, mul_comm]
  refine ⟨hu, rpow_le_one hd.1.le hd.2 (by positivity), hδ, by simpa [balanced] using he, ?_⟩
  rw [← he, ← hδ, loss, sum_congr rfl (fun i hi ↦ equal_term (mem_range.mp hi) hu)]
  simp [balanced]; ring

private lemma attenuate {x y A D ε η : ℝ} (hx : x ∈ Set.Icc 0 1) (hD : D ∈ Set.Icc 0 1)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (ha : x - ε ≤ A) (hd : y - η ≤ D) : x * y - ε - η ≤ A * D := by
  nlinarith only [mul_le_mul_of_nonneg_right ha hD.1, mul_le_mul_of_nonneg_left hd hx.1,
    mul_le_mul_of_nonneg_left hD.2 hε, mul_le_mul_of_nonneg_right hx.2 hη]

/-- **Feasible nested parameters with finite constituent slack.**
For $c$ layers and $0<u\le1$ target $\delta=u^{c+1}$. Use the balanced $b_i$; widths
$b_{i+1}-b_i$ are nonnegative with suffix rate $1-b_i$. Both inner and outer target distances
$b_i,\delta/b_i$ are feasible fractions. Suppose inner and outer distance floors $A_i,D_i$
miss these targets by at most $e,f\ge0$, with $D_i\in[0,1]$, and outer rates $R_i$ are at
least $1-\delta/b_i-\eta$. Then every distance product is at least $\delta-e-f$, and the
weighted-rate redundancy is at most $(c+1)u^c-c\delta+(1-u^c)\eta$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(5)–(6), p. 198, asks for asymptotic code
families. Here the distance loss $e+f$ and the rate correction for finite slack follow
conditionally from supplied constituent bounds. -/
theorem balanced_parameters (c : ℕ) {u e f η : ℝ} (hu : u ∈ Set.Ioc 0 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (A D R : ℕ → ℝ) (hD : ∀ i < c, D i ∈ Set.Icc 0 1) (ha : ∀ i < c, balanced c u i - e ≤ A i)
    (hd : ∀ i < c, u ^ (c + 1) / balanced c u i - f ≤ D i)
    (hr : ∀ i < c, 1 - u ^ (c + 1) / balanced c u i - η ≤ R i) :
    let b := balanced c u
    let δ := u ^ (c + 1)
    (∀ i ≤ c, (∑ j ∈ Ico i c, (b (j + 1) - b j)) = 1 - b i) ∧
    (∀ i < c, b i ≤ b (i + 1) ∧ b i ∈ Set.Ioc 0 1 ∧ δ / b i ∈ Set.Icc 0 1 ∧ δ - e - f ≤ A i * D i) ∧
    1 - ∑ i ∈ range c, (b (i + 1) - b i) * R i ≤ (c + 1 : ℕ) * u ^ c - c * δ + (1 - u ^ c) * η := by
  intro b δ
  have hp (i) : 0 < b i := pow_pos hu.1 _
  have hm (i) : b i ≤ b (i + 1) := pow_le_pow_of_le_one hu.1.le hu.2 (by omega)
  have hend : b c = 1 := by simp [b, balanced]
  refine ⟨fun i hi ↦ by rw [sum_Ico_sub b hi, hend], fun i hi ↦ ?_, ?_⟩
  · have hbi : b i ∈ Set.Ioc 0 1 := ⟨hp i, pow_le_one₀ hu.1.le hu.2⟩
    have hdi : δ / b i ∈ Set.Icc 0 1 := ⟨div_nonneg (pow_pos hu.1 _).le (hp i).le,
        (div_le_one (hp i)).mpr (pow_le_pow_of_le_one hu.1.le hu.2 (by omega))⟩
    refine ⟨hm i, hbi, hdi, ?_⟩
    have hh := attenuate ⟨hbi.1.le, hbi.2⟩ (hD i hi) he hf (ha i hi) (hd i hi)
    rwa [mul_comm (b i), div_mul_cancel₀ _ (hp i).ne'] at hh
  · have hh := rate_from_layers c δ η b R hend (fun i _ ↦ hp i) (fun i _ ↦ hm i) hr
    have hx : loss c δ b = (c + 1 : ℕ) * u ^ c := by
      rw [loss, sum_congr rfl (fun i hi ↦ equal_term (mem_range.mp hi) hu.1)]
      simp [b, balanced]; ring
    simpa [hx, b, balanced] using hh

/-- **Distance of a concatenated word at the balanced design.**
Use $c$ outer blocks of length $n$ and an inner map of length $T$. With $0<u\le1$, target
$\delta=u^{c+1}$ and balanced thresholds $b_i=u^{c-i}$, suppose outer relative distances
are at least $\delta/b_i-f$ and inner distances for a first difference at $i$ at least
$b_i-e$, where $e,f\ge0$. Distinct tuples of messages then produce $nT$-symbol words at
distance at least $(\delta-e-f)nT$. Negative local floors do not require positive distances.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(3),(5)–(6), p. 198, uses the first differing
layer to estimate distance and asks for asymptotic existence. Here actual encoded words obey
the finite lower bound under assumed inner and outer floors; equality and constituent existence
are not proved. -/
theorem designed_distance {c n T : ℕ} {M A : Fin c → Type*} {B : Type*} [DecidableEq B]
    [∀ i, DecidableEq (A i)] (outer : ∀ i, M i → Fin n → A i)
    (inner : ((i : Fin c) → A i) → Fin T → B) {u e f : ℝ} (hu : u ∈ Set.Ioc 0 1)
    (he : 0 ≤ e) (hf : 0 ≤ f) (ho : ∀ i (x y : M i), x ≠ y →
      (u ^ (c + 1) / balanced c u i - f) * n ≤ hammingDist (outer i x) (outer i y))
    (hi : ∀ i (x y : (j : Fin c) → A j), (∀ j < i, x j = y j) → x i ≠ y i →
      (balanced c u i - e) * T ≤ hammingDist (inner x) (inner y))
    {m m' : (i : Fin c) → M i} (hne : m ≠ m') :
    (u ^ (c + 1) - e - f) * n * T ≤
      hammingDist (compose outer inner m) (compose outer inner m') := by
  let b (i : Fin c) := balanced c u i
  let δ := u ^ (c + 1)
  apply distance_product outer inner (b := fun i ↦ max 0 (b i - e))
    (D := fun i ↦ max 0 (δ / b i - f)) (fun _ ↦ le_max_left ..) _ _ _ hne
  · intro i x y h; rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _), zero_mul]
    exact max_le (Nat.cast_nonneg _) (ho i x y h)
  · intro i x y h₁ h₂; rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _), zero_mul]
    exact max_le (Nat.cast_nonneg _) (hi i x y h₁ h₂)
  · intro i
    have hp : 0 < b i := pow_pos hu.1 _
    have hle : δ / b i ≤ 1 := (div_le_one hp).mpr (pow_le_pow_of_le_one hu.1.le hu.2 (by omega))
    have hD : max 0 (δ / b i - f) ∈ Set.Icc 0 1 :=
      ⟨le_max_left .., max_le zero_le_one (by linarith)⟩
    have hh := attenuate ⟨hp.le, pow_le_one₀ hu.1.le hu.2⟩ hD he hf
      (le_max_right 0 (b i - e)) (le_max_right 0 (δ / b i - f))
    rwa [mul_comm (b i), div_mul_cancel₀ _ hp.ne'] at hh

/-- **Two-level redundancy in the book's split fraction.**
Let $\rho>0$ be the inner redundancy and $\gamma>0$ the fraction of occupied symbols devoted
to layer one, both at most one. The ideal inner floors are $\rho$ and
$1-(1-\rho)(1-\gamma)\ge\gamma$. If the two outer rates are at least $1-\delta/\rho-\eta$ and
$1-\delta/\gamma-\eta$, respectively, with nonnegative $\delta,\eta$, the normalized total
rate has redundancy at most $\rho+\gamma\delta/\rho+\delta/\gamma+\eta$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(5), p. 198, hints at the ideal upper envelope
$\rho+\gamma\delta/\rho+\delta/\gamma$ while ignoring $\varepsilon$. Here an explicit additive
slack is retained under hypotheses on the two outer rates. -/
theorem two_level_rate {ρ γ δ η R S : ℝ} (ha : ρ ∈ Set.Ioc 0 1) (hb : γ ∈ Set.Ioc 0 1) (hd : 0 ≤ δ)
    (he : 0 ≤ η) (hr : 1 - δ / ρ - η ≤ R) (hs : 1 - δ / γ - η ≤ S) :
    γ ≤ 1 - (1 - ρ) * (1 - γ) ∧
    1 - (1 - ρ) * (γ * R + (1 - γ) * S) ≤ ρ + γ * δ / ρ + δ / γ + η := by
  have h₁ := mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr ha.2) hb.1.le)
  have h₂ := mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
  have hx := mul_nonneg ha.1.le (sub_nonneg.mpr hb.2)
  have hh : (1 - ρ) * (1 - γ) ≤ 1 := by nlinarith [mul_nonneg ha.1.le hb.1.le, hb.1.le, hx]
  refine ⟨by nlinarith, ?_⟩
  rw [mul_div_assoc]; nlinarith only [h₁, h₂, mul_nonneg ha.1.le he,
    mul_nonneg (mul_nonneg ha.1.le hb.1.le) (div_nonneg hd ha.1.le),
    mul_le_mul_of_nonneg_right hh (div_nonneg hd hb.1.le)]

/-- **Exact minimum of the two-level envelope.**
For $0<\delta\le1$, the two-level design expression has least value $3\delta^{2/3}$,
attained at $\gamma=\delta^{1/3}$ and $\rho=\gamma^2$. The minimization runs over feasible
pairs $0<\rho\le\gamma\le1$ with $\delta\le\rho$; the lower bound even holds without the
ordering constraints. The expression is a redundancy upper bound, not a converse on codes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.12(5), p. 198, asks to optimize the hinted
envelope in seeking a two-level code family. Its exact minimum $3\delta^{2/3}$ is proved here;
this is not the printed existence claim with rate $1-\delta^{2/3}-O(\varepsilon)$. -/
theorem two_level_min {δ : ℝ} (hd : δ ∈ Set.Ioc 0 1) :
    let γ := δ ^ ((3 : ℝ)⁻¹)
    let ρ := γ ^ 2
    δ ≤ ρ ∧ ρ ≤ γ ∧ γ ≤ 1 ∧ ρ + γ * δ / ρ + δ / γ = 3 * δ ^ ((2 : ℝ) / 3) ∧
      ∀ x y : ℝ, 0 < x → 0 < y → 3 * δ ^ ((2 : ℝ) / 3) ≤ x + y * δ / x + δ / y := by
  intro γ ρ
  obtain ⟨hu, hu1, hcube, hr, hval⟩ := balanced_optimum 2 hd
  change 0 < γ at hu; change γ ≤ 1 at hu1; change γ ^ 3 = δ at hcube
  have hg : γ ^ 2 = δ ^ ((2 : ℝ) / 3) := by norm_num [γ, balanced] at hr ⊢; exact hr
  refine ⟨?_, ?_, hu1, ?_, ?_⟩
  · rw [← hcube]; exact pow_le_pow_of_le_one hu.le hu1 (by decide : 2 ≤ 3)
  · change γ ^ 2 ≤ γ; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  · change γ ^ 2 + γ * δ / γ ^ 2 + δ / γ = _; rw [← hg, ← hcube]; field_simp; ring
  · intro x y hx hy
    let b (i : ℕ) := if i = 0 then x else if i = 1 then y else 1
    have hh := loss_lower 2 hd.1 b (by intro i _; dsimp [b]; split_ifs <;> positivity)
      (by norm_num [b])
    norm_num [loss, b, sum_range_succ, mul_comm δ] at hh ⊢
    linarith

end InformationTheory.MultilevelTradeoff
