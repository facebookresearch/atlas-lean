/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Compression of additive noise by one uniform coset dither

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.11, p. 130, asks for compression of iid Bernoulli
noise from a constructive BSC code. The finite syndrome construction, exact dithered error
identity and fixed-seed consequence are proved here; no running time is asserted.
-/

@[expose] public section

namespace Cslib.CodingTheory.CosetNoise

open Finset Module LinearMap
open scoped ENNReal

local notation "B" => ZMod 2
local notation "Bits" n => Fin n → B

variable {k n l : ℕ}

/-- **A syndrome map of exact redundancy width.**
Let $E$ be an injective binary linear encoder of $k$ message bits into $n$ channel bits.
Then $k\le n$, and there is a linear compression map $H$ to $n-k$ bits with kernel exactly
$E$'s image. There is a linear representative map $y$ with $H(y(s))=s$ for every syndrome
$s$. Thus the subtraction in the width is nonnegative, including for the full-rate code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.11, p. 130, asks to turn coding rate
$1-H(p)-\varepsilon$ into compression rate $H(p)+\varepsilon$. Here an injective finite encoder
is given a syndrome of exact width $n-k$ and a linear section. -/
theorem exists_exact_syndrome (E : (Bits k) →ₗ[B] (Bits n)) (hi : Function.Injective E) :
    k ≤ n ∧ ∃ (H : (Bits n) →ₗ[B] (Bits (n - k))) (y : (Bits (n - k)) →ₗ[B] (Bits n)),
      H.ker = E.range ∧ Function.RightInverse y H := by
  let C := E.range
  have hd : finrank B C = k := (finrank_range_of_inj hi).trans (finrank_fin_fun _)
  have hk : k ≤ n := by simpa only [finrank_fin_fun] using finrank_le_finrank_of_injective hi
  let e := (finBasisOfFinrankEq B ((Bits n) ⧸ C) (show finrank B ((Bits n) ⧸ C) = n - k by
    rw [C.finrank_quotient, hd, finrank_fin_fun])).equivFun
  let H := e.toLinearMap.comp C.mkQ
  have hsur : Function.Surjective H := e.surjective.comp C.mkQ_surjective
  obtain ⟨y, hy⟩ := H.exists_rightInverse_of_surjective (range_eq_top.mpr hsur)
  exact ⟨hk, H, y, (e.ker_comp C.mkQ).trans C.ker_mkQ, DFunLike.congr_fun hy⟩

/-- **Noise reconstruction from a syndrome and one message-sized seed.**
For a binary linear encoder $E$ from $k$ to $n$ bits, an arbitrary channel decoder $D$ from
$n$ to $k$ bits, and a representative map $y$ from $l$ to $n$ bits, form $v=y(s)+E(m)$ from
the supplied syndrome $s$ and seed $m$. Output $v-E(D(v))$. Sampling $m$ uniformly gives the
randomized decompressor; a fixed $m$ specifies a deterministic function of the syndrome alone.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.11, p. 130, permits randomized decompression but
does not prescribe this rule. Here a uniform message dither is added to a coset representative
before invoking the given channel decoder. -/
def ditherEstimate (E : (Bits k) →ₗ[B] (Bits n)) (D : (Bits n) → (Bits k))
    (y : (Bits l) → (Bits n)) (s : Bits l) (m : Bits k) : Bits n :=
  let v := y s + E m
  v - E (D v)

private lemma translation (E : (Bits k) →ₗ[B] (Bits n)) (hi : Function.Injective E)
    (H : (Bits n) →ₗ[B] (Bits l)) (hH : H.ker = E.range) (y : (Bits l) → (Bits n))
    (hy : ∀ z, H (y (H z)) = H z) (D : (Bits n) → (Bits k)) (z : Bits n) :
    ∃ a : Bits k, ∀ m, ditherEstimate E D y (H z) m = z ↔ D (E (m + a) + z) = m + a := by
  have hm : y (H z) - z ∈ E.range := hH ▸ (show y (H z) - z ∈ H.ker by
    rw [mem_ker, map_sub, hy, sub_self])
  obtain ⟨a, ha⟩ := hm
  have hr := eq_add_of_sub_eq ha.symm
  refine ⟨a, fun m ↦ ?_⟩
  have he : y (H z) + E m = E (m + a) + z := by rw [hr, map_add]; abel
  rw [ditherEstimate, he, sub_eq_iff_eq_add', add_left_inj, hi.eq_iff, eq_comm]

/-- **Exact reconstruction probability for each fixed additive noise vector.**
Let $E$ inject $k$ binary message coordinates linearly into $n$ bits, and let a linear syndrome
map $H$ into $l$ bits have kernel equal to the image of $E$. Take any function $y$ choosing
a representative of each attained syndrome and any deterministic decoder $D$ returning $k$
bits from $n$ bits. For each fixed $n$-bit noise word $z$, the reconstruction law with one
uniform $k$-bit seed gives mass to $z$ equal to the channel success probability at noise $z$
under a uniform transmitted message. No symmetry of $D$ is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.11, p. 130, asks about exponentially small error
under iid Bernoulli noise. Here for each fixed additive noise word the dithered success equals
uniform-message channel success, even with a non-equivariant decoder. -/
theorem fixed_noise_success (E : (Bits k) →ₗ[B] (Bits n)) (hi : Function.Injective E)
    (H : (Bits n) →ₗ[B] (Bits l)) (hH : H.ker = E.range) (y : (Bits l) → (Bits n))
    (hy : ∀ z, H (y (H z)) = H z) (D : (Bits n) → (Bits k)) (z : Bits n) :
    let U := PMF.uniformFintype (Bits k)
    U.map (ditherEstimate E D y (H z)) z = U.toOuterMeasure {m | D (E m + z) = m} := by
  intro U
  obtain ⟨a, ha⟩ := translation E hi H hH y hy D z
  rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply_fintype]
  let f (m : Bits k) : ℝ≥0∞ := if D (E m + z) = m then (Fintype.card (Bits k) : ℝ≥0∞)⁻¹ else 0
  calc _ = ∑ m, f (m + a) := by
           apply sum_congr rfl; intro m _
           by_cases h : ditherEstimate E D y (H z) m = z
           · simp only [f, U, PMF.uniformFintype_apply, ite_eq_left h.symm,
               ite_eq_left ((ha m).mp h)]
           · simp only [f, ite_eq_right (Ne.symm h), ite_eq_right ((ha m).not.mp h)]
       _ = ∑ m, f m := Equiv.sum_comp (Equiv.addRight a) f
       _ = _ := by simp [U, f, Set.indicator_apply]

private lemma swap_expect {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : PMF α) (Q : PMF β) (f : α → β → ℝ) :
    P.expect (fun a ↦ Q.expect (f a)) = Q.expect (fun b ↦ P.expect (fun a ↦ f a b)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  simp only [PMF.expect_eq_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; ring

/-- **Error transfer and a deterministic syndrome decompressor.**
Let $E$ be an injective binary linear encoder from $k$ bits to $n$ bits, $H$ a linear syndrome
map to $l$ bits with kernel the code $E(\mathbb F_2^k)$, $y$ a representative for each attained
syndrome, and $D$ any deterministic channel decoder. Let $P$ be any law of additive noise
independent of the uniform message and of the uniform decompressor seed. Write $p_m$ for
channel error at transmitted message $m$, and $q_m$ for decompression error when the seed is
fixed to $m$, both averaged over $P$. Randomized decompression has error exactly the uniform
average of $p_m$; a single fixed seed, used for all syndromes and noise draws, has no larger
error. Thus a common per-message error bound transfers to a deterministic decompressor.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.11, p. 130, asks for compression at the
complementary rate for Bernoulli noise and allows a randomized decoder. Here for any
independent additive-noise law the errors agree after averaging, and one common deterministic
seed does no worse; this is not an efficient seed-finding result. -/
theorem noise_error_transfer (E : (Bits k) →ₗ[B] (Bits n)) (hi : Function.Injective E)
    (H : (Bits n) →ₗ[B] (Bits l)) (hH : H.ker = E.range) (y : (Bits l) → (Bits n))
    (hy : ∀ z, H (y (H z)) = H z) (D : (Bits n) → (Bits k)) (P : PMF (Bits n)) :
    let U := PMF.uniformFintype (Bits k)
    let p (m : Bits k) := P.expect fun z ↦ if D (E m + z) = m then 0 else 1
    let q (m : Bits k) := P.expect fun z ↦ if ditherEstimate E D y (H z) m = z then 0 else 1
    U.expect q = U.expect p ∧ (∃ m, q m ≤ U.expect p) ∧
      ∀ ε : ℝ, (∀ m, p m ≤ ε) → U.expect q ≤ ε ∧ ∃ m, q m ≤ ε := by
  intro U p q
  have he : U.expect q = U.expect p := by
    rw [show U.expect q = _ from swap_expect U P (fun m z ↦
      if ditherEstimate E D y (H z) m = z then 0 else 1)]
    symm
    rw [show U.expect p = _ from swap_expect U P (fun m z ↦ if D (E m + z) = m then 0 else 1)]
    congr 1; funext z
    obtain ⟨a, ha⟩ := translation E hi H hH y hy D z
    simp only [U, PMF.expect_uniformOfFintype]
    congr 1
    let f (m : Bits k) : ℝ := if D (E m + z) = m then 0 else 1
    exact (Equiv.sum_comp (Equiv.addRight a) f).symm.trans (sum_congr rfl fun m _ ↦
      ite_congr (propext (ha m).symm) (fun _ ↦ rfl) (fun _ ↦ rfl))
  obtain ⟨m, _, hm⟩ := exists_min_image univ q univ_nonempty
  have hmin : q m ≤ U.expect p := by
    rw [← he, ← PMF.expect_const (p := U) (q m)]
    exact PMF.expect_le_expect (fun a ↦ hm a (mem_univ _))
  refine ⟨he, ⟨m, hmin⟩, fun ε hε ↦ ?_⟩
  have hb : U.expect p ≤ ε := by
    rw [← PMF.expect_const (p := U) ε]
    exact PMF.expect_le_expect hε
  exact ⟨he.le.trans hb, m, hmin.trans hb⟩

end Cslib.CodingTheory.CosetNoise
