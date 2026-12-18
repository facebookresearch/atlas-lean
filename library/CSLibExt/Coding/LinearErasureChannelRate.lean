/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.Probability.BernoulliProductTail
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# Linear coding on the independent symbol erasure channel

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2)–(4), pp. 129–130, asks for linear
achievability using random generators. Here the proof instead averages random checks and
obtains a finite bound on unique-completion error.
-/

public section

namespace Cslib.CodingTheory.LinearErasureChannelRate

open Finset Matrix Module LinearCode Real MeasureTheory
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n h : ℕ}

/-- **Erasure channel output for a given mask.** In a length-$n$ word over an alphabet $F$,
replace each symbol whose Boolean mask is true by `none`, and retain each other symbol as `some`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2)–(4), pp. 129–130 (erased word). -/
def receive {F : Type*} (b : Fin n → Bool) (c : Fin n → F) (i : Fin n) : Option F :=
  if b i then none else some (c i)

private def cand (H : Matrix (Fin h) (Fin n) F) (y : Fin n → Option F) :=
  univ.filter fun c : Fin n → F ↦ syndrome H c = 0 ∧ ∀ i, y i = none ∨ y i = some (c i)

/-- **Unique-completion decoder.** Given a check matrix with $h$ rows over a finite field and
$n$ received symbols or erasures, test its kernel words against every visible symbol. Return
the unique matching word, or `none` when there is no such word or there are several.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2)–(4), pp. 129–130 (completion decoder). -/
def decode (H : Matrix (Fin h) (Fin n) F) (y : Fin n → Option F) : Option (Fin n → F) :=
  let C := cand H y
  if C.card = 1 then some (∑ x ∈ C, x) else none

private def erased (b : Fin n → Bool) := univ.filter fun i ↦ b i = true
private def space (F : Type*) [Field F] [Fintype F] (S : Finset (Fin n)) :=
  Fintype.piFinset fun i ↦ if i ∈ S then univ else {(0 : F)}

omit [DecidableEq F] in
private theorem mem_space (x : Fin n → F) (S : Finset (Fin n)) :
    x ∈ space F S ↔ ∀ i ∉ S, x i = 0 := by
  rw [space, Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ S <;> simp [hi, h]

private theorem card_space (F : Type*) [Field F] [Fintype F] (S : Finset (Fin n)) :
    (space F S).card = Fintype.card F ^ S.card := by
  rw [space, Fintype.card_piFinset]; simp [apply_ite card, prod_ite_mem]

/-- **Ambiguous parity checks for an erasure set.** For a finite field $F$, length $n$, and
$s$ erased positions $S$, this set comprises exactly those $h\times n$ field matrices with a
nonzero kernel word vanishing off $S$. Such a difference makes every transmitted kernel word
ambiguous on that mask, independently of its visible values.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks about failure for a given
erasure mask and random generator. Here the bad event is instead a nonzero word in a
check-matrix kernel supported on the mask, independent of the transmitted kernel word. -/
def ambiguous (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (S : Finset (Fin n)) :=
  ((space F S).erase 0).biUnion fun x ↦ univ.filter fun H : Matrix (Fin h) (Fin n) F ↦
    syndrome H x = 0

private theorem mem_cand (H : Matrix (Fin h) (Fin n) F) (b : Fin n → Bool) (c x : Fin n → F) :
    x ∈ cand H (receive b c) ↔ syndrome H x = 0 ∧ ∀ i ∉ erased b, c i = x i := by
  simp only [cand, mem_filter, mem_univ, true_and]
  apply and_congr_right; intro _; apply forall_congr'; intro i
  cases hi : b i <;> simp [receive, erased, hi]

private theorem decode_single (H : Matrix (Fin h) (Fin n) F) (y : Fin n → Option F)
    (c : Fin n → F) : decode H y = some c ↔ cand H y = {c} := by
  unfold decode; dsimp only; split_ifs with hc
  · obtain ⟨a,ha⟩ := card_eq_one.mp hc
    simp [ha]
  · simp only [false_iff]; intro hs; simp [hs] at hc

private theorem fail_iff (H : Matrix (Fin h) (Fin n) F) (b : Fin n → Bool) {c : Fin n → F}
    (hc : c ∈ ofParityCheck H) :
    decode H (receive b c) ≠ some c ↔ H ∈ ambiguous F h (erased b) := by
  simp only [ne_eq, decode_single]
  have hc₀ := mem_ofParityCheck.mp hc
  have hcand := (mem_cand H b c c).mpr ⟨hc₀, by simp⟩
  constructor
  · intro hC
    have hx : ∃ x ∈ cand H (receive b c), x ≠ c := by
      by_contra! hall
      exact hC (by ext x; simp only [mem_singleton]; exact ⟨hall x, fun h ↦ h ▸ hcand⟩)
    obtain ⟨x,hx,hne⟩ := hx
    obtain ⟨h0, hvis⟩ := (mem_cand ..).mp hx
    refine mem_biUnion.mpr ⟨x - c, mem_erase.mpr ⟨sub_ne_zero.mpr hne, (mem_space ..).mpr ?_⟩,
      mem_filter.mpr ⟨mem_univ _, by rw [syndrome_sub, h0, hc₀, sub_self]⟩⟩
    exact fun i hi ↦ sub_eq_zero.mpr (hvis i hi).symm
  · intro hA hC
    obtain ⟨x,hx,hHx⟩ := mem_biUnion.mp hA
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hv := (mem_space ..).mp hx
    have hcx : c + x ∈ cand H (receive b c) := (mem_cand ..).mpr
      ⟨by rw [syndrome_add, hc₀, (mem_filter.mp hHx).2, zero_add], fun i hi ↦ by simp [hv i hi]⟩
    rw [hC, mem_singleton] at hcx
    exact hne (by simpa using hcx)

private theorem killed (x : Fin n → F) (hx : x ≠ 0) (h : ℕ) :
    ((univ.filter (fun H : Matrix (Fin h) (Fin n) F ↦ syndrome H x = 0)).card : ℝ) /
      Fintype.card (Matrix (Fin h) (Fin n) F) = 1 / (Fintype.card F : ℝ) ^ h := by
  classical
  let L : Matrix (Fin h) (Fin n) F →+ (Fin h → F) :=
    { toFun := fun H ↦ H *ᵥ x, map_zero' := zero_mulVec _, map_add' := fun A B ↦ add_mulVec A B x }
  have onto : Function.Surjective L := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    change x j ≠ 0 at hj
    exact fun y ↦ ⟨vecMulVec y (Pi.single j (x j)⁻¹), by
      simp [L, vecMulVec_mulVec, single_dotProduct, hj]⟩
  let k := Fintype.card L.ker
  have fib (y : Fin h → F) : Fintype.card {H // L H = y} = k :=
    Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective onto y)
  have total : Fintype.card (Matrix (Fin h) (Fin n) F) = Fintype.card F ^ h * k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv L), Fintype.card_sigma]; simp [fib]
  change ((univ.filter fun H ↦ L H = 0).card : ℝ) / _ = _
  rw [← Fintype.card_subtype, fib, total]; push_cast
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L.ker))
  field_simp

/-- **Uniform check-matrix failure bound for one mask.** Fix $s$ erased positions $S$ of a
length-$n$ word over a finite field of order $q$. For uniform $h\times n$ check matrices, the
probability of ambiguous completion is at most $\min(1,(q^s-1)/q^h)$. This count includes
matrices with dependent rows; $q^s-1$ omits the zero difference.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks for a fixed-mask bound
under uniform $k$-row generators. The displayed $\min(1,(q^s-1)/q^h)$ is derived here for
uniform $h$-row parity checks, allowing dependent rows.
-/
theorem mask_fraction_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ)
    (S : Finset (Fin n)) : ((ambiguous F h S).card : ℝ) / Fintype.card (Matrix (Fin h) (Fin n) F) ≤
      min 1 (((Fintype.card F : ℝ) ^ S.card - 1) / (Fintype.card F : ℝ) ^ h) := by
  let Q := Fintype.card (Matrix (Fin h) (Fin n) F)
  refine le_min ((div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_) ?_
  · exact_mod_cast card_le_univ (ambiguous F h S)
  have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_biUnion_le (s := (space F S).erase 0)
    (t := fun x ↦ univ.filter fun H : Matrix (Fin h) (Fin n) F ↦ syndrome H x = 0)) : (_ : ℝ) ≤ _)
    (Nat.cast_nonneg Q)
  rw [Nat.cast_sum, sum_div] at h
  refine h.trans_eq ?_
  rw [sum_congr rfl fun x hx ↦ killed x (ne_of_mem_erase hx) _, sum_const, nsmul_eq_mul,
    card_erase_of_mem ((mem_space ..).mpr (by simp)), card_space,
    Nat.cast_sub (show 1 ≤ Fintype.card F ^ S.card from pow_pos Fintype.card_pos _)]
  push_cast; ring

private noncomputable def risk (p : unitInterval) (H : Matrix (Fin h) (Fin n) F) :=
  (randomSubsetLaw fun _ : Fin n ↦ p).real {b | H ∈ ambiguous F h (erased b)}

private theorem risk_eq (p : unitInterval) (H : Matrix (Fin h) (Fin n) F) :
    risk p H = ∑ b, (randomSubsetLaw fun _ : Fin n ↦ p).real {b} *
      (if H ∈ ambiguous F h (erased b) then (1 : ℝ) else 0) := by
  let U := univ.filter fun b ↦ H ∈ ambiguous F h (erased b)
  have hU : (U : Set (Fin n → Bool)) = {b | H ∈ ambiguous F h (erased b)} := by ext; simp [U]
  rw [risk, ← hU, ← sum_measureReal_singleton U]
  simp [U, sum_filter, mul_ite]

/-- **Exact mask mixture of the channel error.** For a finite field, a uniform $h$-row check
matrix and iid erasure probability $p\in[0,1]$, the average zero-word decoding error is the
sum over all Boolean masks of the mask probability times its exact ambiguous-matrix fraction.
A mask with $s$ erased positions has mass $p^s(1-p)^{n-s}$, written as the product over bits.
The mask and check matrix are independent; repeated field symbols are not erasures.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2)–(3), pp. 129–130, asks to average
generator-matrix failure under independent erasures. Here conditioning gives an exact mask
mixture for the different parity-check ensemble.
-/
theorem mean_error_eq_mixture (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n h : ℕ)
    (p : unitInterval) :
    univ.expect (fun H : Matrix (Fin h) (Fin n) F ↦ (randomSubsetLaw fun _ : Fin n ↦ p).real
      {b | decode H (receive b 0) ≠ some 0}) =
    ∑ b : Fin n → Bool, (∏ i, if b i then (p : ℝ) else 1 - p) *
      (((ambiguous F h (univ.filter fun i ↦ b i = true)).card : ℝ) /
        Fintype.card (Matrix (Fin h) (Fin n) F)) := by
  have h0 (H : Matrix (Fin h) (Fin n) F) : (randomSubsetLaw fun _ : Fin n ↦ p).real
      {b | decode H (receive b 0) ≠ some 0} = risk p H := by
    apply congrArg (randomSubsetLaw fun _ : Fin n ↦ p).real
    ext b; exact fail_iff H b (zero_mem _)
  simp_rw [h0, risk_eq, expect_sum_comm, ← mul_expect, randomSubsetLaw_real_singleton]
  apply sum_congr rfl; intro b _
  rw [expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter, card_univ]; rfl

/-- **Mean error over random checks on the iid erasure channel.** Let $q$ be the size of a finite
field and $n>0$. The mask erases symbols independently with probability $p\in[0,1]$ with real
cutoff $r>p$. Under
uniform $h$-row checks the mean error probability on the zero kernel word is at most
$\exp(-2n(r-p)^2)+q^{rn-h}$. For each fixed matrix this is the same error probability as for
every other kernel word. The real threshold $rn$ need not be integral.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(3), p. 130, asks for exponentially small average
error of random generators below capacity. The explicit finite bound
$\exp(-2n(r-p)^2)+q^{rn-h}$ is derived here for random checks, with the same error on every
kernel word.
-/
theorem mean_error_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n h : ℕ)
    (hn : 0 < n) (p : unitInterval) {r : ℝ} (hr : (p : ℝ) < r) :
    univ.expect (fun H : Matrix (Fin h) (Fin n) F ↦ (randomSubsetLaw fun _ : Fin n ↦ p).real
      {b | decode H (receive b 0) ≠ some 0}) ≤ exp (-2 * n * (r - p) ^ 2) +
        (Fintype.card F : ℝ) ^ (r * n - h) := by
  let ν := randomSubsetLaw (fun _ : Fin n ↦ p)
  let w (b : Fin n → Bool) := ν.real {b}
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq₀ := zero_lt_one.trans hq
  have h0 (H : Matrix (Fin h) (Fin n) F) :
      ν.real {b | decode H (receive b 0) ≠ some 0} = risk p H := by
    apply congrArg ν.real
    ext b; exact fail_iff H b (zero_mem _)
  change univ.expect (fun H : Matrix (Fin h) (Fin n) F ↦ ν.real _) ≤ _
  simp_rw [h0, risk_eq, expect_sum_comm, ← mul_expect]
  let g (b : Fin n → Bool) : ℝ := if r * n ≤ (erased b).card then 1 else 0
  let a := q ^ (r * n - h)
  have hmask (b : Fin n → Bool) : univ.expect (fun H : Matrix (Fin h) (Fin n) F ↦
      if H ∈ ambiguous F h (erased b) then (1 : ℝ) else 0) ≤ g b + a := by
    rw [expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter, card_univ]
    apply (mask_fraction_le F h _).trans
    by_cases hb : r * n ≤ (erased b).card
    · simp [g, hb, a, rpow_nonneg hq₀.le]
    · simp only [g, ite_eq_right hb, zero_add, a, rpow_sub hq₀, rpow_natCast]
      refine (min_le_right ..).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact (sub_le_self _ zero_le_one).trans ((rpow_natCast q _).symm.le.trans
        (rpow_le_rpow_of_exponent_le hq.le (le_of_not_ge hb)))
  have tail : (∑ b, w b * g b) ≤ exp (-2 * n * (r - p) ^ 2) := by
    let big := univ.filter fun b : Fin n → Bool ↦ r * n ≤ (erased b).card
    have he (b : Fin n → Bool) : (∑ i, coordVar i b) = ((erased b).card : ℝ) := by
      exact sum_boole (fun i ↦ b i = true) univ
    have hs : (big : Set (Fin n → Bool)) = {b | r * n ≤ ∑ i, coordVar i b} := by ext; simp [big, he]
    have ht := measureReal_sum_ge_le_exp (fun _ : Fin n ↦ p) p (r * n) (fun _ ↦ le_rfl)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg n)])
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc _ = ∑ b ∈ big, ν.real {b} := by simp [big, w, g, mul_ite, sum_filter]
         _ = ν.real _ := sum_measureReal_singleton big
         _ ≤ _ := by rw [hs]; refine ht.trans_eq ?_; congr 1; field_simp
  calc _ ≤ ∑ b, w b * (g b + a) := sum_le_sum fun b _ ↦
         mul_le_mul_of_nonneg_left (hmask b) measureReal_nonneg
       _ = (∑ b, w b * g b) + a := by
         simp only [mul_add, sum_add_distrib, ← sum_mul]; simp [w, ν]
       _ ≤ _ := add_le_add tail le_rfl

/-- **Every rate below erasure capacity is achievable by linear codes.** Over a finite field
of order $q$, fix an erasure probability $p\in[0,1]$ and a target rate $0\le R<1-p$. Some
constant $a>0$ and cutoff $N$ work for all lengths $n\ge N$: a single check matrix has kernel
dimension at least $Rn$ over that field, and for every kernel word its unique-completion error
probability is at most $2\exp(-an)$. The revealed erasure mask has independent Bernoulli-$p$
coordinates; there is no averaging over transmitted messages in the conclusion.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(3)–(4), p. 130, asks for reliable linear
communication at rates below $1-p$. Here a check matrix is shown to exist at every sufficiently
large length with dimension at least $Rn$ and error at most $2\exp(-an)$ for each codeword; no
converse or complexity estimate is claimed.
-/
theorem linear_erasure_capacity (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : unitInterval) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < 1 - p) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ h : ℕ, ∃ H : Matrix (Fin h) (Fin n) F,
      R * n ≤ finrank F (ofParityCheck H) ∧ ∀ c ∈ ofParityCheck H,
      (randomSubsetLaw fun _ : Fin n ↦ p).real {b | decode H (receive b c) ≠ some c} ≤
        2 * exp (-a * n) := by
  let r := ((p : ℝ) + (1 - R)) / 2
  let g := (1 - R - r) / 2
  have hr : (p : ℝ) < r := by dsimp [r]; linarith
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith [p.2.2]
  have hg : 0 < g := by dsimp [g, r]; linarith
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hl : 0 < log q := log_pos hq
  let a := min (2 * (r - p) ^ 2) (g * log q)
  have ha : 0 < a := lt_min (by positivity [sub_pos.mpr hr]) (mul_pos hg hl)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / g)
  refine ⟨a, ha, max N 1, fun n hn ↦ ?_⟩
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let k := ⌈R * n⌉₊
  have hk : k ≤ n := Nat.ceil_le.mpr (by
    have : R ≤ 1 := by linarith [p.2.1]
    simpa using mul_le_mul_of_nonneg_right this hn₀)
  let h := n - k
  have hk' : (k : ℝ) < R * n + 1 := Nat.ceil_lt_add_one (mul_nonneg hR₀ hn₀)
  have hbuf := (div_lt_iff₀ hg).mp (hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hn)))
  have hh : r * n - h ≤ -(g * n) := by
    dsimp [h]; rw [Nat.cast_sub hk]; dsimp [g] at *; linarith only [hk', hbuf]
  let ν := randomSubsetLaw fun _ : Fin n ↦ p
  let E (H : Matrix (Fin h) (Fin n) F) := ν.real {b | decode H (receive b 0) ≠ some 0}
  obtain ⟨H,_,hmin⟩ := univ.exists_min_image E univ_nonempty
  have he : E H ≤ exp (-2 * n * (r - p) ^ 2) + q ^ (r * n - h) :=
    (le_expect univ_nonempty hmin).trans (mean_error_le F n h hn' p hr)
  refine ⟨h, H, (Nat.le_ceil (R * n)).trans (Nat.cast_le.mpr ?_), fun c hc ↦ ?_⟩
  · rw [finrank_ofParityCheck, Fintype.card_fin]
    have hm : H.rank ≤ h := by simpa using H.rank_le_card_height
    dsimp [h] at hm; omega
  · have equiv : {b | decode H (receive b c) ≠ some c} = {b | decode H (receive b 0) ≠ some 0} :=
      Set.ext fun b ↦ (fail_iff H b hc).trans (fail_iff H b (zero_mem _)).symm
    rw [equiv, two_mul]
    apply he.trans (add_le_add (exp_le_exp.mpr ?_) ?_)
    · nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (2 * (r - p) ^ 2) (g * log q)) hn₀]
    · rw [rpow_def_of_pos (zero_lt_one.trans hq)]
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hh hl.le,
        mul_le_mul_of_nonneg_right (min_le_right (2 * (r - p) ^ 2) (g * log q)) hn₀]

end Cslib.CodingTheory.LinearErasureChannelRate
