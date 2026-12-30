/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.EncoderPolyTime.Spec

/-!
# Realizers for the parameters of the hardness amplification

Binary logarithms, ceilings of binary logarithms and the least prime in an interval are computed by
counting (`log_eq_countB`, `clog_eq_countB`) and by trial division (`primeB_iff`, `pP_eq_searchN`,
using Bertrand's postulate to bound the search). From these, every parameter of the amplification
is realizable from the input truth table, and so are the powers of two that bound its loops: the
design universe is $O(\ell)$ (`pD1_le`), so $2^{D_1}$ is polynomial in the length of the table.
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec

open Cslib.Complexity.NisanWigderson Cslib.Complexity.NisanWigderson.Amplification
open Cslib.Complexity.NisanWigderson.Amplification.PolyKit

set_option autoImplicit false

variable {α : Type} [Enc α]

/-! ### Capped powers, logarithms and primes -/

/-- **Capped power of two.** $\min(2^e, K)$ for $K \ge 1$, computed by doubling with a cap. -/
def cpow (e K : ℕ) : ℕ := PolyKit.natFold (fun _ x => min (2 * x) K) e 1

private theorem cpow_eq {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : cpow e K = min (2 ^ e) K := by
  induction e with
  | zero => simp only [cpow, natFold_zero, pow_zero]; omega
  | succ e ih =>
    rw [cpow, natFold_succ, ← cpow, ih, pow_succ]
    omega

private theorem cpow_le (e K : ℕ) : cpow e K ≤ K + 1 := by
  induction e with
  | zero => simp [cpow]
  | succ e _ => rw [cpow, natFold_succ]; omega

/-- **Capped powers of two are realizable.** If $E$ and $K$ are realizable, so is $a \mapsto$
`cpow (E a) (K a)`. -/
theorem Re.cpow {E K : α → ℕ} (hE : Re E) (hK : Re K) : Re (fun a => cpow (E a) (K a)) := by
  have h2v : Re (fun p : α × ℕ × ℕ => min (2 * p.2.2) (K p.1)) :=
    Re.min ((Re.add (Re.snd (Re.snd Re.id)) (Re.snd (Re.snd Re.id))).congr fun p => by ring)
      (hK.comp (Re.fst Re.id))
  exact Re.natFoldB E (fun a => K a + 1) (fun _ => 1) (fun a _ x => min (2 * x) (K a)) hE
    (Re.succ hK) (Re.const 1) h2v (fun a i _ => by
      simp only [enc_nat, List.length_replicate]
      exact cpow_le i (K a))

private theorem log_eq_countB (n : ℕ) :
    Nat.log 2 n = countB n (fun e => decide (cpow (e + 1) (n + 1) ≤ n)) := by
  rw [countB_eq]
  by_cases hn : n = 0
  · subst hn; simp
  have : ((Finset.range n).filter fun e => decide (cpow (e + 1) (n + 1) ≤ n) = true) =
      Finset.range (Nat.log 2 n) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    rw [cpow_eq (by omega)]
    have hiff : 2 ^ (e + 1) ≤ n ↔ e + 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) hn).symm
    have hlog : Nat.log 2 n < n := by
      have h1 := Nat.pow_log_le_self 2 hn
      have h2 : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
      omega
    constructor
    · rintro ⟨_, h⟩
      have : 2 ^ (e + 1) ≤ n := by omega
      have := hiff.mp this
      omega
    · intro h
      have := hiff.mpr (by omega)
      omega
  rw [this, Finset.card_range]

private theorem clog_eq_countB (K : ℕ) :
    Nat.clog 2 K = countB K (fun e => decide (cpow e K < K)) := by
  rw [countB_eq]
  by_cases hK : K = 0
  · subst hK; simp
  have : ((Finset.range K).filter fun e => decide (cpow e K < K) = true) =
      Finset.range (Nat.clog 2 K) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    rw [cpow_eq (by omega)]
    have hiff : K ≤ 2 ^ e ↔ Nat.clog 2 K ≤ e := (Nat.clog_le_iff_le_pow (by norm_num)).symm
    have hclog : Nat.clog 2 K ≤ K := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    constructor
    · rintro ⟨_, h⟩
      by_contra hc
      have := hiff.mpr (by omega)
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      by_contra hc
      have := hiff.mp (by omega)
      omega
  rw [this, Finset.card_range]

/-- **Binary logarithms are realizable.** If $f$ is realizable, so is
$a \mapsto \lfloor \log_2 f(a) \rfloor$. -/
theorem Re.log2 {f : α → ℕ} (hf : Re f) : Re (fun a => Nat.log 2 (f a)) :=
  Re.congr (Re.countB hf (Re.le (Re.cpow (Re.succ (Re.snd Re.id))
    (Re.succ (hf.comp (Re.fst Re.id)))) (hf.comp (Re.fst Re.id))))
    fun a => (log_eq_countB (f a)).symm

/-- **Ceiling binary logarithms are realizable.** If $f$ is realizable, so is
$a \mapsto \lceil \log_2 f(a) \rceil$. -/
theorem Re.clog2 {f : α → ℕ} (hf : Re f) : Re (fun a => Nat.clog 2 (f a)) :=
  Re.congr (Re.countB hf (Re.lt (Re.cpow (Re.snd Re.id) (hf.comp (Re.fst Re.id)))
    (hf.comp (Re.fst Re.id)))) fun a => (clog_eq_countB (f a)).symm

/-- **Primality by trial division.** -/
def primeB (x : ℕ) : Bool :=
  decide (2 ≤ x) && decide (countB x (fun d => decide (2 ≤ d) && decide (x % d = 0)) = 0)

private theorem primeB_iff (x : ℕ) : primeB x = true ↔ x.Prime := by
  rw [Nat.prime_def_lt]
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, countB_eq_zero_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h2, H⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hdvd
      omega
    rcases H m hm with h | h
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h
  · rintro ⟨h2, H⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : 2 ≤ d
    · right
      intro hmod
      have := H d hd (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · left; exact hd2

/-- **Prime search.** Starting from $s$, step to the next number until a prime is reached; $N$
steps. -/
def searchN (s N : ℕ) : ℕ := PolyKit.natFold (fun _ x => if primeB x then x else x + 1) N s

private theorem searchN_eq {s p : ℕ} (hsp : s ≤ p) (hp : p.Prime)
    (hmin : ∀ q, s ≤ q → q < p → ¬ q.Prime) (N : ℕ) : searchN s N = min (s + N) p := by
  induction N with
  | zero => simp only [searchN, natFold_zero, Nat.add_zero]; omega
  | succ N ih =>
    rw [searchN, natFold_succ, ← searchN, ih]
    by_cases h : s + N < p
    · rw [Nat.min_eq_left h.le]
      have : primeB (s + N) = false := by
        rw [Bool.eq_false_iff, ne_eq, primeB_iff]
        exact hmin _ (by omega) h
      rw [this]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · rw [Nat.min_eq_right (by omega), ite_eq_left ((primeB_iff p).mpr hp)]
      omega

private theorem pP_le (c ℓ : ℕ) : pP c ℓ ≤ 2 ^ pK c ℓ := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (pK c ℓ - 1))
    (pow_ne_zero _ (by norm_num))
  have hK : 1 ≤ pK c ℓ := by unfold pK; omega
  have : 2 * 2 ^ (pK c ℓ - 1) = 2 ^ pK c ℓ := by
    rw [← pow_succ']
    congr 1
  exact (Nat.find_min' _ ⟨hlt, hq⟩).trans (this ▸ hle)

private theorem pP_eq_searchN (c ℓ : ℕ) : pP c ℓ = searchN (2 ^ (pK c ℓ - 1) + 1) (2 ^ pK c ℓ) := by
  obtain ⟨h1, h2⟩ := pP_spec c ℓ
  rw [searchN_eq h1 h2 (fun q hq hlt hpr => Nat.find_min _ hlt ⟨hq, hpr⟩)]
  exact (Nat.min_eq_right ((pP_le c ℓ).trans (Nat.le_add_left _ _))).symm

/-- **Primality is realizable.** If $f$ is realizable, so is the trial-division test `primeB (f a)`.
-/
theorem Re.primeB {f : α → ℕ} (hf : Re f) : Re (fun a => EncoderSpec.primeB (f a)) := by
  refine Re.and (Re.le (Re.const 2) hf) (Re.eq (Re.countB hf ?_) (Re.const 0))
  exact Re.and (Re.le (Re.const 2) (Re.snd Re.id))
    (Re.eq (Re.mod (hf.comp (Re.fst Re.id)) (Re.snd Re.id)) (Re.const 0))

/-- **Prime search is realizable.** If $S$ and $N$ are realizable, so is $a \mapsto$
`searchN (S a) (N a)`. -/
theorem Re.searchN {S N : α → ℕ} (hS : Re S) (hN : Re N) :
    Re (fun a => EncoderSpec.searchN (S a) (N a)) := by
  refine Re.natFoldB N (fun a => S a + N a) S
    (fun _ _ x => if EncoderSpec.primeB x then x else x + 1)
    hN (Re.add hS hN) hS (Re.ite (Re.primeB (Re.snd (Re.snd Re.id))) (Re.snd (Re.snd Re.id))
      (Re.succ (Re.snd (Re.snd Re.id)))) (fun a i hi => ?_)
  simp only [enc_nat, List.length_replicate]
  have key : ∀ j, PolyKit.natFold (fun _ x => if EncoderSpec.primeB x then x else x + 1) j (S a) ≤
      S a + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [natFold_succ]; split <;> omega
  have := key i
  omega

/-! ### Bounds on the parameters -/

private theorem pH_le (c ℓ : ℕ) : pH c ℓ ≤ ℓ := by
  unfold pH
  rcases Nat.eq_zero_or_pos (pM c) with h | h
  · rw [h, Nat.div_zero]; omega
  rcases Nat.eq_zero_or_pos ℓ with hl | hl
  · subst hl
    rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨a, ha⟩ : ∃ a, pM c = a + 1 := ⟨pM c - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, ℓ = b + 1 := ⟨ℓ - 1, by omega⟩
    rw [ha, hb]
    have : a * b ≥ 0 := Nat.zero_le _
    have e : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    omega

/-- **The index length is at most the field element length.** $\kappa \le K$ for all parameters. -/
theorem pKappa_le (c ℓ : ℕ) : pKappa c ℓ ≤ pK c ℓ :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- **Constant of the design bound.** -/
def bD (c : ℕ) : ℕ := ((pM c + 1) * (Nat.clog 2 (pM c) + 4)) ^ 2 + 1

private theorem pD1_le (c ℓ : ℕ) : pD1 c ℓ ≤ bD c * (ℓ + 1) := by
  have hh := pH_le c ℓ
  unfold pD1 bD
  set B := (pM c + 1) * (Nat.clog 2 (pM c) + 4)
  rcases Nat.eq_zero_or_pos (pH c ℓ) with h0 | h0
  · rw [pInter, h0, Nat.mul_zero, Nat.div_zero]
    nlinarith
  have hK : pK c ℓ ≤ (Nat.clog 2 (pM c) + 4) * pH c ℓ := by
    unfold pK
    nlinarith
  have hn1 : pN1 c ℓ ≤ B * pH c ℓ := by
    unfold pN1
    have := pKappa_le c ℓ
    have h1 : pM c * pK c ℓ + pKappa c ℓ ≤ (pM c + 1) * pK c ℓ := by nlinarith
    calc _ ≤ (pM c + 1) * pK c ℓ := h1
      _ ≤ (pM c + 1) * ((Nat.clog 2 (pM c) + 4) * pH c ℓ) := Nat.mul_le_mul_left _ hK
      _ = B * pH c ℓ := by ring
  have hdiv : 10 * pN1 c ℓ ^ 2 / pInter c ℓ ≤ B ^ 2 * pH c ℓ := by
    apply Nat.div_le_of_le_mul
    unfold pInter
    have h2 : pN1 c ℓ ^ 2 ≤ (B * pH c ℓ) ^ 2 := Nat.pow_le_pow_left hn1 2
    nlinarith
  have : B ^ 2 * pH c ℓ ≤ B ^ 2 * ℓ := Nat.mul_le_mul_left _ hh
  nlinarith

private theorem two_pow_pD1_le (c ℓ : ℕ) : 2 ^ pD1 c ℓ ≤ (2 * 2 ^ ℓ) ^ bD c := by
  rw [← pow_succ', ← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by norm_num) (pD1_le c ℓ)

/-! ### The parameters are realizable -/

section params

variable (c : ℕ) {L : α → ℕ}

/-- **The block length is realizable.** If $L$ is realizable, so is $a \mapsto h(c, L(a))$. -/
theorem Re.pH (hL : Re L) : Re (fun a => Amplification.pH c (L a)) :=
  (Re.div (Re.sub (Re.add hL (Re.const (pM c))) (Re.const 1)) (Re.const (pM c))).congr
    fun _ => rfl

/-- **The field element length is realizable.** If $L$ is realizable, so is $a \mapsto K(c, L(a))$.
-/
theorem Re.pK (hL : Re L) : Re (fun a => Amplification.pK c (L a)) :=
  (Re.add (Re.add (Re.pH c hL) (Re.const (Nat.clog 2 (pM c)))) (Re.const 3)).congr fun _ => rfl

/-- **The index length is realizable.** If $L$ is realizable, so is $a \mapsto \kappa(c, L(a))$. -/
theorem Re.pKappa (hL : Re L) : Re (fun a => Amplification.pKappa c (L a)) :=
  (Re.clog2 (Re.pK c hL)).congr fun _ => rfl

/-- **The mild-hardness input length is realizable.** If $L$ is realizable, so is
$a \mapsto n_1(c, L(a))$. -/
theorem Re.pN1 (hL : Re L) : Re (fun a => Amplification.pN1 c (L a)) :=
  (Re.add (Re.mul (Re.const (pM c)) (Re.pK c hL)) (Re.pKappa c hL)).congr fun _ => rfl

/-- **The design intersection bound is realizable.** If $L$ is realizable, so is $a \mapsto$
`pInter c (L a)`. -/
theorem Re.pInter (hL : Re L) : Re (fun a => Amplification.pInter c (L a)) :=
  (Re.mul (Re.const 40) (Re.pH c hL)).congr fun _ => rfl

/-- **The design universe is realizable.** If $L$ is realizable, so is $a \mapsto D_1(c, L(a))$. -/
theorem Re.pD1 (hL : Re L) : Re (fun a => Amplification.pD1 c (L a)) :=
  (Re.add (Re.div (Re.mul (Re.const 10) (Re.pow_const (Re.pN1 c hL) 2)) (Re.pInter c hL))
    (Re.const 1)).congr fun _ => rfl

/-- **The hash index length is realizable.** If $L$ is realizable, so is $a \mapsto$
`pKappa2 c (L a)`. -/
theorem Re.pKappa2 (hL : Re L) : Re (fun a => Amplification.pKappa2 c (L a)) :=
  (Re.mul (Re.const 4) (Re.pH c hL)).congr fun _ => rfl

end params

section powers

variable (c : ℕ) {T : α → List Bool}

/-- **The input length parameter is realizable.** If the table $T$ is realizable, so is
$a \mapsto \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.lg (hT : Re T) : Re (fun a => Nat.log 2 (T a).length) := Re.log2 (Re.length'.comp hT)

/-- **The table size is realizable.** If $T$ is realizable, so is
$a \mapsto 2^{\lfloor \log_2 |T(a)| \rfloor}$. -/
theorem Re.twoPowLg (hT : Re T) : Re (fun a => 2 ^ Nat.log 2 (T a).length) :=
  Re.pow2 (Re.lg hT) (Re.succ (Re.length'.comp hT)) fun _ => two_pow_log_le _

/-- **Powers of two of the block length are realizable.** If $T$ is realizable, so is
$a \mapsto 2^{h(c, \ell)}$ with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.twoPowH (hT : Re T) : Re (fun a => 2 ^ Amplification.pH c (Nat.log 2 (T a).length)) :=
  Re.pow2 (Re.pH c (Re.lg hT)) (Re.twoPowLg hT) fun a =>
    Nat.pow_le_pow_right (by norm_num) (pH_le c _)

/-- **The number of XOR copies is realizable.** If $T$ is realizable, so is $a \mapsto$
`pCopies c ℓ` with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.pCopies (hT : Re T) : Re (fun a => Amplification.pCopies c (Nat.log 2 (T a).length)) :=
  (Re.pow_const (Re.twoPowH c hT) 4).congr fun a => by
    rw [Amplification.pCopies, Amplification.pKappa2, mul_comm, pow_mul]

/-- **Powers of two of the field element length are realizable.** If $T$ is realizable, so is
$a \mapsto 2^{K(c, \ell)}$ with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.twoPowK (hT : Re T) : Re (fun a => 2 ^ Amplification.pK c (Nat.log 2 (T a).length)) :=
  (Re.mul (Re.twoPowH c hT) (Re.const (2 ^ (Nat.clog 2 (pM c) + 3)))).congr fun a => by
    rw [Amplification.pK, add_assoc, pow_add 2 (Amplification.pH c (Nat.log 2 (T a).length))]

/-- **Half powers of two of the field element length are realizable.** If $T$ is realizable, so is
$a \mapsto 2^{K(c, \ell) - 1}$ with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.twoPowKm1 (hT : Re T) :
    Re (fun a => 2 ^ (Amplification.pK c (Nat.log 2 (T a).length) - 1)) :=
  (Re.mul (Re.twoPowH c hT) (Re.const (2 ^ (Nat.clog 2 (pM c) + 2)))).congr fun a => by
    rw [show Amplification.pK c (Nat.log 2 (T a).length) - 1 =
      Amplification.pH c (Nat.log 2 (T a).length) + (Nat.clog 2 (pM c) + 2) by
        unfold Amplification.pK; omega,
      pow_add 2 (Amplification.pH c (Nat.log 2 (T a).length))]

/-- **The field size is realizable.** If $T$ is realizable, so is $a \mapsto p(c, \ell)$ with
$\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.pP (hT : Re T) : Re (fun a => Amplification.pP c (Nat.log 2 (T a).length)) :=
  (Re.searchN (Re.succ (Re.twoPowKm1 c hT)) (Re.twoPowK c hT)).congr fun _ =>
    (pP_eq_searchN c _).symm

/-- **The number of design masks is realizable.** If $T$ is realizable, so is
$a \mapsto 2^{D_1(c, \ell)}$ with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.twoPowD1 (hT : Re T) : Re (fun a => 2 ^ Amplification.pD1 c (Nat.log 2 (T a).length)) :=
  Re.pow2 (Re.pD1 c (Re.lg hT))
    (Re.pow_const (Re.mul (Re.const 2) (Re.twoPowLg hT)) (bD c)) fun _ => two_pow_pD1_le c _

/-- **The output length is realizable.** If $T$ is realizable, so is $a \mapsto 2^{A(c)(\ell + 1)}$
with $\ell = \lfloor \log_2 |T(a)| \rfloor$. -/
theorem Re.outCount (hT : Re T) :
    Re (fun a => 2 ^ (pA c * (Nat.log 2 (T a).length + 1))) :=
  (Re.pow_const (Re.mul (Re.const 2) (Re.twoPowLg hT)) (pA c)).congr fun a => by
    rw [← pow_succ', ← pow_mul, mul_comm]

end powers

end Cslib.Complexity.NisanWigderson.Amplification.EncoderSpec
