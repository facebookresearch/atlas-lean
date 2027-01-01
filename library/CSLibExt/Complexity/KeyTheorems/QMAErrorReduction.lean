/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.KFoldThreshold
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import CSLibExt.Computability.Complexity.QMA.KFoldAmplification
import CSLibExt.Computability.Complexity.QMA.KFoldPolyTime
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# QMA error reduction by parallel repetition

Running $k$ copies of a QMA verifier on separate witness registers and accepting when strictly
more than $k (c + s)/2$ copies accept makes the completeness error and the soundness error each
at most $2^{-p}$ once $k \ge 2 \ln 2 \, q^2 (p + 1)$ for a gap $c - s \ge 1/q$. Completeness is
witnessed by the product of $k$ copies of a single-copy witness accepted with probability at least
$c$; soundness bounds the acceptance probability of every normalized joint witness on the $k$
registers, entangled ones included. The error bounds for one input are
`Cslib.Complexity.Classes.QMA.kfold_amplify`; this module chooses the count and the threshold,
proves that the repeated circuit is generated in polynomial time, and assembles the theorem.

Sources: C. Marriott and J. Watrous, "Quantum Arthur–Merlin games", arXiv:cs/0506068,
Definition 3.1 and Theorem 3.2;
J. Watrous, "Quantum computational complexity", arXiv:0804.3401, Section V.3;
R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Section 14.1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open scoped Matrix ComplexOrder

set_option autoImplicit false

/-- The exact number $\lceil 2 \ln 2 \cdot q(n)^2 \, (p(n) + 1) \rceil$ of parallel verifier copies,
for polynomials $p$ and $q$ with natural-number coefficients and $n \in \mathbb{N}$, where $\ln$ is
the natural logarithm. -/
noncomputable def parallelRepetitionCount (p q : Polynomial ℕ) (n : ℕ) : ℕ :=
  ⌈2 * Real.log 2 * (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1)⌉₊

/-- The integer threshold $\lfloor k \, (c(n) + s(n))/2 \rfloor + 1$ (the floor taken in
$\mathbb{N}$) for strictly more than $k \, (c(n) + s(n))/2$ accepting copies when $c(n)+s(n) \ge 0$,
for $k, n \in \mathbb{N}$ and real-valued completeness and soundness bounds $c$ and $s$ on
$\mathbb{N}$.
-/
noncomputable def parallelRepetitionThreshold (c s : ℕ → ℝ) (k n : ℕ) : ℕ :=
  ⌊(k : ℝ) * (c n + s n) / 2⌋₊ + 1

/-! ### The repetition count and the threshold -/

/-- **The repetition count is positive** when $q(n) > 0$. -/
theorem parallelRepetitionCount_pos (p q : Polynomial ℕ) (n : ℕ) (hq : 0 < q.eval n) :
    0 < parallelRepetitionCount p q n := by
  unfold parallelRepetitionCount
  rw [Nat.ceil_pos]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqR : (0 : ℝ) < (↑(q.eval n) : ℝ) := Nat.cast_pos.mpr hq
  positivity

/-- **Upper bound on the repetition count**: $k(n) \le 2 q(n)^2 (p(n) + 1)$, since
$\ln 2 < 1$. -/
theorem parallelRepetitionCount_le (p q : Polynomial ℕ) (n : ℕ) :
    parallelRepetitionCount p q n ≤ 2 * q.eval n ^ 2 * (p.eval n + 1) := by
  unfold parallelRepetitionCount
  rw [Nat.ceil_le]
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : (0 : ℝ) ≤ (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1) := by positivity
  push_cast
  nlinarith

/-- **The repetition count suffices for error $2^{-p}$**: for a gap $c - s \ge 1/q(n)$,
$2 \ln 2 \, (p(n) + 1) \le k(n) (c - s)^2$. -/
theorem two_log_two_le_parallelRepetitionCount_mul_sq (p q : Polynomial ℕ) (n : ℕ)
    {c s : ℝ} (hq : 0 < q.eval n) (hgap : 1 / (↑(q.eval n) : ℝ) ≤ c - s) :
    2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1) ≤
      (parallelRepetitionCount p q n : ℝ) * (c - s) ^ 2 := by
  have hqR : (0 : ℝ) < (↑(q.eval n) : ℝ) := Nat.cast_pos.mpr hq
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk := Nat.le_ceil (2 * Real.log 2 * (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1))
  have hqd : 1 ≤ (↑(q.eval n) : ℝ) * (c - s) := by
    rw [div_le_iff₀' hqR] at hgap
    linarith
  have hqd2 : 1 ≤ ((↑(q.eval n) : ℝ) * (c - s)) ^ 2 := by nlinarith
  have hA : 0 ≤ 2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1) := by positivity
  have hcs : 0 ≤ (c - s) ^ 2 := sq_nonneg _
  calc 2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1)
      ≤ 2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1) * ((↑(q.eval n) : ℝ) * (c - s)) ^ 2 := by
        nlinarith
    _ = 2 * Real.log 2 * (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1) * (c - s) ^ 2 := by
        ring
    _ ≤ (parallelRepetitionCount p q n : ℝ) * (c - s) ^ 2 :=
        mul_le_mul_of_nonneg_right hk hcs

/-- **The threshold counts strictly above the midpoint**: for $c(n) + s(n) \ge 0$,
$T \le j$ exactly when $k (c(n) + s(n))/2 < j$. -/
theorem parallelRepetitionThreshold_le_iff (c s : ℕ → ℝ) (k n : ℕ) (hcs : 0 ≤ c n + s n)
    (j : ℕ) :
    parallelRepetitionThreshold c s k n ≤ j ↔ (k : ℝ) * (c n + s n) / 2 < (j : ℝ) := by
  unfold parallelRepetitionThreshold
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity)]

/-! ### Polynomial bounds and polynomial time -/

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.TM2Composition (eval_mono)

-- A nonnegative encoded rational with nonzero denominator is its numerator over its denominator.
private theorem toRat_eq_div {e : RatEnc} (hq : e.2.2 ≠ 0) {v : ℝ} (hv : (toRat e : ℝ) = v)
    (h0 : 0 ≤ v) : v = (e.2.1 : ℝ) / e.2.2 := by
  obtain ⟨b, n, d⟩ := e
  change v = (n : ℝ) / d
  have hnd : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  cases b
  · have h : toRat (false, n, d) = (n : ℚ) / d := by simp [toRat]
    have h' : (toRat (false, n, d) : ℝ) = (n : ℝ) / d := by rw [h]; norm_num
    rw [← hv, h']
  · have h : toRat (true, n, d) = -((n : ℚ) / d) := by simp [toRat, neg_div]
    have h' : (toRat (true, n, d) : ℝ) = -((n : ℝ) / d) := by rw [h]; norm_num
    rw [h'] at hv
    linarith

-- The threshold is computed from the encodings of `c` and `s` by binary arithmetic.
private theorem polyRaw_threshold {c s : ℕ → ℝ}
    (hc_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = c x.length)
    (hs_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = s x.length)
    (hc_range : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1) (hs_range : ∀ n, s n ∈ Set.Icc (0 : ℝ) 1)
    {Kf : List Bool → ℕ} (hK : PolyRaw Kf) :
    PolyRaw (fun x => parallelRepetitionThreshold c s (Kf x) x.length) := by
  obtain ⟨ec, hec, hec'⟩ := hc_time
  obtain ⟨es, hes, hes'⟩ := hs_time
  have hC : PolyRaw ec := PolyRaw.of_bits hec
  have hS : PolyRaw es := PolyRaw.of_bits hes
  have pc : PolyRaw (fun x => (ec x).2.1) := PolyRaw.comp (f := ec) hC PolyRaw.snd_fst
  have qc : PolyRaw (fun x => (ec x).2.2) := PolyRaw.comp (f := ec) hC PolyRaw.snd_snd
  have ps : PolyRaw (fun x => (es x).2.1) := PolyRaw.comp (f := es) hS PolyRaw.snd_fst
  have qs : PolyRaw (fun x => (es x).2.2) := PolyRaw.comp (f := es) hS PolyRaw.snd_snd
  refine (PolyRaw.comp (PolyRaw.natDiv
    (PolyRaw.natMul hK (PolyRaw.natAdd (PolyRaw.natMul pc qs) (PolyRaw.natMul ps qc)))
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) qc) qs)) PolyRaw.succ).congr
    fun x => ?_
  obtain ⟨hqc, hcv⟩ := hec' x
  obtain ⟨hqs, hsv⟩ := hes' x
  have hc := toRat_eq_div hqc hcv (hc_range x.length).1
  have hs := toRat_eq_div hqs hsv (hs_range x.length).1
  unfold parallelRepetitionThreshold
  rw [hc, hs]
  have hqcR : ((ec x).2.2 : ℝ) ≠ 0 := by exact_mod_cast hqc
  have hqsR : ((es x).2.2 : ℝ) ≠ 0 := by exact_mod_cast hqs
  have he : (Kf x : ℝ) * ((ec x).2.1 / (ec x).2.2 + (es x).2.1 / (es x).2.2) / 2 =
      ((Kf x * ((ec x).2.1 * (es x).2.2 + (es x).2.1 * (ec x).2.2) : ℕ) : ℝ) /
        ((2 * (ec x).2.2 * (es x).2.2 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [he, Nat.floor_div_eq_div]

-- The repeated circuit is polynomial-time for raw polynomial-time, polynomially bounded counts.
private theorem isPolyTime_repeated (m a : Polynomial ℕ) {gates : List Bool → List QGate}
    (hg_time : IsPolyTime gates) {Kf Tf : List Bool → ℕ} (hK : PolyRaw Kf) (hT : PolyRaw Tf)
    (R : Polynomial ℕ) (hKR : ∀ x, Kf x ≤ R.eval x.length) :
    IsPolyTime (fun x => kfoldGates (Kf x) (Tf x) x.length (m.eval x.length) (a.eval x.length)
      (gates x)) := by
  have hlen : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  refine (polyRaw_kfoldGates hK hT hlen (PolyRaw.polyEval m hlen) (PolyRaw.polyEval a hlen)
    (PolyRaw.of_bits hg_time) (R + Polynomial.X) ?_ ?_).isPolyTime
  · intro x
    have h1 := PolyRaw.length_le_encode_list x
    have h2 := eval_mono R h1
    have h3 := hKR x
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  · intro x
    have h1 := PolyRaw.length_le_encode_list x
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega

/-- **The number of copies is polynomial-time.** For polynomials $p$ and $q$ with natural-number
coefficients and $q(n) > 0$ for every $n$, the map sending a bit string $x$ to the number
$\lceil 2 \ln 2 \cdot q(|x|)^2 (p(|x|) + 1) \rceil$ of parallel verifier copies, written in
binary, is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_parallelRepetitionCount (p q : Polynomial ℕ) (hq_pos : ∀ n, 0 < q.eval n) :
    PolyRaw (fun x : List Bool => parallelRepetitionCount p q x.length) := by
  let Mp : Polynomial ℕ := Polynomial.C 2 * q ^ 2 * (p + 1)
  have hMp : ∀ n, Mp.eval n = 2 * q.eval n ^ 2 * (p.eval n + 1) := by intro n; simp [Mp]
  have hlen : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length
  have h := PolyRaw.ceil_mul_log_two (PolyRaw.polyEval Mp hlen) Mp
    (fun x => eval_mono Mp (PolyRaw.length_le_encode_list x))
    (fun x => by
      rw [hMp]
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (hq_pos x.length) 2))
        (Nat.succ_pos _))
  refine h.congr fun x => ?_
  unfold parallelRepetitionCount
  rw [hMp]
  congr 1
  push_cast
  ring

/-! ### The theorem -/

/-- **QMA error reduction by parallel repetition.** A uniform polynomial-size verifier with
completeness `c(n)` and soundness `s(n)` in `[0, 1]`, separated by at least `1/q(n)` for a
positive polynomial `q`, admits error at most `2⁻ᵖ⁽ⁿ⁾` by running exactly
`⌈2 ln 2 · q(n)² · (p(n) + 1)⌉` copies on distinct witness registers and accepting strictly
above the midpoint count. The witness has exactly `k(n) * m(n)` qubits. The repeated circuit
is generated in polynomial time and its witness, ancilla and gate counts are polynomially
bounded. Completeness uses the repeated product of any successful single-copy witness;
soundness quantifies over every normalized joint witness, including entangled witnesses.

This statement uses the exact rational-threshold instance of the source's computability
condition: `hc_time` and `hs_time` supply polynomial-time `RatEnc` outputs with nonzero
denominators whose real values are `c(|x|)` and `s(|x|)`. Time is measured on bitstrings `x`,
not on binary encodings of their lengths. No encoding of arbitrary real numbers is assumed.
The resource polynomials have natural coefficients, as in `QMAPromiseWith`. The verifier
hypotheses are the concrete witnesses of that definition. `hwidth` requires an output wire
and ensures the existing `kfoldGates` layout is valid.

The strict threshold is implemented by the natural floor plus one, rather than a ceiling.
The bound `O(q²(p+1))` includes `p = 0`; `O(q²p)` is asserted when `p` is eventually positive.
The final `QMAPromiseWith` conclusion permits padding to polynomial register lengths; the
explicit circuit conclusions retain the exact unpadded witness length.

Sources: C. Marriott and J. Watrous, "Quantum Arthur–Merlin games", arXiv:cs/0506068,
Definition 3.1, the following paragraph and Theorem 3.2 (Kitaev), with the subsequent
parallel-repetition discussion; Theorem 3.2 is proved in A. Y. Kitaev, A. H. Shen and M. N. Vyalyi,
Classical and Quantum Computation, American Mathematical Society, 2002, Section 14.2, as cited
there; J. Watrous, "Quantum computational complexity", arXiv:0804.3401, Section V.3;
R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Section 14.1.
The sources state the construction for sufficiently many copies; they do not state this count,
which is derived here.
This is witness-length-increasing amplification. -/
public theorem qma_error_reduction_by_parallel_repetition
    (Yes No : Set (List Bool)) (c s : ℕ → ℝ) (p q m a size : Polynomial ℕ)
    (gates : List Bool → List QGate)
    (hc_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = c x.length)
    (hs_time : ∃ enc : List Bool → RatEnc, IsPolyTime enc ∧
      ∀ x, (enc x).2.2 ≠ 0 ∧ (toRat (enc x) : ℝ) = s x.length)
    (hc_range : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hs_range : ∀ n, s n ∈ Set.Icc (0 : ℝ) 1)
    (hq_pos : ∀ n, 0 < q.eval n)
    (hgap : ∀ n : ℕ, 1 / (↑(q.eval n) : ℝ) ≤ c n - s n)
    (hg_time : IsPolyTime gates)
    (hg_size : ∀ x, (gates x).length ≤ size.eval x.length)
    (hg_wf : ∀ x, ∀ g ∈ gates x,
      QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g)
    (hwidth : ∀ x : List Bool, 0 < x.length + m.eval x.length + a.eval x.length)
    (hcomplete : ∀ x ∈ Yes, ∃ ψ : Fin (2 ^ m.eval x.length) → ℂ,
      sqNorm ψ = 1 ∧ c x.length ≤ acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)))
    (hsound : ∀ x ∈ No, ∀ ψ : Fin (2 ^ m.eval x.length) → ℂ, sqNorm ψ = 1 →
      acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)) ≤ s x.length) :
    let k := parallelRepetitionCount p q
    let T := fun n => parallelRepetitionThreshold c s (k n) n
    let witness := fun n => k n * m.eval n
    let ancilla := fun n => kfoldAncilla (k n) n (a.eval n)
    let repeated := fun x : List Bool =>
      kfoldGates (k x.length) (T x.length) x.length (m.eval x.length)
        (a.eval x.length) (gates x)
    let acceptance := fun (x : List Bool) (Ψ : Fin (2 ^ witness x.length) → ℂ) =>
      acceptProb (applyCircuit (x.length + witness x.length + ancilla x.length)
        (repeated x) (initState x (witness x.length) (ancilla x.length) Ψ))
    IsPolyTime repeated ∧
    (∃ M A G : Polynomial ℕ,
      (∀ n, witness n ≤ M.eval n) ∧ (∀ n, ancilla n ≤ A.eval n) ∧
      ∀ x, (repeated x).length ≤ G.eval x.length) ∧
    (∀ n, 0 < k n ∧ k n ≤ 2 * q.eval n ^ 2 * (p.eval n + 1)) ∧
    Asymptotics.IsBigO Filter.atTop (fun n => (k n : ℝ))
      (fun n => (↑(q.eval n) : ℝ) ^ 2 * ((↑(p.eval n) : ℝ) + 1)) ∧
    ((∀ᶠ n in Filter.atTop, 0 < p.eval n) →
      Asymptotics.IsBigO Filter.atTop (fun n => (k n : ℝ))
        (fun n => (↑(q.eval n) : ℝ) ^ 2 * (↑(p.eval n) : ℝ))) ∧
    (∀ n j : ℕ, T n ≤ j ↔ (k n : ℝ) * (c n + s n) / 2 < (j : ℝ)) ∧
    (∀ x, ∀ g ∈ repeated x,
      QGateWellFormed (x.length + witness x.length + ancilla x.length) g) ∧
    (∀ (x : List Bool) (Ψ : Fin (2 ^ witness x.length) → ℂ),
      acceptance x Ψ =
        (star Ψ ⬝ᵥ (thresholdOp (k x.length)
          (acceptOp x (m.eval x.length) (a.eval x.length) (gates x))
          (T x.length : ℝ) *ᵥ Ψ)).re) ∧
    (∀ x ∈ Yes, ∀ ψ : Fin (2 ^ m.eval x.length) → ℂ,
      sqNorm ψ = 1 →
      c x.length ≤ acceptProb
        (applyCircuit (x.length + m.eval x.length + a.eval x.length) (gates x)
          (initState x (m.eval x.length) (a.eval x.length) ψ)) →
      sqNorm (blockProd (fun _ : Fin (k x.length) => ψ)) = 1 ∧
      1 - ((2 : ℝ) ^ p.eval x.length)⁻¹ ≤
        acceptance x (blockProd (fun _ : Fin (k x.length) => ψ))) ∧
    (∀ x ∈ No, ∀ Ψ : Fin (2 ^ witness x.length) → ℂ, sqNorm Ψ = 1 →
      acceptance x Ψ ≤ ((2 : ℝ) ^ p.eval x.length)⁻¹) ∧
    QMAPromiseWith (fun x => 1 - ((2 : ℝ) ^ p.eval x.length)⁻¹)
      (fun x => ((2 : ℝ) ^ p.eval x.length)⁻¹) Yes No := by
  intro k T witness ancilla repeated acceptance
  have hcs : ∀ n, 0 ≤ c n + s n := fun n => add_nonneg (hc_range n).1 (hs_range n).1
  have hsc : ∀ n, s n ≤ c n := fun n => by
    have : 0 < 1 / (↑(q.eval n) : ℝ) := by
      have := hq_pos n
      positivity
    linarith [hgap n]
  have hkpos : ∀ n, 0 < k n := fun n => parallelRepetitionCount_pos p q n (hq_pos n)
  have hkle : ∀ n, k n ≤ 2 * q.eval n ^ 2 * (p.eval n + 1) :=
    fun n => parallelRepetitionCount_le p q n
  have hk2 : ∀ n, 2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1) ≤ (k n : ℝ) * (c n - s n) ^ 2 :=
    fun n => two_log_two_le_parallelRepetitionCount_mul_sq p q n (hq_pos n) (hgap n)
  have hTiff : ∀ n j : ℕ, T n ≤ j ↔ (k n : ℝ) * (c n + s n) / 2 < (j : ℝ) :=
    fun n j => parallelRepetitionThreshold_le_iff c s (k n) n (hcs n) j
  -- The polynomial count `2 q² (p + 1)` for the conclusion with polynomial register sizes.
  let Kp : Polynomial ℕ := Polynomial.C 2 * q ^ 2 * (p + 1)
  have hKpe : ∀ n, Kp.eval n = 2 * q.eval n ^ 2 * (p.eval n + 1) := by intro n; simp [Kp]
  have hkKp : ∀ n, k n ≤ Kp.eval n := fun n => (hkle n).trans (hKpe n).ge
  have hKp2 : ∀ n, 2 * Real.log 2 * ((↑(p.eval n) : ℝ) + 1) ≤
      ((Kp.eval n : ℕ) : ℝ) * (c n - s n) ^ 2 := fun n =>
    (hk2 n).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkKp n) (sq_nonneg _))
  have hTpiff : ∀ n j : ℕ, parallelRepetitionThreshold c s (Kp.eval n) n ≤ j ↔
      ((Kp.eval n : ℕ) : ℝ) * (c n + s n) / 2 < (j : ℝ) :=
    fun n j => parallelRepetitionThreshold_le_iff c s _ n (hcs n) j
  let Gp : Polynomial ℕ :=
    Kp * Polynomial.X + Kp * size + Polynomial.C 8 * (Kp + 1) ^ 2 + 1
  have hGp : ∀ (x : List Bool) (kk TT : ℕ), kk ≤ Kp.eval x.length →
      (kfoldGates kk TT x.length (m.eval x.length) (a.eval x.length) (gates x)).length ≤
        Gp.eval x.length := by
    intro x kk TT hkk
    have h1 := kfoldGates_length_le kk TT x.length (m.eval x.length) (a.eval x.length) (gates x)
    have h2 := hg_size x
    simp only [Gp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
    have h3 : kk * x.length ≤ Kp.eval x.length * x.length := Nat.mul_le_mul_right _ hkk
    have h4 : kk * (gates x).length ≤ Kp.eval x.length * size.eval x.length :=
      Nat.mul_le_mul hkk h2
    have h5 : (kk + 1) ^ 2 ≤ (Kp.eval x.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hKpoly : PolyRaw (fun x : List Bool => Kp.eval x.length) :=
    PolyRaw.polyEval Kp PolyRaw.length
  have hcount := polyRaw_parallelRepetitionCount p q hq_pos
  refine ⟨?_, ?_, fun n => ⟨hkpos n, hkle n⟩, ?_, ?_, hTiff, ?_, ?_, ?_, ?_, ?_⟩
  · -- The repeated circuit is generated in polynomial time.
    exact isPolyTime_repeated m a hg_time hcount
      (polyRaw_threshold hc_time hs_time hc_range hs_range hcount) Kp (fun x => hkKp _)
  · -- Polynomial witness, ancilla and gate counts.
    refine ⟨Kp * m, Kp * (Polynomial.X + a) + Kp + Polynomial.C 2, Gp, fun n => ?_,
      fun n => ?_, fun x => hGp x _ _ (hkKp _)⟩
    · simp only [witness, Polynomial.eval_mul]
      exact Nat.mul_le_mul_right _ (hkKp n)
    · simp only [ancilla, kfoldAncilla, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      have := Nat.mul_le_mul_right (n + a.eval n) (hkKp n)
      have := hkKp n
      omega
  · -- `k = O(q² (p + 1))`.
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr (hkle n)
    push_cast at h
    linarith
  · -- `k = O(q² p)` when `p` is eventually positive.
    intro hp
    refine Asymptotics.IsBigO.of_bound 4 (hp.mono fun n hn => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr (hkle n)
    push_cast at h
    have hp1 : (1 : ℝ) ≤ (↑(p.eval n) : ℝ) := by exact_mod_cast hn
    have hq2 : (0 : ℝ) ≤ (↑(q.eval n) : ℝ) ^ 2 := by positivity
    nlinarith
  · exact fun x => kfoldGates_wellFormed (hg_wf x) (hwidth x)
  · exact fun x Ψ => acceptProb_applyCircuit_kfoldGates (hg_wf x) (hwidth x) Ψ
  · intro x _ ψ hψ hc
    exact (kfold_amplify (hg_wf x) (hwidth x) (hsc x.length) (hk2 x.length)
      (hTiff x.length)).1 ψ hψ hc
  · intro x hx Ψ hΨ
    exact (kfold_amplify (hg_wf x) (hwidth x) (hsc x.length) (hk2 x.length)
      (hTiff x.length)).2 (fun ψ hψ => hsound x hx ψ hψ) Ψ hΨ
  · -- The promise class with the polynomial count `2 q² (p + 1)`.
    have hm : ∀ n, (Kp * m).eval n = Kp.eval n * m.eval n := fun n => Polynomial.eval_mul
    have ha : ∀ n, (Kp * (Polynomial.X + a) + Kp + Polynomial.C 2).eval n =
        kfoldAncilla (Kp.eval n) n (a.eval n) := by
      intro n
      simp only [kfoldAncilla, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    refine ⟨Kp * m, Kp * (Polynomial.X + a) + Kp + Polynomial.C 2, Gp,
      fun x => kfoldGates (Kp.eval x.length)
        (parallelRepetitionThreshold c s (Kp.eval x.length) x.length) x.length
        (m.eval x.length) (a.eval x.length) (gates x), ?_, fun x => hGp x _ _ le_rfl,
      fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact isPolyTime_repeated m a hg_time hKpoly
        (polyRaw_threshold hc_time hs_time hc_range hs_range hKpoly) Kp (fun x => le_rfl)
    · rw [hm, ha]
      exact kfoldGates_wellFormed (hg_wf x) (hwidth x)
    · rw [hm, ha]
      obtain ⟨ψ, hψ, hc⟩ := hcomplete x hx
      obtain ⟨h1, h2⟩ := (kfold_amplify (hg_wf x) (hwidth x) (hsc x.length) (hKp2 x.length)
        (hTpiff x.length)).1 ψ hψ hc
      exact ⟨_, h1, h2⟩
    · rw [hm, ha]
      exact (kfold_amplify (hg_wf x) (hwidth x) (hsc x.length) (hKp2 x.length)
        (hTpiff x.length)).2 (fun ψ hψ => hsound x hx ψ hψ)

end MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction
