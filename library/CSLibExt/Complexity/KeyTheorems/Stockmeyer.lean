/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Stockmeyer: approximate counting of #P functions in BPP^NP

Source:
L. J. Stockmeyer, "The complexity of approximate counting", Proceedings of the Fifteenth
Annual ACM Symposium on Theory of Computing (STOC 1983), 118-126 (journal version in
Information and Computation 1985).
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.Stockmeyer.Machine
import Mathlib.Data.Set.Card

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Stockmeyer

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Stockmeyer: approximate counting of #P functions in BPP^NP

Every `#P` function can be approximated in `BPP^NP`: a single randomized polynomial-time
machine with an `NP` oracle takes the input, a random string, and the precision parameter
in unary (a bitstring `prec` of length `n`, so `|prec| = n`), and outputs an estimate `E`
with `f x / (1 + 1/n) ≤ E ≤ f x * (1 + 1/n)` with probability at least `2/3`. The oracle
machine is the shared `evalOracle` model with a Boolean `NP` oracle; the machine is the
`nextQ`/`final` pair, the random string has `pRand (|x| + n)` bits, and the numbers of
queries and the query cap are polynomial in `|x| + n` (the precision is unary, so
polynomial time in the input length is polynomial in `|x| + n`); a separate hard-coded
machine per precision would be nonuniform. In particular approximate counting lies in
`BPP^NP`, hence in the polynomial hierarchy.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.AffineHashGF2
open MetaMathlibExt.Complexity.Stockmeyer

-- The estimate of a hash is within a factor $1 + 1/n$ of $|S|$.
private def goodHash (n m : ℕ) (S : Finset (Fin m → Bool))
    (Ab : (Fin m → Fin m → Bool) × (Fin m → Bool)) : Prop :=
  (S.card : ℚ) / (1 + 1 / (n : ℚ)) ≤ (estimateOf (100 * n ^ 2) m
      (fun k => min (bucket S Ab.1 Ab.2 k).card (100 * n ^ 2 + 1)) : ℚ) ∧
    (estimateOf (100 * n ^ 2) m
      (fun k => min (bucket S Ab.1 Ab.2 k).card (100 * n ^ 2 + 1)) : ℚ) ≤
      (S.card : ℚ) * (1 + 1 / (n : ℚ))

private instance (n m : ℕ) (S : Finset (Fin m → Bool)) : DecidablePred (goodHash n m S) :=
  fun Ab => by unfold goodHash; infer_instance

private theorem three_mul_ncard_good (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    {f : List Bool → ℕ}
    (hfR : ∀ x, f x = Set.ncard {w : Fin (p.eval x.length) → Bool | R (x, List.ofFn w) = true})
    (x prec : List Bool) (hn : 1 ≤ prec.length) :
    3 * Set.ncard {r : Fin ((p * p + p).eval (x.length + prec.length)) → Bool |
      let E := evalOracle ((Polynomial.C 100 * (Polynomial.X + (p * p + p) +
          (p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2 +
            Polynomial.C 1)).eval (x.length + prec.length)) nextQuery (finalEstimate p)
          (oracle p R) (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn r, prec))
          (((p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2).eval
            (x.length + prec.length)) []
      (f x : ℚ) / (1 + 1 / (prec.length : ℚ)) ≤ (E : ℚ) ∧
        (E : ℚ) ≤ (f x : ℚ) * (1 + 1 / (prec.length : ℚ))} ≥
      2 * 2 ^ ((p * p + p).eval (x.length + prec.length)) := by
  have hfx : f x = (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
      R (x, List.ofFn w) = true).card := by
    rw [hfR x, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  set L := x.length + prec.length with hL
  set n := prec.length with hn'
  set m := p.eval x.length with hm
  set N := (p * p + p).eval L with hN
  set F := ((p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2).eval L with hF
  set S := Finset.univ.filter fun w : Fin m → Bool => R (x, List.ofFn w) = true with hS
  have hmL : m ≤ p.eval L := MetaMathlibExt.TM2Composition.eval_mono p (by omega)
  have hM : m * m + m ≤ N := by
    simp only [hN, Polynomial.eval_add, Polynomial.eval_mul]
    have := Nat.mul_le_mul hmL hmL
    omega
  have hFbound : (m + 100 * n ^ 2 + 2) ^ 2 ≤ F := by
    simp only [hF, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    refine Nat.pow_le_pow_left ?_ 2
    have := Nat.pow_le_pow_left (show n ≤ L by omega) 2
    omega
  have hE : ∀ r : Fin N → Bool,
      evalOracle ((Polynomial.C 100 * (Polynomial.X + (p * p + p) +
          (p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2 +
            Polynomial.C 1)).eval L) nextQuery (finalEstimate p)
          (oracle p R) (bitEncode (x, List.ofFn r, prec)) F [] =
        estimateOf (100 * n ^ 2) m (fun k => min
          (bucket S (hashOfBits m (List.ofFn r)).1 (hashOfBits m (List.ofFn r)).2 k).card
          (100 * n ^ 2 + 1)) := by
    intro r
    rw [evalOracle_nextQuery _ _ _ _ _ (fun i hi => ?_)]
    · exact finalEstimate_history p R x (List.ofFn r) prec F hFbound
    · rw [length_query, List.length_ofFn]
      have hsz : i.size ≤ i := Nat.size_le.2 i.lt_two_pow_self
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hNe : N = p.eval L * p.eval L + p.eval L := by
        simp [hN, Polynomial.eval_add, Polynomial.eval_mul]
      rw [← hNe, ← hF]
      omega
  have hset : {r : Fin N → Bool |
      let E := evalOracle ((Polynomial.C 100 * (Polynomial.X + (p * p + p) +
          (p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2 +
            Polynomial.C 1)).eval L) nextQuery (finalEstimate p)
          (oracle p R) (bitEncode (x, List.ofFn r, prec)) F []
      (f x : ℚ) / (1 + 1 / (n : ℚ)) ≤ (E : ℚ) ∧ (E : ℚ) ≤ (f x : ℚ) * (1 + 1 / (n : ℚ))} =
      ↑(Finset.univ.filter fun r : Fin N → Bool =>
        goodHash n m S (hashOfBits m (List.ofFn r))) := by
    ext r
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    rw [hE r, hfx]
    exact Iff.rfl
  rw [hset, Set.ncard_coe_finset, card_filter_hashOfBits hM (goodHash n m S)]
  have hbad : 3 * (Finset.univ.filter fun Ab => ¬ goodHash n m S Ab).card ≤ 2 ^ (m * m + m) :=
    three_mul_card_bad_le S hn
  have huniv : (Finset.univ : Finset ((Fin m → Fin m → Bool) × (Fin m → Bool))).card =
      2 ^ (m * m + m) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_add]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (goodHash n m S)
  rw [huniv] at hsum
  have key : 2 * 2 ^ (m * m + m) ≤ 3 * (Finset.univ.filter (goodHash n m S)).card := by omega
  have hpow : 2 ^ N = 2 ^ (m * m + m) * 2 ^ (N - (m * m + m)) := by
    rw [← pow_add, Nat.add_sub_cancel' hM]
  calc 2 * 2 ^ N = 2 * 2 ^ (m * m + m) * 2 ^ (N - (m * m + m)) := by rw [hpow, mul_assoc]
    _ ≤ 3 * (Finset.univ.filter (goodHash n m S)).card * 2 ^ (N - (m * m + m)) :=
      Nat.mul_le_mul_right _ key
    _ = _ := by rw [mul_assoc]

/-- **Stockmeyer: approximate counting of #P functions in BPP^NP.** For every function $f$ in
$\#P$ there are a decision problem $O$ in NP, polynomials $p_r$, $p$ and $q$ with
natural-number coefficients, and polynomial-time computable functions $\mathrm{nextQ}$ and
$\mathrm{final}$, each taking a bitstring and a list of query/answer pairs (bitstring, boolean),
with $\mathrm{nextQ}$ returning a bitstring and $\mathrm{final}$ returning a natural number,
such that the following holds. Let $x$ and $w$ be bitstrings with $n = |w| \ge 1$, where $|\cdot|$
denotes length, and put $m = |x| + n$. For a bitstring $r$ of length $p_r(m)$, let $E(r)$ be the
output of the oracle computation that chooses queries with $\mathrm{nextQ}$ and decides with
$\mathrm{final}$, run with oracle $O$, query-length cap $q(m)$ and $p(m)$ adaptive queries on
the bitstring encoding of the pair $(x, (r, w))$ from the empty history. Then
$f(x)/(1 + 1/n) \le E(r) \le f(x) \cdot (1 + 1/n)$, computed in the rationals, for at least two
thirds of the $2^{p_r(m)}$ bitstrings $r$ of length $p_r(m)$.

The bitstring $w$ gives the precision $n$ in unary; the number of random bits, the number of
queries and the query-length cap are all polynomial in $|x| + n$.

Source: L. J. Stockmeyer, "The complexity of approximate counting", Proceedings of the Fifteenth
Annual ACM Symposium on Theory of Computing (STOC 1983), 118-126 (journal version in
Information and Computation 1985). -/
public theorem stockmeyer_approximate_counting :
    ∀ f : List Bool → ℕ, f ∈ SharpP →
      ∃ O : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        O ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∃ pRand p q : Polynomial ℕ,
      ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → ℕ,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ (x : List Bool) (prec : List Bool), 1 ≤ prec.length →
        3 * Set.ncard {r : Fin (pRand.eval (x.length + prec.length)) → Bool |
          let E := evalOracle (q.eval (x.length + prec.length)) nextQ final O
            (MetaMathlibExt.BitstringEncoding.bitEncode (x, List.ofFn r, prec))
            (p.eval (x.length + prec.length)) []
          (f x : ℚ) / (1 + 1 / (prec.length : ℚ)) ≤ (E : ℚ) ∧
            (E : ℚ) ≤ (f x : ℚ) * (1 + 1 / (prec.length : ℚ))} ≥
          2 * 2 ^ (pRand.eval (x.length + prec.length)) := by
  intro f hf
  obtain ⟨p, R, hR, hfR⟩ := hf
  refine ⟨oracle p R, oracle_mem_NP p hR, p * p + p,
    (p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2,
    Polynomial.C 100 * (Polynomial.X + (p * p + p) +
      (p + Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 2) ^ 2 + Polynomial.C 1),
    nextQuery, finalEstimate p, isPolyTime_nextQuery, isPolyTime_finalEstimate p, ?_⟩
  intro x prec hn
  exact three_mul_ncard_good p R hfR x prec hn

end MetaMathlibExt.Complexity.KeyTheorems.Stockmeyer
