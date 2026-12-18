/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.KeyTheorems.GoldreichLevin
public import CSLibExt.Coding.HadamardLocalDecoder
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.GoldreichLevinOracleListDecodingWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Goldreich–Levin list decoding of the Hadamard code with oracle access

A probabilistic oracle algorithm that, given `n` and `ε = 1 / m` in unary, lists in
polynomial time all Hadamard codewords agreeing with an arbitrary oracle on at least a
`1 / 2 + ε` fraction of positions.
-/

/-- **Oracle answers from a Boolean function.** For `B : {0, 1} ^ n → {0, 1}` and a query
bitstring `q`, answer with `B` applied to the `n`-bit string whose `i`-th bit is the `i`-th
bit of `q`, or `false` when `q` is not `n` bits long. The intended machine only issues
`n`-bit queries. -/
def queryOracle {n : ℕ} (B : (Fin n → Bool) → Bool) (q : List Bool) : Bool :=
  if q.length = n then B (fun i => q.getD i.val false) else false

/-- **Decoding the output bitstring into candidate codewords.** Split the output bitstring
into consecutive blocks of `n` bits, dropping a trailing partial block, and read each block
as one `n`-bit string. For `n = 0` there is a single empty word, which is returned. -/
def decodeCandidates (n : ℕ) (out : List Bool) : List (Fin n → Bool) :=
  match n with
  | 0 => [fun i => nomatch i]
  | n + 1 =>
    (List.range (out.length / (n + 1))).map fun j i =>
      out.getD (j * (n + 1) + i.val) false

/-- **The candidate list produced by one run.** Run the oracle machine that chooses queries
with `nextQ` and outputs with `final`, with oracle answers from `B`, query-length cap `cap`
and at most `fuel` adaptive queries, on the bitstring encoding of the unary input tapes and the
coins, starting from the empty history; then decode the output bitstring into candidates. -/
def glList (nextQ : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → List Bool)
    {n : ℕ} (B : (Fin n → Bool) → Bool)
    (ntape mtape : List Bool) (cap fuel : ℕ) (coins : List Bool) :
    List (Fin n → Bool) :=
  decodeCandidates n (evalOracle cap nextQ final (queryOracle B)
    (MetaMathlibExt.BitstringEncoding.bitEncode (ntape, mtape, coins)) fuel [])

/-- **Heavy codewords.** An `n`-bit string `x` is heavy for `B` at accuracy `1 / m` when the
fraction of `r ∈ {0, 1} ^ n` with `B r = ⟨x, r⟩` is at least `1 / 2 + 1 / m`, where `⟨x, r⟩`
is the inner product modulo 2 (`xorDot`). For `m = 0`, the reciprocal term is taken to be zero, so
the agreement threshold is `1 / 2`. -/
def isHeavy {n : ℕ} (B : (Fin n → Bool) → Bool) (m : ℕ) (x : Fin n → Bool) : Prop :=
  (1 / 2 : ℚ) + 1 / (m : ℚ) ≤
    (Set.ncard {r : Fin n → Bool |
      B r = MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin.xorDot x r} : ℚ) /
      (2 : ℚ) ^ n

/-- **Goldreich–Levin list decoding of the Hadamard code with oracle access.** There is a
probabilistic oracle algorithm `GL` that, on input `n` and `ε = 1 / m` (given in unary),
runs in time polynomial in `n` and `m` and, for every oracle `B : {0, 1} ^ n → {0, 1}` (with
no efficiency assumption on `B`), outputs with probability at least `1 / 2` a list `L` of
`n`-bit strings, of size polynomial in `n` and `m`, such that every `x ∈ {0, 1} ^ n` with
`Pr_{r ← {0, 1} ^ n}[B(r) = ⟨x, r⟩] ≥ 1 / 2 + ε` belongs to `L`, simultaneously for all such
`x`, where `⟨x, r⟩` is the inner product modulo 2.

The algorithm is the shared `evalOracle` model: polynomial-time next-query and output
functions with a polynomial number of adaptive queries. The inputs are bitstring tapes whose
lengths are `n` and `m` (the repository's unary convention); the number of coins, the number
of queries and the query-length cap are given by polynomials in `n + m`, so polynomial time
per call in the input length is polynomial time in `n` and `m` overall. The output list
length is bounded by a further polynomial, making explicit the page's "(whose size is
polynomial in `n` and `m`, by the running time)". Queries naming `n`-bit strings are answered
by `B`, and simultaneity is the single list: one successful run covers every heavy `x`.
The bound `1 ≤ m`, so `ε = 1 / m` is positive, is the source's `ε > 0`.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge
University Press, 2008, Theorem 7.8.

Source: O. Goldreich and L. A. Levin, "A Hard-Core Predicate for All One-Way Functions",
Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC), 1989. -/
public theorem_wanted goldreich_levin_oracle_list_decoding :
    ∃ t p q s : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → List Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ (ntape mtape : List Bool), 1 ≤ mtape.length →
      ∀ B : (Fin ntape.length → Bool) → Bool,
        (∀ coins : Fin (t.eval (ntape.length + mtape.length)) → Bool,
          (glList nextQ final B ntape mtape (q.eval (ntape.length + mtape.length))
            (p.eval (ntape.length + mtape.length)) (List.ofFn coins)).length ≤
            s.eval (ntape.length + mtape.length)) ∧
        2 * Set.ncard {coins : Fin (t.eval (ntape.length + mtape.length)) → Bool |
          ∀ x : Fin ntape.length → Bool, isHeavy B mtape.length x →
            x ∈ glList nextQ final B ntape mtape (q.eval (ntape.length + mtape.length))
              (p.eval (ntape.length + mtape.length)) (List.ofFn coins)} ≥
          2 ^ (t.eval (ntape.length + mtape.length))

end Cslib.GoldreichLevinOracleListDecodingWanted
