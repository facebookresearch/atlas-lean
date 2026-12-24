/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Karp-Luby: FPRAS for DNF counting

Source:
R. M. Karp and M. Luby, "Monte-Carlo algorithms for enumeration and reliability problems",
Proceedings of the Twenty-Fourth Annual Symposium on Foundations of Computer Science (FOCS
1983), 56-64.
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
import CSLibExt.Complexity.KeyTheorems.KarpLuby.Probability
import CSLibExt.Complexity.KeyTheorems.KarpLuby.PolyTime
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt.ComplexityTheory

/-!
# Karp-Luby: FPRAS for DNF counting

Counting the satisfying assignments of a DNF formula admits a fully polynomial randomized
approximation scheme (FPRAS): a single polynomial-time estimator `Est` takes the instance,
a random string, and the precision parameter in unary (a bitstring `prec` of length `n`,
so `|prec| = n`), and outputs an estimate within a multiplicative `(1 ± 1/n)` factor of
the true count with probability at least `2/3`. The number of random bits and the
estimator's running time are polynomial in `|x| + n` (the precision is unary, so
polynomial time in the input length is polynomial in `|x| + n`); a separate hard-coded
estimator per precision would be nonuniform and would not be an FPRAS. The DNF formula is
a list of terms, each a list of literals `(variable, polarity)`; inputs decode to
`(unary variable count, formula)` with all variables below the count. The variable count
is unary (a bitstring of length `m`): with a binary-encoded count, the formula `[[]]` on `m`
variables has input length `O(log m)` but `N = 2 ^ m` satisfying assignments, and at the fixed
precision `n = 2` every successful estimate is at least `N / 2 = 2 ^ (m - 1)` for `m ≥ 1`, so
it has binary output length `Ω(m)`, which no polynomial-time estimator could emit.

The estimator is a stratified form of the coverage estimator of Karp and Luby (`estimator`),
with a power of two $T \ge 4 M n^2$ of draws per term for $M$ terms; it reads at most
$32 \ell^5$ random bits for $\ell = |x| + n$.
-/

/-- **Number of satisfying assignments of an encoded DNF formula.** For a bitstring $x$: if $x$
decodes, under the canonical bitstring encoding, to a pair $(u, \varphi)$ of a bitstring $u$ of
length $m$ and a DNF formula $\varphi$ all of whose literals have variables less than $m$, the
value at $x$ is the number of assignments of booleans to the variables $0, \dots, m - 1$ that
satisfy $\varphi$; otherwise the value is $0$. -/
noncomputable def dnfCountOf (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × List (List (ℕ × Bool))) x with
  | some (u, φ) =>
    if ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length then
      Set.ncard {a : Fin u.length → Bool |
        dnfSat (fun v => if h : v < u.length then a ⟨v, h⟩ else false) φ}
    else 0
  | none => 0

private theorem varsBelow_iff (m : ℕ) (φ : List (List (ℕ × Bool))) :
    varsBelow m φ = true ↔ ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < m := by
  simp [varsBelow]

private theorem two_pow_size_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ n.size ≤ 2 * n := by
  have h : ¬ n.size ≤ n.size - 1 := by
    have : 0 < n.size := Nat.size_pos.mpr hn
    omega
  have h2 : 2 ^ (n.size - 1) ≤ n := by
    by_contra hc
    exact h (Nat.size_le.mpr (by omega))
  have h3 : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    rw [← pow_succ']
    congr 1
    have : 0 < n.size := Nat.size_pos.mpr hn
    omega
  omega

-- The random bits the estimator reads for `M` terms over `m` variables at precision `n` are at
-- most `32 ℓ^5` when `M, m, n ≤ ℓ`.
private theorem randomBits_le (M m n L : ℕ) (hM : M ≤ L) (hm : m ≤ L) (hn : n ≤ L) (hn1 : 1 ≤ n) :
    M * 2 ^ sampleExp M n * m ≤ 32 * L ^ 5 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp
  have hpow : 2 ^ sampleExp M n = 4 * (2 ^ n.size) ^ 2 * 2 ^ M.size := by
    simp only [sampleExp]
    ring
  have hN := two_pow_size_le hn1
  have hMs := two_pow_size_le hM0
  have hT : 2 ^ sampleExp M n ≤ 32 * n ^ 2 * M := by
    rw [hpow]
    calc 4 * (2 ^ n.size) ^ 2 * 2 ^ M.size ≤ 4 * (2 * n) ^ 2 * (2 * M) := by gcongr
      _ = 32 * n ^ 2 * M := by ring
  calc M * 2 ^ sampleExp M n * m ≤ M * (32 * n ^ 2 * M) * m := by gcongr
    _ ≤ L * (32 * L ^ 2 * L) * L := by gcongr
    _ = 32 * L ^ 5 := by ring

/-- **Karp-Luby: FPRAS for DNF counting.** For a bitstring $x$, let $N(x)$ be the number of
satisfying assignments of the DNF formula encoded by $x$: if $x$ decodes, under the canonical
bitstring encoding, to a pair $(u, \varphi)$ of a bitstring $u$ of length $m$ and a DNF formula
$\varphi$ whose variables are all less than $m$, then $N(x)$ is the number of assignments of
booleans to the variables $0, \dots, m - 1$ that satisfy $\varphi$, and otherwise $N(x) = 0$.
There are a polynomial $p$ with natural-number coefficients and a polynomial-time computable
function $E$ from triples of bitstrings to natural numbers such that for all bitstrings $x$ and
$w$ with $n = |w| \ge 1$ (the precision, given in unary), at least two thirds of the bitstrings
$r$ of length $p(|x| + n)$ satisfy $|E(x, r, w) - N(x)| \le N(x) / n$.

Source: R. M. Karp and M. Luby, "Monte-Carlo
algorithms for enumeration and reliability problems", Proceedings of the Twenty-Fourth
Annual Symposium on Foundations of Computer Science (FOCS 1983), 56-64. -/
public theorem karp_luby_dnf_counting :
    ∃ p : Polynomial ℕ, ∃ Est : List Bool × List Bool × List Bool → ℕ,
      IsPolyTime Est ∧ ∀ (x : List Bool) (prec : List Bool), 1 ≤ prec.length →
        3 * Set.ncard {r : Fin (p.eval (x.length + prec.length)) → Bool |
          |(Est (x, List.ofFn r, prec) : ℚ) - (dnfCountOf x : ℚ)| ≤
            (dnfCountOf x : ℚ) / (prec.length : ℚ)} ≥
          2 * 2 ^ (p.eval (x.length + prec.length)) := by
  refine ⟨Polynomial.C 32 * Polynomial.X ^ 5, estimator, isPolyTime_estimator, ?_⟩
  intro x prec hprec
  have hP : (Polynomial.C 32 * Polynomial.X ^ 5 : Polynomial ℕ).eval
      (x.length + prec.length) = 32 * (x.length + prec.length) ^ 5 := by simp
  -- On an instance whose count and estimate are both zero, every random string is good.
  have hall : ∀ P : ℕ, (∀ r : List Bool, estimator (x, r, prec) = 0) → dnfCountOf x = 0 →
      3 * Set.ncard {r : Fin P → Bool |
        |(estimator (x, List.ofFn r, prec) : ℚ) - (dnfCountOf x : ℚ)| ≤
          (dnfCountOf x : ℚ) / (prec.length : ℚ)} ≥ 2 * 2 ^ P := by
    intro P he hd
    have hset : {r : Fin P → Bool |
        |(estimator (x, List.ofFn r, prec) : ℚ) - (dnfCountOf x : ℚ)| ≤
          (dnfCountOf x : ℚ) / (prec.length : ℚ)} = Set.univ := by
      ext r
      simp [he, hd]
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    omega
  rcases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × List (List (ℕ × Bool))) x with _ | ⟨u, φ⟩
  · apply hall
    · intro r
      simp [estimator, hx]
    · simp [dnfCountOf, hx]
  · by_cases hv : varsBelow u.length φ = true
    · have hcount : dnfCountOf x = satCount u.length φ := by
        simp only [dnfCountOf, hx, satCount]
        exact ite_eq_left_of_eq_true _ _ (eq_true ((varsBelow_iff _ _).mp hv))
      have hest : ∀ r, estimator (x, r, prec) = estimate u.length φ prec.length r := by
        intro r
        simp [estimator, hx, hv]
      simp only [hcount, hest]
      apply estimate_good_ncard u.length φ hv prec.length hprec
      rw [hP]
      apply randomBits_le
      · have := Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
        omega
      · have := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
        omega
      · omega
      · exact hprec
    · apply hall
      · intro r
        simp [estimator, hx, hv]
      · have hv' : ¬ ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length :=
          fun h => hv ((varsBelow_iff _ _).mpr h)
        simp only [dnfCountOf, hx, hv', ↓reduceIte]

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
