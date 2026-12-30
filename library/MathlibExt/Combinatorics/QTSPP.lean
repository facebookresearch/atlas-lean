/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The q-TSPP theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the definitions `Cell` to `generatingPolynomial` and the statement of
`q_tspp` below are taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.QTSPP` (manifest `manifests/problems/q_tspp.toml`,
rev 1, submitter Timothy Y. Chow, status draft), which is distributed under
the Apache License, Version 2.0. lean-eval ships no `NOTICE` file. Changes
made: narrow imports, the `MathlibExt.Combinatorics.QTSPPWanted` namespace
and the docstring of `q_tspp`. Mathematical statements are unchanged. The
proof is not part of lean-eval.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The q-TSPP theorem

The orbit-counting generating polynomial of the totally symmetric plane partitions in the box
`{0, …, n - 1} ^ 3`, multiplied by the product of the `1 - q ^ (i + j + k + 1)` over the sorted
triples of the box, is the product of the `1 - q ^ (i + j + k + 2)`.

## Main definitions

* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.Cell`: triples of natural numbers.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.box`: the box of size `n`.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.IsTotallySymmetric`: invariance of a finite set of
  cells under the permutations of the coordinates.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.IsTSPP`: totally symmetric plane partitions.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.tspps`: the totally symmetric plane partitions in
  the box of size `n`.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.sortedTriples`: the cells `(i, j, k)` of the box with
  `i ≤ j ≤ k`.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.orbitCount`: the number of sorted cells of a set.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.coordinateSum`: the sum of the three coordinates.
* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.generatingPolynomial`: the generating polynomial by
  number of orbits.

## Main results

* `MathlibExt.Combinatorics.QTSPPWanted.QTSPP.q_tspp`: the q-TSPP theorem.

## Proof

Layers of a partition turn the generating polynomial into the value of a linear functional on an
ordered product `(1 + v_1) ⋯ (1 + v_n)` in an exterior algebra. That functional comes from an
alternating form, so a vector in the kernel of the associated skew-symmetric matrix of level `n`
gives the ratio of the values for `n + 1` and `n - 1`. The construction uses an auxiliary vector
`y` given by a second-order recurrence and a vector `c` given by a first-order recurrence with
source `y`. Telescoping sums with rational certificates show that `c` satisfies the same
second-order relations as a normalized kernel vector, and these relations have a unique solution
on positive indices `j ≥ 1` with the given two top entries, because a square matrix over `ℤ[X]`
is invertible at `X = 0`. The ratios agree with those
of the products, by a ladder relation between the vectors `y` of consecutive levels.

## Reference

Christoph Koutschan, Manuel Kauers, and Doron Zeilberger, *Proof of George Andrews's and David
Robbins's q-TSPP conjecture*, Proc. Natl. Acad. Sci. USA 108 (2011), no. 6, 2196–2199, Theorem 1.
DOI: 10.1073/pnas.1019186108.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QTSPPWanted

open scoped BigOperators

namespace QTSPP

noncomputable section

/- A Cell is a 3-tuple of nonnegative integers -/
abbrev Cell := ℕ × ℕ × ℕ

/- Cells are partially ordered via the product order -/
theorem cell_le_iff (a b : Cell) :
    a ≤ b ↔
      a.1 ≤ b.1 ∧
      a.2.1 ≤ b.2.1 ∧
      a.2.2 ≤ b.2.2 := by
  rfl

/- A box of size n is the set {0,1,...,n-1}^3-/
def box (n : ℕ) : Finset Cell :=
  (Finset.range n).product
    ((Finset.range n).product (Finset.range n))

/- A finite set of Cells is totally symmetric if
   it is invariant under the natural action of S_3 -/
def IsTotallySymmetric (π : Finset Cell) : Prop :=
  ∀ i j k : ℕ, (i, j, k) ∈ π →
    (i, k, j) ∈ π ∧
    (j, i, k) ∈ π ∧
    (j, k, i) ∈ π ∧
    (k, i, j) ∈ π ∧
    (k, j, i) ∈ π

/- A totally symmetric plane partition (TSPP) is
   a finite set of Cells that is an order ideal
   (in the natural partial order on Cells) and is
   also totally symmetric. Mathlib's "IsLowerSet"
   already captures the notion of an order ideal.-/
def IsTSPP (π : Finset Cell) : Prop :=
  IsLowerSet (π : Set Cell) ∧ IsTotallySymmetric π

/- tspps is the set of all TSPPs inside a box of size n,
   including the empty TSPP -/
def tspps (n : ℕ) : Finset (Finset Cell) := by
  classical
  exact (box n).powerset.filter IsTSPP

/- sortedTriples n is the set of all Cells (i, j, k)
   in the box of size n such that i ≤ j ≤ k -/
def sortedTriples (n : ℕ) : Finset Cell :=
  (box n).filter (fun c => c.1 ≤ c.2.1 ∧ c.2.1 ≤ c.2.2)

/- The q-TSPP theorem enumerates TSPPs by
   the number of orbits; this is equivalent
   to the number of cells whose coordinates
   are in weakly increasing order -/
def orbitCount (π : Finset Cell) : ℕ :=
  (π.filter (fun c => c.1 ≤ c.2.1 ∧ c.2.1 ≤ c.2.2)).card

/- The coordinateSum of a Cell (i,j,k) is i+j+k -/
def coordinateSum (c : Cell) : ℕ :=
  c.1 + c.2.1 + c.2.2

local notation "q" => (Polynomial.X : Polynomial ℤ)

/- The left-hand side of the q-TSPP theorem is
   the generating polynomial for TSPPs by orbitCount -/
def generatingPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ π ∈ tspps n, q ^ (orbitCount π)

end

section Aux

/-! ### Definitions used in the proof -/

variable {K : Type*} [Field K]

/-- Path weights `q ^ (s + e (e - 1) / 2) [s - 1, e - 1]_q`, zero unless `1 ≤ e ≤ s`. -/
private def hh (q : K) : ℕ → ℕ → K
  | 0, _ => 0
  | 1, e => if e = 1 then q else 0
  | _ + 2, 0 => 0
  | s + 2, e + 1 => q ^ (e + 1) * (hh q (s + 1) (e + 1) + hh q (s + 1) e)

/-- Sign of the order relation of two natural numbers. -/
private def sg (K : Type*) [Field K] (i j : ℕ) : K := if i < j then 1 else if j < i then -1 else 0

/-- Row sums of `hh`. -/
private def sig (q : K) (s : ℕ) : K := ∑ e ∈ Finset.range (s + 1), hh q s e

/-- The alternating form on the rows of `hh`. -/
private def KK (q : K) (s t : ℕ) : K :=
  ∑ e ∈ Finset.range (s + 1), ∑ f ∈ Finset.range (t + 1), sg K e f * hh q s e * hh q t f

/-- The skew-symmetric matrix whose Pfaffians count the partitions. -/
private def Gm (q : K) (s t : ℕ) : K :=
  if s = 0 then (if t = 0 then 0 else (-1) ^ (t + 1) + sig q t)
  else if t = 0 then -((-1) ^ (s + 1) + sig q s)
  else (-1) ^ (s + t + 1) * sg K s t + KK q s t + (-1) ^ (s + 1) * sig q t
    - (-1) ^ (t + 1) * sig q s

/-- `kap q T s = q ^ s T ∏_{i=1}^{s-1} (1 - q ^ i T) / (1 - q ^ i)`, zero at `s = 0`. -/
private def kap (q T : K) : ℕ → K
  | 0 => 0
  | 1 => q * T
  | s + 2 => kap q T (s + 1) * (q * (1 - q ^ (s + 1) * T) / (1 - q ^ (s + 1)))

/-- `ro q t = q ^ (t + 1) + q + 1`. -/
private def ro (q : K) (t : ℕ) : K := q ^ (t + 1) + q + 1

/-- The local part of the second-order relation. -/
private def loc (q : K) (v : ℕ → K) (t : ℕ) : K :=
  ro q (t + 1) * (ro q t - 1) * (v t - v (t + 1)) - ro q t * (v (t + 1) - v (t + 2))

/-- The transform of `v` (supported on `[0, N]`) against `kap`. -/
private def SS (q : K) (v : ℕ → K) (N : ℕ) (T : K) : K := ∑ s ∈ Finset.range
    (N + 1), v s * kap q T s

/-- The nonlocal part of the second-order relation. -/
private def UU (q : K) (v : ℕ → K) (N t : ℕ) : K :=
  q * q ^ t * (ro q (t + 1) * SS q v N (q ^ t) + q * ro q t * SS q v N (q ^ (t + 1)))

/-- `lm q n = q ^ (-n) + q ^ (n + 1)`. -/
private def lm (q : K) (n : ℕ) : K := (q ^ n)⁻¹ + q * q ^ n

/-- Leading coefficient polynomial of the recurrence of `y`. -/
private def PP (q : K) (n : ℕ) (X : K) : K := X ^ 2 - lm q n * X + q

/-- Middle coefficient polynomial of the recurrence of `y`. -/
private def mi (q : K) (n : ℕ) (X : K) : K := lm q n * X ^ 2 / q - 2 * lm q n * X + q + q ^ 2

/-- The norms of the vectors `y`. -/
private def EE (q : K) : ℕ → K
  | 0 => 1
  | n + 1 => EE q n *
      ((1 - (q ^ (n + 1)) ^ 3) * (1 - q * (q ^ (n + 1)) ^ 3) * (1 - (q ^ (n + 1)) ^ 3 / q) /
        ((1 - (q ^ (n + 1)) ^ 2 / q) * (1 - (q ^ (n + 1)) ^ 2) * (1 - q * (q ^ (n + 1)) ^ 2) *
          (1 + q ^ (n + 1))))

/-- The formal `q`-ratio of the generating polynomials for `n + 1` and `n - 1`. -/
private def RR (q : K) (n : ℕ) : K :=
  (q ^ n + 1) * (q ^ 2 * (q ^ n) ^ 3 - 1) / (q * (q ^ n) ^ 3 - 1) * EE q n

/-- The next-to-top coefficient of the kernel vector. -/
private def ct (q : K) (n : ℕ) : K :=
  -(q * ((q ^ n) ^ 2 - q ^ n - q + 1)) / ((q - 1) * (q + q ^ n))

/-- The generators of the exterior algebra attached to the rows of `hh`. -/
private noncomputable def vv (q : K) (s : ℕ) : ℕ →₀ K :=
  ∑ e ∈ Finset.range (s + 1), Finsupp.single e (hh q s e)

/-- The ordered product `(1 + v_1) (1 + v_2) ⋯ (1 + v_n)`. -/
private noncomputable def aw (q : K) (n : ℕ) : ExteriorAlgebra K (ℕ →₀ K) :=
  ((List.range n).map fun s => 1 + ExteriorAlgebra.ι K (vv q (s + 1))).prod

/-- Normalization of a functional: every ordered basis monomial has value one. -/
private def Normal (Φ : ExteriorAlgebra K (ℕ →₀ K) →ₗ[K] K) : Prop :=
  ∀ l : List ℕ, l.Pairwise (· < ·) →
    Φ ((l.map fun e => ExteriorAlgebra.ι K (Finsupp.single e (1 : K))).prod) = 1

end Aux

section Combinatorial

/-! ### The generating polynomial as a value of a functional on an exterior algebra -/

open Finset

variable {K : Type*} [Field K]

/-! ### The exterior algebra side -/

/-- The generator attached to a basis vector. -/
private noncomputable def pA_x (K : Type*) [Field K] (e : ℕ) : ExteriorAlgebra K (ℕ →₀ K) :=
  ExteriorAlgebra.ι K (Finsupp.single e (1 : K))

private theorem pA_x_sq (e : ℕ) : pA_x K e * pA_x K e = 0 := ExteriorAlgebra.ι_sq_zero _

/-- The linear map sending each row of `hh` to the next one. -/
private noncomputable def pA_M (q : K) : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.linearCombination K fun e =>
    Finsupp.single e (q ^ e) + Finsupp.single (e + 1) (q ^ (e + 1))

private theorem pA_M_single (q : K) (e : ℕ) (a : K) :
    pA_M q (Finsupp.single e a) =
      Finsupp.single e (a * q ^ e) + Finsupp.single (e + 1) (a * q ^ (e + 1)) := by
  simp [pA_M, Finsupp.linearCombination_single, smul_add]

private theorem pA_hh_zero (q : K) (s : ℕ) : hh q s 0 = 0 := by
  rcases s with _ | _ | s <;> simp [hh]

private theorem pA_hh_big (q : K) (s e : ℕ) (h : s < e) : hh q s e = 0 := by
  induction s generalizing e with
  | zero => simp [hh]
  | succ s ih =>
    rcases s with _ | s
    · have : e ≠ 1 := by omega
      simp [hh, this]
    · obtain ⟨e, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
      simp [hh, ih (e + 1) (by omega), ih e (by omega)]

private theorem pA_vv_succ (q : K) (s : ℕ) : vv q (s + 2) = pA_M q (vv q (s + 1)) := by
  have h1 : pA_M q (vv q (s + 1)) =
      ∑ e ∈ range (s + 2), Finsupp.single e (hh q (s + 1) e * q ^ e) +
        ∑ e ∈ range (s + 2), Finsupp.single (e + 1) (hh q (s + 1) e * q ^ (e + 1)) := by
    simp only [vv, map_sum, pA_M_single, sum_add_distrib]
  have h2 : ∑ e ∈ range (s + 2), Finsupp.single e (hh q (s + 1) e * q ^ e) =
      ∑ e ∈ range (s + 2), Finsupp.single (e + 1) (hh q (s + 1) (e + 1) * q ^ (e + 1)) := by
    have h3 := sum_range_succ (fun e => Finsupp.single e (hh q (s + 1) e * q ^ e)) (s + 2)
    have h4 := sum_range_succ' (fun e => Finsupp.single e (hh q (s + 1) e * q ^ e)) (s + 2)
    rw [h3] at h4
    simpa [pA_hh_big q (s + 1) (s + 2) (by omega), pA_hh_zero] using h4
  rw [h1, h2, vv, sum_range_succ', ← sum_add_distrib]
  simp only [hh, Finsupp.single_zero, add_zero, ← Finsupp.single_add]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  ring

private theorem pA_vv_one (q : K) : ExteriorAlgebra.ι K (vv q 1) = q • pA_x K 1 := by
  simp [vv, sum_range_succ, hh, pA_x, ← map_smul]

private theorem pA_aw_succ (q : K) (n : ℕ) :
    aw q (n + 1) = (1 + q • pA_x K 1) * ExteriorAlgebra.map (pA_M q) (aw q n) := by
  rw [aw, aw, List.range_succ_eq_map, List.map_cons, List.prod_cons, map_list_prod, zero_add,
    pA_vv_one, List.map_map, List.map_map]
  congr 3
  funext s
  simp [pA_vv_succ]

/-- The set `C` of carries is compatible with the occupation pattern `b` below `k`. -/
private def pA_adm (b : ℕ → Prop) (k : ℕ) (C : Finset ℕ) : Prop :=
  ∀ e < k, (e + 1 ∈ C → b e) ∧ (e ∈ C → b e → e + 1 ∈ C)

/-- Occupation of a position after the move described by the carries `C`. -/
private def pA_bit (b : ℕ → Prop) (C : Finset ℕ) (e : ℕ) : Prop := e ∈ C ∨ (b e ∧ e + 1 ∉ C)

open scoped Classical in
/-- The ordered monomial of an occupation pattern. -/
private noncomputable def pA_mon (K : Type*) [Field K] (b : ℕ → Prop) (n : ℕ) :
    ExteriorAlgebra K (ℕ →₀ K) :=
  ((List.range n).map fun e => if b e then pA_x K (e + 1) else 1).prod

private theorem pA_mon_succ (b : ℕ → Prop) (n : ℕ) [Decidable (b n)] :
    pA_mon K b (n + 1) = pA_mon K b n * if b n then pA_x K (n + 1) else 1 := by
  simp only [pA_mon, List.range_succ, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr

private theorem pA_mon_congr {b b' : ℕ → Prop} {n : ℕ} (h : ∀ e < n, (b e ↔ b' e)) :
    pA_mon K b n = pA_mon K b' n := by
  classical
  induction n with
  | zero => simp [pA_mon]
  | succ n ih =>
    rw [pA_mon_succ, pA_mon_succ, ih fun e he => h e (by omega)]
    simp [h n (by omega)]

open scoped Classical in
private theorem pA_expand (q : K) (b : ℕ → Prop) (k : ℕ) :
    (1 + q • pA_x K 1) * ExteriorAlgebra.map (pA_M q) (pA_mon K b k) =
      ∑ C ∈ (range (k + 1)).powerset, if pA_adm b k C then
        q ^ (C.card + ∑ e ∈ range k, if b e then e + 1 else 0) •
          (pA_mon K (pA_bit b C) k * if k ∈ C then pA_x K (k + 1) else 1) else 0 := by
  induction k with
  | zero =>
    rw [range_add_one, sum_powerset_insert (by simp)]
    simp [pA_mon, pA_adm]
  | succ k ih =>
    rw [pA_mon_succ, map_mul, ← mul_assoc, ih, sum_mul, range_add_one (n := k + 1),
      sum_powerset_insert (by simp), ← sum_add_distrib]
    refine sum_congr rfl fun C hC => ?_
    have hk1 : k + 1 ∉ C := fun h => by
      have := mem_powerset.1 hC h
      simp at this
    have hcard : (insert (k + 1) C).card = C.card + 1 := card_insert_of_notMem hk1
    have hA : pA_adm b (k + 1) C ↔ pA_adm b k C ∧ ¬(k ∈ C ∧ b k) := by
      constructor
      · intro h
        exact ⟨fun e he => h e (by omega), fun h' => hk1 ((h k (by omega)).2 h'.1 h'.2)⟩
      · rintro ⟨h, h'⟩ e he
        rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        · exact h e he
        · exact ⟨fun h1 => absurd h1 hk1, fun h1 h2 => absurd ⟨h1, h2⟩ h'⟩
    have hB : pA_adm b (k + 1) (insert (k + 1) C) ↔ pA_adm b k C ∧ b k := by
      constructor
      · intro h
        refine ⟨fun e he => ?_, (h k (by omega)).1 (by simp)⟩
        have := h e (by omega)
        have h1 : e ≠ k := by omega
        have h2 : e ≠ k + 1 := by omega
        simpa [h1, h2] using this
      · rintro ⟨h, h'⟩ e he
        rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
        · have := h e he
          have h1 : e ≠ k := by omega
          have h2 : e ≠ k + 1 := by omega
          simpa [h1, h2] using this
        · exact ⟨fun _ => h', fun _ _ => by simp⟩
    have hM : pA_mon K (pA_bit b (insert (k + 1) C)) k = pA_mon K (pA_bit b C) k :=
      pA_mon_congr fun e he => by
        have h1 : e ≠ k := by omega
        have h2 : e ≠ k + 1 := by omega
        simp [pA_bit, h1, h2]
    have hx : ExteriorAlgebra.map (pA_M q) (pA_x K (k + 1)) =
        q ^ (k + 1) • pA_x K (k + 1) + q ^ (k + 2) • pA_x K (k + 2) := by
      simp [pA_x, pA_M_single, ← map_smul]
    have hsq := pA_x_sq (K := K) (k + 1)
    have hkk : k ≠ k + 1 := by omega
    rw [pA_mon_succ, pA_mon_succ, hM, hcard, sum_range_succ]
    simp only [hA, hB]
    by_cases hadm : pA_adm b k C
    · by_cases hb : b k <;> by_cases hc : k ∈ C
      · simp only [hadm, hb, hc, hk1, pA_bit, hx, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc,
          hsq, ite_true, ite_false, true_and, true_or, not_true, and_true, mem_insert, or_true,
          mul_zero, smul_zero, zero_add, smul_smul, ← pow_add]
        congr 2
        ring
      · simp only [hadm, hb, hc, hk1, hkk, pA_bit, hx, mul_add, mul_smul_comm, smul_mul_assoc,
          ite_true, ite_false, or_self, not_true, and_true, mem_insert, or_true,
          and_false, not_false_iff, mul_one, true_or, smul_smul, ← pow_add]
        congr 3 <;> ring
      · simp [hadm, hb, hc, hk1, pA_bit]
      · simp [hadm, hb, hc, hk1, pA_bit]
    · simp [hadm]

private theorem pA_mon_normal (Φ : ExteriorAlgebra K (ℕ →₀ K) →ₗ[K] K) (hΦ : Normal Φ)
    (b : ℕ → Prop)
    (n : ℕ) : Φ (pA_mon K b n) = 1 := by
  classical
  have key : ∃ l : List ℕ, l.Pairwise (· < ·) ∧ (∀ a ∈ l, a ≤ n) ∧
      pA_mon K b n = (l.map fun e => ExteriorAlgebra.ι K (Finsupp.single e (1 : K))).prod := by
    induction n with
    | zero => exact ⟨[], by simp, by simp, by simp [pA_mon]⟩
    | succ n ih =>
      obtain ⟨l, h1, h2, h3⟩ := ih
      rw [pA_mon_succ, h3]
      by_cases hb : b n
      · refine ⟨l ++ [n + 1], ?_, ?_, by simp [hb, pA_x]⟩
        · rw [List.pairwise_append]
          refine ⟨h1, by simp, fun a ha c hc => ?_⟩
          have := h2 a ha
          have : c = n + 1 := by simpa using hc
          omega
        · intro a ha
          rcases List.mem_append.1 ha with h | h
          · have := h2 a h
            omega
          · have : a = n + 1 := by simpa using h
            omega
      · exact ⟨l, h1, fun a ha => (h2 a ha).trans (by omega), by simp [hb]⟩
  obtain ⟨l, h1, -, h3⟩ := key
  rw [h3]
  exact hΦ l h1

/-! ### The combinatorial side

A symmetric lower set is recorded by the triples `(i, e, m)` for which `(i, i + e, i + e + m)`
belongs to it. -/

/-- The closure conditions on the triples `(i, e, m)`. -/
private def pA_cl (n : ℕ) (S : Finset Cell) : Prop :=
  (∀ i e m, (i, e, m) ∈ S → i + e + m < n) ∧
  (∀ i e m, (i + 1, e, m) ∈ S → (i, e + 1, m) ∈ S) ∧
  (∀ i e m, (i, e + 1, m) ∈ S → (i, e, m + 1) ∈ S) ∧
  ∀ i e m, (i, e, m + 1) ∈ S → (i, e, m) ∈ S

private theorem pA_mem_box (n i e m : ℕ) : (i, e, m) ∈ box n ↔ i < n ∧ e < n ∧ m < n := by
  change (i, e, m) ∈ range n ×ˢ (range n ×ˢ range n) ↔ _
  simp

open scoped Classical in
/-- The closed sets of triples in the simplex `i + e + m < n`. -/
private noncomputable def pA_E (n : ℕ) : Finset (Finset Cell) := (box n).powerset.filter (pA_cl n)

private theorem pA_mem_E (n : ℕ) (S : Finset Cell) : S ∈ pA_E n ↔ pA_cl n S := by
  classical
  rw [pA_E, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro h ⟨i, e, m⟩ hc
  have := h.1 i e m hc
  rw [pA_mem_box]
  omega

/-- The length of the row `e` in the bottom layer. -/
private def pA_N (S : Finset Cell) (e : ℕ) : ℕ := (S.filter fun c => c.2.1 = e ∧ c.2.2 = 0).card

private theorem pA_down {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {i e m : ℕ}
    (hi : (i + 1, e, m) ∈ S) :
    (i, e, m) ∈ S := h.2.2.2 _ _ _ (h.2.2.1 _ _ _ (h.2.1 _ _ _ hi))

private theorem pA_N_eq {S : Finset Cell} {e k : ℕ} (h : ∀ i, (i, e, 0) ∈ S ↔ i < k)
    : pA_N S e = k := by
  have : (S.filter fun c => c.2.1 = e ∧ c.2.2 = 0) = (range k).image fun i => (i, e, 0) := by
    ext ⟨i, e', m⟩
    simp only [mem_filter, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl, rfl⟩
      exact ⟨i, (h i).1 h1, rfl, rfl, rfl⟩
    · rintro ⟨j, h1, rfl, rfl, rfl⟩
      exact ⟨(h j).2 h1, rfl, rfl⟩
  rw [pA_N, this, card_image_of_injective _ fun a b hab => by simpa using hab, card_range]

private theorem pA_row {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (i e : ℕ) :
    (i, e, 0) ∈ S ↔ i < pA_N S e := by
  classical
  have hex : ∃ k, (k, e, 0) ∉ S := ⟨n, fun hn => by
    have := h.1 _ _ _ hn
    omega⟩
  have key : ∀ i, (i, e, 0) ∈ S ↔ i < Nat.find hex := by
    intro i
    rw [Nat.lt_find_iff]
    constructor
    · intro hi m hm
      rw [not_not]
      induction i with
      | zero =>
        obtain rfl : m = 0 := by omega
        exact hi
      | succ i ih =>
        rcases Nat.le_succ_iff.1 hm with hm | rfl
        · exact ih (pA_down h hi) hm
        · exact hi
    · intro hi
      simpa using hi i le_rfl
  rw [pA_N_eq key]
  exact key i

private theorem pA_N_anti {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (e : ℕ) :
    pA_N S (e + 1) ≤ pA_N S e := by
  by_contra hlt
  have h1 := (pA_row h _ _).2 (not_le.1 hlt)
  have := (pA_row h _ _).1 (h.2.2.2 _ _ _ (h.2.2.1 _ _ _ h1))
  omega

private theorem pA_N_step {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (e : ℕ) :
    pA_N S e ≤ pA_N S (e + 1) + 1 := by
  by_contra hlt
  have h1 := (pA_row h (pA_N S (e + 1) + 1) e).2 (not_le.1 hlt)
  have := (pA_row h _ _).1 (h.2.1 _ _ _ h1)
  omega

private theorem pA_N_bound {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (e : ℕ) (hN : 0 < pA_N S e) :
    pA_N S e + e ≤ n := by
  have h1 := h.1 _ _ _ ((pA_row h (pA_N S e - 1) e).2 (by omega))
  omega

/-- The occupation pattern of the bottom layer. -/
private def pA_b (S : Finset Cell) (e : ℕ) : Prop := pA_N S (e + 1) < pA_N S e

open scoped Classical in
private theorem pA_abel {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (k : ℕ) :
    (∑ e ∈ range k, if pA_b S e then e + 1 else 0) + k * pA_N S k = ∑ e ∈ range k, pA_N S e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ← ih]
    have h1 := pA_N_anti h k
    have h2 := pA_N_step h k
    by_cases hb : pA_b S k
    · have : pA_N S k = pA_N S (k + 1) + 1 := by
        unfold pA_b at hb
        omega
      rw [this]
      simp only [hb, ite_true]
      ring
    · have : pA_N S k = pA_N S (k + 1) := by
        unfold pA_b at hb
        omega
      rw [this]
      simp only [hb, ite_false]
      ring

/-- The layers above the bottom one, moved down. -/
private def pA_sh (n : ℕ) (S : Finset Cell) : Finset Cell :=
  (box n).filter fun c => (c.1, c.2.1, c.2.2 + 1) ∈ S

private theorem pA_mem_sh {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) (i e m : ℕ) :
    (i, e, m) ∈ pA_sh n S ↔ (i, e, m + 1) ∈ S := by
  rw [pA_sh, mem_filter, pA_mem_box, and_iff_right_iff_imp]
  intro hc
  have : i + e + (m + 1) < n + 1 := h.1 _ _ _ hc
  omega

private theorem pA_cl_sh {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) : pA_cl n (pA_sh n S) := by
  simp only [pA_cl, pA_mem_sh h]
  refine ⟨fun i e m hc => ?_, fun i e m => h.2.1 _ _ _, fun i e m => h.2.2.1 _ _ _,
    fun i e m => h.2.2.2 _ _ _⟩
  have := h.1 _ _ _ hc
  omega

/-- The positions at which the bottom layer exceeds the next one. -/
private def pA_ca (n : ℕ) (S : Finset Cell) : Finset ℕ :=
  (range (n + 1)).filter fun e => pA_N (pA_sh n S) e < pA_N S e

private theorem pA_ca_sub (n : ℕ) (S : Finset Cell) : pA_ca n S ⊆ range (n + 1) := filter_subset _ _

/-- The closed set with prescribed upper layers and carries. -/
private def pA_bu (n : ℕ) (S : Finset Cell) (C : Finset ℕ) : Finset Cell :=
  (box (n + 1)).filter fun c =>
    if c.2.2 = 0 then c.1 < pA_N S c.2.1 + (if c.2.1 ∈ C then 1 else 0)
    else (c.1, c.2.1, c.2.2 - 1) ∈ S

private theorem pA_mem_bu_succ {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (C : Finset ℕ)
    (i e m : ℕ) :
    (i, e, m + 1) ∈ pA_bu n S C ↔ (i, e, m) ∈ S := by
  rw [pA_bu, mem_filter, pA_mem_box]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
    and_iff_right_iff_imp]
  intro hc
  have := h.1 _ _ _ hc
  omega

private theorem pA_mem_bu_zero {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (i e : ℕ) :
    (i, e, 0) ∈ pA_bu n S C ↔ i < pA_N S e + (if e ∈ C then 1 else 0) := by
  rw [pA_bu, mem_filter, pA_mem_box]
  simp only [ite_true, and_iff_right_iff_imp]
  intro hc
  have h1 := pA_N_bound h e
  by_cases he : e ∈ C
  · have h2 := mem_range.1 (hC he)
    simp only [he, ite_true] at hc
    omega
  · simp only [he, ite_false] at hc
    omega

private theorem pA_N_top {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {e : ℕ} (he : n ≤ e) :
    pA_N S e = 0 := by
  have := pA_N_bound h e
  omega

private theorem pA_cl_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (ha : pA_adm (pA_b S) n C) : pA_cl (n + 1) (pA_bu n S C) := by
  have hstep : ∀ e, (e + 1 ∈ C → pA_b S e) ∧ (e ∈ C → pA_b S e → e + 1 ∈ C) := by
    intro e
    rcases lt_or_ge e n with he | he
    · exact ha e he
    · refine ⟨fun h1 => ?_, fun _ h1 => ?_⟩
      · have := mem_range.1 (hC h1)
        omega
      · unfold pA_b at h1
        have := pA_N_top h he
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i e (_ | m) hc
    · rw [pA_mem_bu_zero h hC] at hc
      have h1 := pA_N_bound h e
      by_cases he : e ∈ C
      · have h2 := mem_range.1 (hC he)
        simp only [he, ite_true] at hc
        omega
      · simp only [he, ite_false] at hc
        omega
    · rw [pA_mem_bu_succ h] at hc
      have := h.1 _ _ _ hc
      omega
  · rintro i e (_ | m) hc
    · rw [pA_mem_bu_zero h hC] at hc ⊢
      have h1 := pA_N_step h e
      have h2 := (hstep e).2
      unfold pA_b at h2
      by_cases he : e ∈ C <;> by_cases he' : e + 1 ∈ C <;>
        simp only [he, he', ite_true, ite_false, true_implies, imp_false] at hc h2 ⊢ <;> omega
    · rw [pA_mem_bu_succ h] at hc ⊢
      exact h.2.1 _ _ _ hc
  · rintro i e (_ | m) hc
    · rw [pA_mem_bu_zero h hC] at hc
      rw [pA_mem_bu_succ h, pA_row h]
      have h1 := pA_N_anti h e
      have h2 := (hstep e).1
      unfold pA_b at h2
      by_cases he' : e + 1 ∈ C <;>
        simp only [he', ite_true, ite_false, true_implies] at hc h2 <;> omega
    · rw [pA_mem_bu_succ h] at hc ⊢
      exact h.2.2.1 _ _ _ hc
  · rintro i e (_ | m) hc
    · rw [pA_mem_bu_succ h, pA_row h] at hc
      rw [pA_mem_bu_zero h hC]
      omega
    · rw [pA_mem_bu_succ h] at hc ⊢
      exact h.2.2.2 _ _ _ hc

private theorem pA_N_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (e : ℕ) :
    pA_N (pA_bu n S C) e = pA_N S e + (if e ∈ C then 1 else 0) :=
  pA_N_eq fun i => pA_mem_bu_zero h hC i e

private theorem pA_sh_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (ha : pA_adm (pA_b S) n C) : pA_sh n (pA_bu n S C) = S := by
  ext ⟨i, e, m⟩
  rw [pA_mem_sh (pA_cl_bu h hC ha), pA_mem_bu_succ h]

private theorem pA_ca_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (ha : pA_adm (pA_b S) n C) : pA_ca n (pA_bu n S C) = C := by
  ext e
  rw [pA_ca, mem_filter, pA_sh_bu h hC ha, pA_N_bu h hC]
  by_cases he : e ∈ C
  · simpa [he] using hC he
  · simp [he]

private theorem pA_N_sh_le {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) (e : ℕ) :
    pA_N (pA_sh n S) e ≤ pA_N S e := by
  by_contra hlt
  have h1 := (pA_row (pA_cl_sh h) _ _).2 (not_le.1 hlt)
  rw [pA_mem_sh h] at h1
  have := (pA_row h _ _).1 (h.2.2.2 _ _ _ h1)
  omega

private theorem pA_N_le_sh {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) (e : ℕ) :
    pA_N S (e + 1) ≤ pA_N (pA_sh n S) e := by
  by_contra hlt
  have h1 := (pA_row h _ _).2 (not_le.1 hlt)
  have := (pA_row (pA_cl_sh h) _ _).1 ((pA_mem_sh h _ _ _).2 (h.2.2.1 _ _ _ h1))
  omega

private theorem pA_adm_ca {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) :
    pA_adm (pA_b (pA_sh n S)) n (pA_ca n S) := by
  intro e he
  have h1 := pA_N_sh_le h (e + 1)
  have h2 := pA_N_le_sh h e
  have h3 := pA_N_step h e
  simp only [pA_ca, mem_filter, mem_range, pA_b]
  constructor
  · rintro ⟨-, h4⟩
    omega
  · rintro ⟨-, h4⟩ h5
    omega

private theorem pA_N_ca {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) (e : ℕ) :
    pA_N S e = pA_N (pA_sh n S) e + (if e ∈ pA_ca n S then 1 else 0) := by
  have h1 := pA_N_sh_le h e
  have h2 := pA_N_le_sh h e
  have h3 := pA_N_step h e
  have h4 := pA_N_bound h e
  by_cases he : e ∈ pA_ca n S
  · simp only [he, ite_true]
    have := (mem_filter.1 he).2
    omega
  · simp only [he, ite_false]
    by_contra hne
    exact he (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)

private theorem pA_bu_ca {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) :
    pA_bu n (pA_sh n S) (pA_ca n S) = S := by
  ext ⟨i, e, m⟩
  rcases m with _ | m
  · rw [pA_mem_bu_zero (pA_cl_sh h) (pA_ca_sub _ _), ← pA_N_ca h, pA_row h]
  · rw [pA_mem_bu_succ (pA_cl_sh h), pA_mem_sh h]

private theorem pA_card {n : ℕ} {S : Finset Cell} (h : pA_cl (n + 1) S) :
    S.card = (pA_sh n S).card + ∑ e ∈ range (n + 1), pA_N S e := by
  have h1 : (S.filter fun c => ¬c.2.2 = 0).card = (pA_sh n S).card := by
    symm
    refine card_bij (fun c _ => (c.1, c.2.1, c.2.2 + 1)) ?_ ?_ ?_
    · rintro ⟨i, e, m⟩ hc
      exact mem_filter.2 ⟨(pA_mem_sh h _ _ _).1 hc, by simp⟩
    · rintro ⟨i, e, m⟩ _ ⟨i', e', m'⟩ _ hc
      simpa using hc
    · rintro ⟨i, e, m⟩ hc
      obtain ⟨hc, hm⟩ := mem_filter.1 hc
      rcases m with _ | m
      · simp at hm
      · exact ⟨(i, e, m), (pA_mem_sh h _ _ _).2 hc, rfl⟩
  have h2 : (S.filter fun c => c.2.2 = 0).card = ∑ e ∈ range (n + 1), pA_N S e := by
    rw [card_eq_sum_card_fiberwise (f := fun c => c.2.1) (t := range (n + 1))]
    · refine sum_congr rfl fun e _ => ?_
      rw [pA_N, filter_filter]
      congr 1
      refine filter_congr fun c _ => and_comm
    · rintro ⟨i, e, m⟩ hc
      have := h.1 _ _ _ (mem_filter.1 (mem_coe.1 hc)).1
      exact mem_coe.2 (mem_range.2 (show e < n + 1 by omega))
  rw [← card_filter_add_card_filter_not (s := S) fun c => c.2.2 = 0, h1, h2, add_comm]

open scoped Classical in
private theorem pA_card_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (ha : pA_adm (pA_b S) n C) :
    (pA_bu n S C).card =
      S.card + (C.card + ∑ e ∈ range n, if pA_b S e then e + 1 else 0) := by
  have h1 := pA_abel h n
  rw [pA_N_top h le_rfl, mul_zero, add_zero] at h1
  rw [pA_card (pA_cl_bu h hC ha), pA_sh_bu h hC ha, h1]
  simp only [pA_N_bu h hC]
  have h2 : (∑ e ∈ range (n + 1), if e ∈ C then 1 else 0) = C.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hC, Nat.cast_id]
  rw [sum_add_distrib, h2, sum_range_succ, pA_N_top h le_rfl, add_zero, add_comm C.card]

private theorem pA_mon_bu {n : ℕ} {S : Finset Cell} (h : pA_cl n S) {C : Finset ℕ}
    (hC : C ⊆ range (n + 1)) (ha : pA_adm (pA_b S) n C) [Decidable (n ∈ C)] :
    pA_mon K (pA_b (pA_bu n S C)) (n + 1) =
      pA_mon K (pA_bit (pA_b S) C) n * if n ∈ C then pA_x K (n + 1) else 1 := by
  classical
  rw [pA_mon_succ]
  congr 1
  · refine pA_mon_congr fun e he => ?_
    have h1 := pA_N_anti h e
    have h2 := pA_N_step h e
    obtain ⟨h3, h4⟩ := ha e he
    unfold pA_bit
    unfold pA_b at h3 h4 ⊢
    rw [pA_N_bu h hC, pA_N_bu h hC]
    by_cases he : e ∈ C <;> by_cases he' : e + 1 ∈ C <;>
      simp only [he, he', ite_true, ite_false, true_implies, imp_false, not_true, not_false_iff,
        and_false, and_true, or_false, false_or, true_or, iff_true, iff_false] at h3 h4 ⊢ <;> omega
  · have h1 : n + 1 ∉ C := fun hn => by
      have := mem_range.1 (hC hn)
      omega
    have h2 : pA_b (pA_bu n S C) n ↔ n ∈ C := by
      unfold pA_b
      rw [pA_N_bu h hC, pA_N_bu h hC, pA_N_top h le_rfl, pA_N_top h (Nat.le_succ n)]
      by_cases hn : n ∈ C <;> simp [hn, h1]
    simp [h2]

private theorem pA_aw (q : K) (n : ℕ) :
    aw q n = ∑ S ∈ pA_E n, q ^ S.card • pA_mon K (pA_b S) n := by
  classical
  induction n with
  | zero =>
    have : pA_E 0 = {∅} := by
      ext S
      rw [pA_mem_E, mem_singleton]
      constructor
      · intro h
        refine eq_empty_of_forall_notMem ?_
        rintro ⟨i, e, m⟩ hc
        exact absurd (h.1 _ _ _ hc) (by omega)
      · rintro rfl
        simp [pA_cl]
    simp [this, aw, pA_mon]
  | succ n ih =>
    rw [pA_aw_succ, ih, map_sum, mul_sum]
    simp only [map_smul, mul_smul_comm, pA_expand, smul_sum]
    rw [← sum_product',
      ← sum_filter_add_sum_filter_not _
        fun p : Finset Cell × Finset ℕ => pA_adm (pA_b p.1) n p.2,
      sum_eq_zero (s := filter (fun p : Finset Cell × Finset ℕ => ¬pA_adm (pA_b p.1) n p.2) _),
      add_zero]
    · refine sum_bij' (fun p _ => pA_bu n p.1 p.2) (fun S _ => (pA_sh n S, pA_ca n S))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S, C⟩ hp
        simp only [mem_filter, mem_product, pA_mem_E, mem_powerset] at hp
        exact (pA_mem_E _ _).2 (pA_cl_bu hp.1.1 hp.1.2 hp.2)
      · intro S hS
        rw [pA_mem_E] at hS
        simp only [mem_filter, mem_product, pA_mem_E, mem_powerset]
        exact ⟨⟨pA_cl_sh hS, filter_subset _ _⟩, pA_adm_ca hS⟩
      · rintro ⟨S, C⟩ hp
        simp only [mem_filter, mem_product, pA_mem_E, mem_powerset] at hp
        rw [pA_sh_bu hp.1.1 hp.1.2 hp.2, pA_ca_bu hp.1.1 hp.1.2 hp.2]
      · intro S hS
        exact pA_bu_ca ((pA_mem_E _ _).1 hS)
      · rintro ⟨S, C⟩ hp
        simp only [mem_filter, mem_product, pA_mem_E, mem_powerset] at hp
        rw [pA_card_bu hp.1.1 hp.1.2 hp.2, pA_mon_bu hp.1.1 hp.1.2 hp.2]
        simp only [hp.2, ite_true, smul_smul, ← pow_add]
    · rintro ⟨S, C⟩ hp
      simp [(mem_filter.1 hp).2]

/-! ### Totally symmetric plane partitions as closed sets of triples -/

/-- The coordinates `(i, e, m)` of the sorted version of a cell. -/
private def pA_srt (c : Cell) : Cell :=
  (min c.1 (min c.2.1 c.2.2),
    c.1 + c.2.1 + c.2.2 - min c.1 (min c.2.1 c.2.2) - max c.1 (max c.2.1 c.2.2)
      - min c.1 (min c.2.1 c.2.2),
    max c.1 (max c.2.1 c.2.2)
      - (c.1 + c.2.1 + c.2.2 - min c.1 (min c.2.1 c.2.2) - max c.1 (max c.2.1 c.2.2)))

private theorem pA_mono {n : ℕ} {S : Finset Cell} (h : pA_cl n S) :
    ∀ i' e' m' i e m, (i', e', m') ∈ S → i ≤ i' → i + e ≤ i' + e' → i + e + m ≤ i' + e' + m' →
      (i, e, m) ∈ S := by
  have h3 : ∀ d i e m, (i, e, m + d) ∈ S → (i, e, m) ∈ S := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => h
    | succ d ih => exact fun i e m h' => ih _ _ _ (h.2.2.2 _ _ _ h')
  have h2 : ∀ d i e m, (i, e + d, m) ∈ S → (i, e, m + d) ∈ S := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => h
    | succ d ih =>
      intro i e m h'
      have := ih i e (m + 1) (h.2.2.1 _ _ _ h')
      rwa [add_assoc, add_comm 1] at this
  have h1 : ∀ d i e m, (i + d, e, m) ∈ S → (i, e + d, m) ∈ S := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => h
    | succ d ih =>
      intro i e m h'
      have := ih i (e + 1) m (h.2.1 _ _ _ h')
      rwa [add_assoc, add_comm 1] at this
  intro i' e' m' i e m hc hi hj hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, hb⟩ : ∃ b, e' + a = e + b := ⟨e' + a - e, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, m' + b = m + d := ⟨m' + b - m, by omega⟩
  have := h1 _ _ _ _ hc
  rw [hb] at this
  have := h2 _ _ _ _ this
  rw [hd] at this
  exact h3 _ _ _ _ this

/-- The closed set of a totally symmetric plane partition. -/
private def pA_to (n : ℕ) (π : Finset Cell) : Finset Cell :=
  (box n).filter fun c => (c.1, c.1 + c.2.1, c.1 + c.2.1 + c.2.2) ∈ π

/-- The totally symmetric plane partition of a closed set. -/
private def pA_of (n : ℕ) (S : Finset Cell) : Finset Cell := (box n).filter fun c => pA_srt c ∈ S

private theorem pA_mem_to {n : ℕ} {π : Finset Cell} (h : π ⊆ box n) (i e m : ℕ) :
    (i, e, m) ∈ pA_to n π ↔ (i, i + e, i + e + m) ∈ π := by
  rw [pA_to, mem_filter, pA_mem_box, and_iff_right_iff_imp]
  intro hc
  have : i < n ∧ i + e < n ∧ i + e + m < n := (pA_mem_box _ _ _ _).1 (h hc)
  omega

private theorem pA_mem_tspps (n : ℕ) (π : Finset Cell) : π ∈ tspps n ↔ π ⊆ box n ∧ IsTSPP π := by
  simp [tspps]

private theorem pA_cl_to {n : ℕ} {π : Finset Cell} (h : π ⊆ box n)
    (hl : IsLowerSet (π : Set Cell)) :
    pA_cl n (pA_to n π) := by
  have hl' : ∀ a b c a' b' c' : ℕ, (a, b, c) ∈ π → a' ≤ a → b' ≤ b → c' ≤ c → (a', b', c') ∈ π :=
    fun a b c a' b' c' hc h1 h2 h3 =>
      mem_coe.1 (hl (show ((a', b', c') : Cell) ≤ (a, b, c) from ⟨h1, h2, h3⟩) (mem_coe.2 hc))
  simp only [pA_cl, pA_mem_to h]
  refine ⟨fun i e m hc => ?_, fun i e m hc => ?_, fun i e m hc => ?_, fun i e m hc => ?_⟩
  · exact ((pA_mem_box _ _ _ _).1 (h hc)).2.2
  all_goals exact hl' _ _ _ _ _ _ hc (by omega) (by omega) (by omega)

private theorem pA_mem_of {n : ℕ} {S : Finset Cell} (h : pA_cl n S) (c : Cell) :
    c ∈ pA_of n S ↔ pA_srt c ∈ S := by
  obtain ⟨a, b, c⟩ := c
  rw [pA_of, mem_filter, pA_mem_box, and_iff_right_iff_imp]
  intro hc
  have := h.1 _ _ _ hc
  simp only at this
  omega

private theorem pA_srt_swap (i j k : ℕ) : pA_srt (i, k, j) = pA_srt (i, j, k) := by
  simp only [pA_srt, min_comm k j, max_comm k j, add_right_comm i k j]

private theorem pA_srt_swap' (i j k : ℕ) : pA_srt (j, i, k) = pA_srt (i, j, k) := by
  simp only [pA_srt, min_left_comm j i k, max_left_comm j i k, add_comm j i]

private theorem pA_tspp_of {n : ℕ} {S : Finset Cell} (h : pA_cl n S) : pA_of n S ∈ tspps n := by
  rw [pA_mem_tspps]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2, h3⟩ hc
    rw [mem_coe, pA_mem_of h] at hc ⊢
    simp only at h1 h2 h3
    refine pA_mono h _ _ _ _ _ _ hc ?_ ?_ ?_ <;> simp only <;> omega
  · intro i j k hc
    rw [pA_mem_of h] at hc
    simp only [pA_mem_of h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rwa [pA_srt_swap]
    · rwa [pA_srt_swap']
    · rwa [pA_srt_swap, pA_srt_swap']
    · rwa [pA_srt_swap', pA_srt_swap]
    · rwa [pA_srt_swap, pA_srt_swap', pA_srt_swap]

private theorem pA_to_of {n : ℕ} {S : Finset Cell} (h : pA_cl n S) : pA_to n (pA_of n S) = S := by
  ext ⟨i, e, m⟩
  rw [pA_mem_to (π := pA_of n S) (filter_subset _ _), pA_mem_of h]
  have : pA_srt (i, i + e, i + e + m) = (i, e, m) := by
    simp only [pA_srt, Prod.mk.injEq]
    omega
  rw [this]

private theorem pA_of_to {n : ℕ} {π : Finset Cell} (h : π ∈ tspps n) : pA_of n (pA_to n π) = π := by
  rw [pA_mem_tspps] at h
  obtain ⟨h1, h2, h3⟩ := h
  ext ⟨a, b, c⟩
  rw [pA_mem_of (pA_cl_to h1 h2), pA_srt, pA_mem_to h1]
  have key : ∀ x y z x' y' z' : ℕ, (x, y, z) ∈ π → x = x' → y = y' → z = z' → (x', y', z') ∈ π := by
    rintro x y z _ _ _ hc rfl rfl rfl
    exact hc
  simp only
  constructor
  · intro hc
    obtain ⟨s1, s2, s3, s4, s5⟩ := h3 _ _ _ hc
    rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
    · exact key _ _ _ _ _ _ hc (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ hc (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s1 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s3 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s2 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s4 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s5 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s5 (by omega) (by omega) (by omega)
  · intro hc
    obtain ⟨s1, s2, s3, s4, s5⟩ := h3 _ _ _ hc
    rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
    · exact key _ _ _ _ _ _ hc (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ hc (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s1 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s4 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s2 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s3 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s5 (by omega) (by omega) (by omega)
    · exact key _ _ _ _ _ _ s5 (by omega) (by omega) (by omega)

private theorem pA_card_to {n : ℕ} {π : Finset Cell} (h : π ⊆ box n) :
    orbitCount π = (pA_to n π).card := by
  symm
  refine card_bij (fun c _ => (c.1, c.1 + c.2.1, c.1 + c.2.1 + c.2.2)) ?_ ?_ ?_
  · rintro ⟨i, e, m⟩ hc
    exact mem_filter.2 ⟨(pA_mem_to h _ _ _).1 hc, by simp⟩
  · rintro ⟨i, e, m⟩ _ ⟨i', e', m'⟩ _ hc
    simp only [Prod.mk.injEq] at hc ⊢
    omega
  · rintro ⟨i, j, k⟩ hc
    obtain ⟨hc, h1, h2⟩ := mem_filter.1 hc
    simp only at h1 h2
    have e1 : i + (j - i) = j := by omega
    have e2 : j + (k - j) = k := by omega
    refine ⟨(i, j - i, k - j), (pA_mem_to h _ _ _).2 ?_, ?_⟩ <;> simp only [e1, e2]
    exact hc

private theorem pA_gen (q : K) (n : ℕ) :
    Polynomial.aeval q (generatingPolynomial n) = ∑ S ∈ pA_E n, q ^ S.card := by
  rw [generatingPolynomial, map_sum]
  simp only [map_pow, Polynomial.aeval_X]
  refine sum_bij' (fun π _ => pA_to n π) (fun S _ => pA_of n S) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    rw [pA_mem_tspps] at hπ
    exact (pA_mem_E _ _).2 (pA_cl_to hπ.1 hπ.2.1)
  · intro S hS
    exact pA_tspp_of ((pA_mem_E _ _).1 hS)
  · intro π hπ
    exact pA_of_to hπ
  · intro S hS
    exact pA_to_of ((pA_mem_E _ _).1 hS)
  · intro π hπ
    rw [pA_card_to ((pA_mem_tspps _ _).1 hπ).1]

private theorem partA (q : K) (Φ : ExteriorAlgebra K (ℕ →₀ K) →ₗ[K] K) (hΦ : Normal Φ) (n : ℕ) :
    Φ (aw q n) =
      Polynomial.aeval q (MathlibExt.Combinatorics.QTSPPWanted.QTSPP.generatingPolynomial n) := by
  rw [pA_aw, map_sum, pA_gen]
  refine sum_congr rfl fun S _ => ?_
  rw [map_smul, pA_mon_normal Φ hΦ, smul_eq_mul, mul_one]

end Combinatorial

section Exterior

/-! ### The two-step recursion from kernel vectors -/

open CliffordAlgebra (contractLeft contractLeft_ι_mul contractLeft_one contractLeft_contractLeft
  contractLeft_ι)
open ExteriorAlgebra (ι)

section general

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The Gaussian functional of an alternating form. -/
private theorem pB_gauss (J : V →ₗ[K] V →ₗ[K] K) (hJ : ∀ v, J v v = 0) :
    ∃ φ : ExteriorAlgebra K V →ₗ[K] K, φ 1 = 1 ∧
      ∀ v x, φ (ι K v * x) = φ (contractLeft (J v) x) := by
  have h : LinearMap.BilinMap.toQuadraticMap (-J) =
      (0 : QuadraticForm K V) - (0 : QuadraticForm K V) := by
    ext v
    simp [hJ v]
  refine ⟨ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ CliffordAlgebra.changeForm (B := -J) h,
    ?_, ?_⟩
  · simp
  · intro v x
    have h1 : ExteriorAlgebra.algebraMapInv (ι K v) = 0 := by
      simp [ExteriorAlgebra.algebraMapInv]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, CliffordAlgebra.changeForm_contractLeft,
      CliffordAlgebra.changeForm_ι_mul]
    simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, h1, zero_mul, LinearMap.neg_apply,
      map_neg, zero_sub, neg_neg]

/-- Ordered product of a list of vectors. -/
private def pB_wp (l : List V) : ExteriorAlgebra K V := (l.map (ι K)).prod

private theorem pB_wp_cons (a : V) (l : List V) : (pB_wp (a :: l) : ExteriorAlgebra K V) =
    ι K a * pB_wp l := by
  simp [pB_wp]

private theorem pB_wp_append (l l' : List V) : (pB_wp (l ++ l') : ExteriorAlgebra K V) =
    pB_wp l * pB_wp l' := by
  simp [pB_wp]

private theorem pB_wp_single (a : V) : (pB_wp [a] : ExteriorAlgebra K V) = ι K a := by
  simp [pB_wp]

private theorem pB_swap (a b : V) : ι K a * ι K b = -(ι K b * ι K a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)

private theorem pB_wp_mul_ι (l : List V) (a : V) :
    pB_wp l * ι K a = (-1 : K) ^ l.length • (ι K a * pB_wp l) := by
  induction l with
  | nil => simp [pB_wp]
  | cons b l ih =>
    rw [pB_wp_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, pB_swap b a, List.length_cons,
      pow_succ, neg_mul, mul_assoc]
    simp

private theorem pB_ι_mul_wp_mem (l : List V) (a : V) (ha : a ∈ l) : ι K a * pB_wp l = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [pB_wp_cons, ← mul_assoc]
    rcases List.mem_cons.1 ha with h | h
    · rw [h, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [pB_swap a b, neg_mul, mul_assoc, ih h, mul_zero, neg_zero]

private theorem pB_wp_mul_ι_mem (l : List V) (a : V) (ha : a ∈ l) : pB_wp l * ι K a = 0 := by
  rw [pB_wp_mul_ι, pB_ι_mul_wp_mem l a ha, smul_zero]

private theorem pB_contract_wp_mul (d : Module.Dual K V) (l : List V) (hd : ∀ v ∈ l, d v = 0)
    (x : ExteriorAlgebra K V) :
    contractLeft d (pB_wp l * x) = (-1 : K) ^ l.length • (pB_wp l * contractLeft d x) := by
  induction l with
  | nil => simp [pB_wp]
  | cons b l ih =>
    rw [pB_wp_cons, mul_assoc, contractLeft_ι_mul, hd b (by simp),
      ih fun v hv => hd v (List.mem_cons_of_mem _ hv), List.length_cons, pow_succ, mul_assoc]
    simp

/-- The span of the products of `k` vectors. -/
private def pB_S (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    Submodule K (ExteriorAlgebra K V) :=
  Submodule.span K {x | ∃ l : List V, l.length = k ∧ x = pB_wp l}

private theorem pB_ι_mul_S (a : V) (k : ℕ) (x : ExteriorAlgebra K V) (hx : x ∈ pB_S K V k) :
    ι K a * x ∈ pB_S K V (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact Submodule.subset_span ⟨a :: l, by simp [hl], (pB_wp_cons a l).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private theorem pB_contract_S (d : Module.Dual K V) (l : List V) (k : ℕ) (hl : l.length = k + 1) :
    contractLeft d (pB_wp l : ExteriorAlgebra K V) ∈ pB_S K V k := by
  induction l generalizing k with
  | nil => simp at hl
  | cons a l ih =>
    have hl' : l.length = k := by simpa using hl
    rw [pB_wp_cons, contractLeft_ι_mul]
    refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl', rfl⟩)) ?_
    cases k with
    | zero =>
      rw [List.length_eq_zero_iff.1 hl']
      simp [pB_wp]
    | succ k => exact pB_ι_mul_S a k _ (ih k hl')

private theorem pB_odd (J : V →ₗ[K] V →ₗ[K] K) (φ : ExteriorAlgebra K V →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (J v) x)) (k : ℕ) (x : ExteriorAlgebra K V)
    (hx : x ∈ pB_S K V (2 * k + 1)) : φ x = 0 := by
  induction k generalizing x with
  | zero =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl)
      have h := hφ a 1
      rw [mul_one, contractLeft_one, map_zero] at h
      rw [pB_wp_single, h]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | succ k ih =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      cases l with
      | nil => simp at hl
      | cons a l =>
        rw [pB_wp_cons, hφ]
        exact ih _ (pB_contract_S _ l _ (by simp at hl; omega))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]

private theorem pB_odd_wp (J : V →ₗ[K] V →ₗ[K] K) (φ : ExteriorAlgebra K V →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (J v) x)) (l : List V) (hl : Odd l.length) :
    φ (pB_wp l) = 0 := by
  obtain ⟨k, hk⟩ := hl
  exact pB_odd J φ hφ k _ (Submodule.subset_span ⟨l, hk, rfl⟩)

/-- Peeling off a vector in the kernel of the form. -/
private theorem pB_peel (J : V →ₗ[K] V →ₗ[K] K) (φ : ExteriorAlgebra K V →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (J v) x)) (l : List V) (hl : Even l.length)
    (r z : V) (hr : ∀ v ∈ l, J r v = 0) :
    φ (pB_wp l * ι K r * ι K z) = J r z * φ (pB_wp l) := by
  rw [pB_wp_mul_ι, hl.neg_one_pow, one_smul, mul_assoc, hφ, pB_contract_wp_mul _ _ hr,
    hl.neg_one_pow, one_smul, contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

end general

section concrete

variable (K : Type*) [Field K]

/-- The space of the doubled coordinates. -/
private abbrev pB_V : Type _ := WithBot ℤ →₀ K

/-- Sign of the order of two coordinates. -/
private def pB_sgn (i j : WithBot ℤ) : K := if i < j then 1 else if j < i then -1 else 0

/-- The sign form. -/
private noncomputable def pB_J : pB_V K →ₗ[K] pB_V K →ₗ[K] K :=
  Finsupp.linearCombination K fun i => Finsupp.linearCombination K fun j => pB_sgn K i j

/-- The coordinate vectors. -/
private noncomputable def pB_e (i : WithBot ℤ) : pB_V K := Finsupp.single i 1

variable {K}

private theorem pB_J_e (i j : WithBot ℤ) : pB_J K (pB_e K i) (pB_e K j) = pB_sgn K i j := by
  simp [pB_J, pB_e]

private theorem pB_sgn_swap (i j : WithBot ℤ) : pB_sgn K i j = -pB_sgn K j i := by
  unfold pB_sgn
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

private theorem pB_J_swap (u v : pB_V K) : pB_J K u v = -pB_J K v u := by
  have h : pB_J K = -(pB_J K).flip := by
    ext i j
    have := pB_J_e (K := K) i j
    have h2 := pB_J_e (K := K) j i
    rw [pB_e, pB_e] at this h2
    simp [this, h2, pB_sgn_swap i j]
  conv_lhs => rw [h]
  simp

private theorem pB_J_self (v : pB_V K) : pB_J K v v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [LinearMap.map_add₂, map_add, map_add, hf, hg, pB_J_swap g f]
    ring
  | single i a =>
    have h : Finsupp.single i a = a • pB_e K i := by simp [pB_e]
    rw [h, map_smul, LinearMap.map_smul₂, pB_J_e]
    simp [pB_sgn]

variable (K) in
/-- The inclusion of the coordinates of the row vectors. -/
private noncomputable def pB_inc : (ℕ →₀ K) →ₗ[K] pB_V K :=
  Finsupp.linearCombination K fun e : ℕ => pB_e K ((e : ℤ) : WithBot ℤ)

private theorem pB_inc_single (e : ℕ) (a : K) :
    pB_inc K (Finsupp.single e a) = a • pB_e K ((e : ℤ) : WithBot ℤ) := by
  simp [pB_inc]

/-- The doubled vectors. -/
private noncomputable def pB_w (q : K) (s : ℕ) : pB_V K :=
  if s = 0 then pB_e K ⊥
  else (-1 : K) ^ (s + 1) • pB_e K ((-(s : ℤ) : ℤ) : WithBot ℤ) + pB_inc K (vv q s)

private theorem pB_inc_vv (q : K) (s : ℕ) : pB_inc K (vv q s) =
    ∑ e ∈ Finset.range (s + 1), hh q s e • pB_e K ((e : ℤ) : WithBot ℤ) := by
  simp [vv, pB_inc_single]

private theorem pB_sgn_lt {i j : WithBot ℤ} (h : i < j) : pB_sgn K i j = 1 := by simp [pB_sgn, h]

private theorem pB_J_low (i : WithBot ℤ) (hi : ∀ e : ℕ, i < ((e : ℤ) : WithBot ℤ)) (q : K) (t : ℕ) :
    pB_J K (pB_e K i) (pB_inc K (vv q t)) = sig q t := by
  rw [pB_inc_vv, map_sum, sig]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, pB_J_e, pB_sgn_lt (hi e), smul_eq_mul, mul_one]

private theorem pB_neg_lt (s : ℕ) (hs : s ≠ 0) (e : ℕ) :
    ((-(s : ℤ) : ℤ) : WithBot ℤ) < ((e : ℤ) : WithBot ℤ) := by
  rw [WithBot.coe_lt_coe]
  omega

private theorem pB_J_inc (q : K) (s t : ℕ) :
    pB_J K (pB_inc K (vv q s)) (pB_inc K (vv q t)) = KK q s t := by
  rw [pB_inc_vv, pB_inc_vv, LinearMap.map_sum₂, KK]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, pB_J_e, smul_eq_mul]
  have h : pB_sgn K ((e : ℤ) : WithBot ℤ) ((f : ℤ) : WithBot ℤ) = sg K e f := by
    simp only [pB_sgn, sg, WithBot.coe_lt_coe, Nat.cast_lt]
  rw [h]
  ring

/-- The form on the doubled vectors. -/
private theorem pB_J_w (q : K) (s t : ℕ) : pB_J K (pB_w q s) (pB_w q t) = Gm q s t := by
  have h0 : ∀ t : ℕ, t ≠ 0 → pB_J K (pB_w q 0) (pB_w q t) = (-1) ^ (t + 1) + sig q t := by
    intro t ht
    rw [pB_w, pB_w, ite_eq_left rfl, ite_eq_right ht, map_add, map_smul, pB_J_e,
      pB_J_low ⊥ (fun e => WithBot.bot_lt_coe _), pB_sgn_lt (WithBot.bot_lt_coe _)]
    simp
  by_cases hs : s = 0
  · subst hs
    by_cases ht : t = 0
    · subst ht
      simp [Gm, pB_J_self]
    · rw [h0 t ht]
      simp [Gm, ht]
  · by_cases ht : t = 0
    · subst ht
      rw [pB_J_swap, h0 s hs]
      simp [Gm, hs]
    · have h3 : pB_sgn K ((-(s : ℤ) : ℤ) : WithBot ℤ) ((-(t : ℤ) : ℤ) : WithBot ℤ) = -sg K s t := by
        simp only [pB_sgn, sg, WithBot.coe_lt_coe, neg_lt_neg_iff, Nat.cast_lt]
        rcases lt_trichotomy s t with h | h | h
        · simp [h, h.not_gt]
        · simp [h]
        · simp [h, h.not_gt]
      rw [pB_w, pB_w, ite_eq_right hs, ite_eq_right ht, LinearMap.map_add₂, map_add, map_add,
        pB_J_inc, LinearMap.map_smul₂, LinearMap.map_smul₂, map_smul, map_smul,
        pB_J_e, h3, pB_J_low _ (pB_neg_lt s hs), pB_J_swap (pB_inc K (vv q s)),
        pB_J_low _ (pB_neg_lt t ht)]
      simp only [Gm, ite_eq_right hs, ite_eq_right ht, smul_eq_mul]
      ring

/-- Two functionals contract `x` in the same way. -/
private theorem pB_agree_mul {d d' : Module.Dual K (pB_V K)} {v : pB_V K} {x : ExteriorAlgebra K
    (pB_V K)}
    (hv : d v = d' v) (hx : contractLeft d x = contractLeft d' x) :
    contractLeft d (ι K v * x) = contractLeft d' (ι K v * x) := by
  rw [contractLeft_ι_mul, contractLeft_ι_mul, hv, hx]

/-- Removal of the smallest coordinate. -/
private theorem pB_remove (φ : ExteriorAlgebra K (pB_V K) →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (pB_J K v) x)) (i : WithBot ℤ) (hi : ⊥ < i)
    (x : ExteriorAlgebra K (pB_V K))
    (hx : contractLeft (pB_J K (pB_e K i)) x = contractLeft (pB_J K (pB_e K ⊥)) x) :
    φ ((1 + ι K (pB_e K ⊥)) * (ι K (pB_e K i) * x)) = φ ((1 + ι K (pB_e K ⊥)) * x) := by
  rw [add_mul, add_mul, one_mul, one_mul, map_add, map_add, hφ, hφ _ x, hφ, contractLeft_ι_mul,
    pB_J_e, pB_sgn_lt hi, one_smul, map_sub, hφ, ← hx, contractLeft_contractLeft, map_zero,
    sub_zero, add_comm]

private theorem pB_J_eps (q : K) (n s : ℕ) (hs : s < n + 1) :
    pB_J K (pB_e K ((-((n + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ)) (pB_w q (s + 1)) =
      pB_J K (pB_e K ⊥) (pB_w q (s + 1)) ∨ s = n := by
  by_cases h : s = n
  · exact Or.inr h
  · left
    have h1 : ((-((n + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) < ((-((s + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) := by
      rw [WithBot.coe_lt_coe]
      omega
    rw [pB_w, ite_eq_right (Nat.succ_ne_zero s), map_add, map_add, map_smul, map_smul, pB_J_e,
      pB_J_e, pB_sgn_lt h1, pB_sgn_lt (WithBot.bot_lt_coe _),
      pB_J_low _ (pB_neg_lt (n + 1) (Nat.succ_ne_zero n)),
      pB_J_low ⊥ (fun e => WithBot.bot_lt_coe _)]

/-- The first `n` doubled vectors. -/
private noncomputable def pB_wl (q : K) (n : ℕ) : List (pB_V K) :=
  (List.range n).map fun s => pB_w q (s + 1)

/-- The product of the factors `1 + v_s`. -/
private noncomputable def pB_A (q : K) (n : ℕ) : ExteriorAlgebra K (pB_V K) :=
  ((List.range n).map fun s => 1 + ι K (pB_inc K (vv q (s + 1)))).prod

private theorem pB_wl_succ (q : K) (n : ℕ) : pB_wl q (n + 1) = pB_wl q n ++ [pB_w q (n + 1)] := by
  simp [pB_wl, List.range_succ]

private theorem pB_A_succ (q : K) (n : ℕ) :
    pB_A q (n + 1) = pB_A q n * (1 + ι K (pB_inc K (vv q (n + 1)))) := by
  simp [pB_A, List.range_succ]

private theorem pB_wl_length (q : K) (n : ℕ) : (pB_wl q n).length = n := by simp [pB_wl]

private theorem pB_agree_wp (d d' : Module.Dual K (pB_V K)) (l : List (pB_V K))
    (h : ∀ v ∈ l, d v = d' v)
    (y : ExteriorAlgebra K (pB_V K)) (hy : contractLeft d y = contractLeft d' y) :
    contractLeft d (pB_wp l * y) = contractLeft d' (pB_wp l * y) := by
  induction l with
  | nil => simpa [pB_wp] using hy
  | cons a l ih =>
    rw [pB_wp_cons, mul_assoc]
    exact pB_agree_mul (h a (by simp)) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem pB_double (φ : ExteriorAlgebra K (pB_V K) →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (pB_J K v) x)) (q : K) (n : ℕ)
    (y : ExteriorAlgebra K (pB_V K))
    (hy : ∀ s : ℕ, contractLeft (pB_J K (pB_e K ((-((s + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ))) y =
      contractLeft (pB_J K (pB_e K ⊥)) y) :
    φ ((1 + ι K (pB_e K ⊥)) * (pB_wp (pB_wl q n) * y)) =
      φ ((1 + ι K (pB_e K ⊥)) * (pB_A q n * y)) := by
  induction n generalizing y with
  | zero => simp [pB_wl, pB_wp, pB_A]
  | succ n ih =>
    have h1 : pB_wp (pB_wl q (n + 1)) * y =
        ι K (pB_e K ((-((n + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ)) * (pB_wp (pB_wl q n) * y) +
          pB_wp (pB_wl q n) * (ι K (pB_inc K (vv q (n + 1))) * y) := by
      rw [pB_wl_succ, pB_wp_append, pB_wp_single, pB_w, ite_eq_right (Nat.succ_ne_zero n), map_add,
        map_smul, mul_add, add_mul, mul_smul_comm, pB_wp_mul_ι, pB_wl_length, smul_smul,
        ← mul_assoc, ← mul_assoc]
      have h2 : (-1 : K) ^ (n + 1 + 1) * (-1) ^ n = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨n + 1, by ring⟩
      rw [h2, one_smul]
    have h3 := pB_remove φ hφ ((-((n + 1 : ℕ) : ℤ) : ℤ) : WithBot ℤ) (WithBot.bot_lt_coe _)
      (pB_wp (pB_wl q n) * y) (pB_agree_wp _ _ _ (by
        intro v hv
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
        have hs' : s < n := List.mem_range.1 hs
        exact (pB_J_eps q n s (by omega)).resolve_right (by omega)) _ (hy n))
    rw [h1, mul_add, map_add, h3, ← map_add, ← mul_add, ← mul_add]
    have h4 : y + ι K (pB_inc K (vv q (n + 1))) * y = (1 + ι K (pB_inc K (vv q (n + 1)))) * y := by
      rw [add_mul, one_mul]
    rw [h4, ih, pB_A_succ, mul_assoc]
    intro s
    rw [add_mul, one_mul, map_add, map_add, hy s]
    congr 1
    refine pB_agree_mul ?_ (hy s)
    rw [pB_J_low _ (pB_neg_lt (s + 1) (Nat.succ_ne_zero s)),
      pB_J_low ⊥ (fun e => WithBot.bot_lt_coe _)]

private theorem pB_normal (φ : ExteriorAlgebra K (pB_V K) →ₗ[K] K) (h1 : φ 1 = 1)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (pB_J K v) x)) (l : List ℕ)
    (hl : l.Pairwise (· < ·)) :
    φ ((1 + ι K (pB_e K ⊥)) * pB_wp (l.map fun e : ℕ => pB_e K ((e : ℤ) : WithBot ℤ))) = 1 := by
  induction l with
  | nil =>
    have h2 := hφ (pB_e K ⊥) 1
    rw [mul_one, contractLeft_one, map_zero] at h2
    simp [pB_wp, h1, h2]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, pB_wp_cons, pB_remove φ hφ _ (WithBot.bot_lt_coe _), ih hl.2]
    have h2 := pB_agree_wp (pB_J K (pB_e K ((a : ℤ) : WithBot ℤ))) (pB_J K (pB_e K ⊥))
      (l.map fun e : ℕ => pB_e K ((e : ℤ) : WithBot ℤ)) (by
        intro v hv
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
        have h3 : ((a : ℤ) : WithBot ℤ) < ((e : ℤ) : WithBot ℤ) := by
          rw [WithBot.coe_lt_coe]
          exact_mod_cast hl.1 e he
        rw [pB_J_e, pB_J_e, pB_sgn_lt h3, pB_sgn_lt (WithBot.bot_lt_coe _)]) 1
      (by rw [contractLeft_one, contractLeft_one])
    simpa using h2

/-- Two steps of the recursion for the products of doubled vectors. -/
private theorem pB_step (φ : ExteriorAlgebra K (pB_V K) →ₗ[K] K)
    (hφ : ∀ v x, φ (ι K v * x) = φ (contractLeft (pB_J K v) x)) (q : K) (m : ℕ) (r : ℕ → K)
    (l : List (pB_V K)) (hl : Even l.length) (h1 : r (m + 1) = 1)
    (hmem : ∀ s, s ≤ m → r s = 0 ∨ pB_w q s ∈ l)
    (hker : ∀ v ∈ l, ∃ t, v = pB_w q t ∧ ∑ s ∈ Finset.range (m + 2), r s * Gm q s t = 0) :
    φ (pB_wp (l ++ [pB_w q (m + 1)] ++ [pB_w q (m + 2)])) =
      (∑ s ∈ Finset.range (m + 2), r s * Gm q s (m + 2)) * φ (pB_wp l) := by
  have hJ : ∀ t, pB_J K (∑ s ∈ Finset.range (m + 2), r s • pB_w q s) (pB_w q t) =
      ∑ s ∈ Finset.range (m + 2), r s * Gm q s t := by
    intro t
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.map_smul₂, pB_J_w, smul_eq_mul]
  have h2 : pB_wp l * ι K (pB_w q (m + 1)) =
      pB_wp l * ι K (∑ s ∈ Finset.range (m + 2), r s • pB_w q s) := by
    rw [Finset.sum_range_succ, map_add, mul_add, h1, one_smul, map_sum, Finset.mul_sum,
      Finset.sum_eq_zero, zero_add]
    intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [map_smul, mul_smul_comm]
    rcases hmem s (by omega) with h | h
    · rw [h, zero_smul]
    · rw [pB_wp_mul_ι_mem _ _ h, smul_zero]
  rw [pB_wp_append, pB_wp_append, pB_wp_single, pB_wp_single, h2, pB_peel (pB_J K) φ hφ l hl,
    hJ]
  intro v hv
  obtain ⟨t, rfl, ht⟩ := hker v hv
  rw [hJ, ht]

end concrete

private theorem partB (K : Type*) [Field K] : ∃ Φ : ExteriorAlgebra K (ℕ →₀ K) →ₗ[K] K, Normal Φ ∧
    ∀ (q : K) (m : ℕ) (r : ℕ → K), r (m + 1) = 1 → (Odd (m + 1) → r 0 = 0) →
      (∀ t, 1 ≤ t → t ≤ m + 1 → ∑ s ∈ Finset.range (m + 2), r s * Gm q s t = 0) →
      (Even (m + 1) → ∑ s ∈ Finset.range (m + 2), r s * Gm q s 0 = 0) →
      Φ (aw q (m + 2)) = (∑ s ∈ Finset.range (m + 2), r s * Gm q s (m + 2)) * Φ (aw q m) := by
  obtain ⟨φ, h1, hφ⟩ := pB_gauss (pB_J K) pB_J_self
  refine ⟨φ ∘ₗ LinearMap.mulLeft K (1 + ι K (pB_e K ⊥)) ∘ₗ
    (ExteriorAlgebra.map (pB_inc K)).toLinearMap, ?_, ?_⟩
  · intro l hl
    have h2 : ExteriorAlgebra.map (pB_inc K)
        ((l.map fun e => ι K (Finsupp.single e (1 : K))).prod) =
        pB_wp (l.map fun e : ℕ => pB_e K ((e : ℤ) : WithBot ℤ)) := by
      rw [map_list_prod, pB_wp, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
      simp [pB_inc_single]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, h2]
    exact pB_normal φ h1 hφ l hl
  · intro q m r hr h0 hker hker0
    have h3 : ∀ n, (φ ∘ₗ LinearMap.mulLeft K (1 + ι K (pB_e K ⊥)) ∘ₗ
        (ExteriorAlgebra.map (pB_inc K)).toLinearMap) (aw q n) =
        φ (pB_wp (pB_wl q n)) + φ (pB_wp (pB_w q 0 :: pB_wl q n)) := by
      intro n
      have h4 : ExteriorAlgebra.map (pB_inc K) (aw q n) = pB_A q n := by
        rw [aw, pB_A, map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
        simp
      have h5 := pB_double φ hφ q n 1 (fun s => by rw [contractLeft_one, contractLeft_one])
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, h4]
      rw [mul_one, mul_one] at h5
      rw [← h5, add_mul, one_mul, map_add, pB_wp_cons]
      simp [pB_w]
    have hwl : ∀ s, 1 ≤ s → s ≤ m → pB_w q s ∈ pB_wl q m := by
      intro s hs hsm
      exact List.mem_map.2 ⟨s - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hs]⟩
    have hwl' : ∀ v ∈ pB_wl q m, ∃ t, v = pB_w q t ∧
        ∑ s ∈ Finset.range (m + 2), r s * Gm q s t = 0 := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hv
      have hs' := List.mem_range.1 hs
      exact ⟨s + 1, rfl, hker (s + 1) (by omega) (by omega)⟩
    have hs2 : pB_wl q (m + 2) = pB_wl q m ++ [pB_w q (m + 1)] ++ [pB_w q (m + 2)] := by
      rw [pB_wl_succ, pB_wl_succ]
    rw [h3, h3]
    rcases Nat.even_or_odd m with hm | hm
    · have hodd : ∀ n, Even n → φ (pB_wp (pB_w q 0 :: pB_wl q n)) = 0 := fun n hn =>
        pB_odd_wp (pB_J K) φ hφ _ (by rw [List.length_cons, pB_wl_length]; exact hn.add_one)
      rw [hodd m hm, hodd (m + 2) (hm.add even_two), add_zero, add_zero, hs2]
      refine pB_step φ hφ q m r _ (by rw [pB_wl_length]; exact hm) hr ?_ hwl'
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | h
      · exact Or.inl (h0 hm.add_one)
      · exact Or.inr (hwl s h hs)
    · have hodd : ∀ n, Odd n → φ (pB_wp (pB_wl q n)) = 0 := fun n hn =>
        pB_odd_wp (pB_J K) φ hφ _ (by rw [pB_wl_length]; exact hn)
      rw [hodd m hm, hodd (m + 2) (hm.add_even even_two), zero_add, zero_add, hs2]
      refine pB_step φ hφ q m r (pB_w q 0 :: pB_wl q m)
        (by rw [List.length_cons, pB_wl_length]; exact hm.add_one) hr ?_ ?_
      · intro s hs
        rcases Nat.eq_zero_or_pos s with rfl | h
        · exact Or.inr (by simp)
        · exact Or.inr (List.mem_cons_of_mem _ (hwl s h hs))
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | h
        · exact ⟨0, rfl, hker0 hm.add_one⟩
        · exact hwl' v h

end Exterior

section Skew

/-! ### The skew-symmetric matrix -/

variable {K : Type*} [Field K]

/-! ### Small entries and skew symmetry -/

private theorem gm01 (q : K) : Gm q 0 1 = 1 + q := by
  simp [Gm, sig, hh]

private theorem gm02 (q : K) : Gm q 0 2 = q ^ 3 + q ^ 2 - 1 := by
  simp [Gm, sig, hh, Finset.sum_range_succ]
  ring

private theorem gm12 (q : K) : Gm q 1 2 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  simp [Gm, sig, KK, sg, hh, Finset.sum_range_succ]
  ring

private theorem pC_sg_symm (i j : ℕ) : sg K i j = -sg K j i := by
  unfold sg
  split_ifs <;> first | omega | simp

private theorem pC_KK_symm (q : K) (s t : ℕ) : KK q s t = -KK q t s := by
  unfold KK
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pC_sg_symm f e]
  ring

private theorem gm_symm (q : K) (s t : ℕ) : Gm q s t = -Gm q t s := by
  unfold Gm
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]
  · simp only [hs, ht, ite_false]
    rw [pC_sg_symm s t, pC_KK_symm q s t, Nat.add_comm s t]
    ring

/-! ### The entries `hh` -/

private theorem pC_hh_zero_right (q : K) (s : ℕ) : hh q s 0 = 0 := by
  match s with
  | 0 => rfl
  | 1 => simp [hh]
  | s + 2 => simp [hh]

private theorem pC_hh_gt (q : K) (s : ℕ) : ∀ e, s < e → hh q s e = 0 := by
  induction s with
  | zero => intro e _; simp [hh]
  | succ s ih =>
    intro e he
    match s, e, he, ih with
    | 0, e, he, _ =>
      have : e ≠ 1 := by omega
      simp [hh, this]
    | s + 1, 0, he, _ => omega
    | s + 1, e + 1, he, ih =>
      rw [hh, ih (e + 1) (by omega), ih e (by omega)]
      ring

private theorem pC_hh_step (q : K) (s e : ℕ) :
    hh q (s + 2) (e + 1) = q ^ (e + 1) * (hh q (s + 1) (e + 1) + hh q (s + 1) e) := by
  rw [hh]

/-- The second Pascal rule. -/
private theorem pC_hh_step' (q : K) (s : ℕ) : ∀ e,
    hh q (s + 2) (e + 1) = q * hh q (s + 1) (e + 1) + q ^ (s + 2) * hh q (s + 1) e := by
  induction s with
  | zero =>
    intro e
    match e with
    | 0 => simp [hh]
    | 1 => simp [hh]
    | e + 2 => simp [hh]
  | succ s ih =>
    intro e
    match e with
    | 0 =>
      rw [pC_hh_step q (s + 1) 0, ih 0, pC_hh_zero_right, pC_hh_zero_right]
      ring
    | e + 1 =>
      rw [pC_hh_step q (s + 1) (e + 1)]
      linear_combination q ^ (e + 2) * ih (e + 1) + q ^ (e + 2) * ih e -
        q * pC_hh_step q s (e + 1) - q ^ (s + 3) * pC_hh_step q s e

/-! ### The kernel `kap` -/

private theorem pC_kap_shift (q T : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s : ℕ) :
    kap q (q * T) (s + 1) * (1 - q * T) = q * kap q T (s + 1) * (1 - q ^ (s + 1) * T) := by
  induction s with
  | zero => simp only [kap]; ring
  | succ s ih =>
    have h : (1 - q ^ (s + 1) : K) ≠ 0 := sub_ne_zero.2 (h1 (s + 1) (by omega)).symm
    simp only [kap] at ih ⊢
    calc _ = (kap q (q * T) (s + 1) * (1 - q * T)) *
          (q * (1 - q ^ (s + 1) * (q * T)) / (1 - q ^ (s + 1))) := by ring
      _ = _ := by rw [ih]; ring

private theorem pC_kap_base (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (t : ℕ) :
    kap q (q ^ 1) (t + 1) * (1 - q ^ 1) = q * q ^ (t + 1) * (1 - q ^ (t + 1)) := by
  induction t with
  | zero => simp only [kap]
  | succ t ih =>
    have h : (1 - q ^ (t + 1) : K) ≠ 0 := sub_ne_zero.2 (h1 (t + 1) (by omega)).symm
    rw [show kap q (q ^ 1) (t + 1 + 1) =
      kap q (q ^ 1) (t + 1) * (q * (1 - q ^ (t + 1) * q ^ 1) / (1 - q ^ (t + 1))) from rfl]
    calc _ = (kap q (q ^ 1) (t + 1) * (1 - q ^ 1)) *
          (q * (1 - q ^ (t + 1) * q ^ 1) / (1 - q ^ (t + 1))) := by ring
      _ = _ := by rw [ih]; field_simp; ring

private theorem pC_kap_sym (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (t s : ℕ) :
    kap q (q ^ (t + 1)) (s + 1) * (1 - q ^ (t + 1)) =
      kap q (q ^ (s + 1)) (t + 1) * (1 - q ^ (s + 1)) := by
  induction s with
  | zero => rw [pC_kap_base q h1 t]; simp only [kap]
  | succ s ih =>
    have h : (1 - q ^ (s + 1) : K) ≠ 0 := sub_ne_zero.2 (h1 (s + 1) (by omega)).symm
    have e := pC_kap_shift q (q ^ (s + 1)) h1 t
    rw [show q ^ (s + 1 + 1) = q * q ^ (s + 1) by ring, e,
      show kap q (q ^ (t + 1)) (s + 1 + 1) = kap q (q ^ (t + 1)) (s + 1) *
        (q * (1 - q ^ (s + 1) * q ^ (t + 1)) / (1 - q ^ (s + 1))) from rfl]
    calc _ = (kap q (q ^ (t + 1)) (s + 1) * (1 - q ^ (t + 1))) *
          (q * (1 - q ^ (s + 1) * q ^ (t + 1)) / (1 - q ^ (s + 1))) := by ring
      _ = _ := by rw [ih]; field_simp

private theorem pC_kap_pascal (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (t s : ℕ) :
    kap q (q ^ (t + 1)) (s + 2) =
      q * kap q (q ^ (t + 1)) (s + 1) + q ^ (s + 2) * kap q (q ^ (s + 1)) (t + 1) := by
  have h : (1 - q ^ (s + 1) : K) ≠ 0 := sub_ne_zero.2 (h1 (s + 1) (by omega)).symm
  have e := pC_kap_sym q h1 t s
  rw [show kap q (q ^ (t + 1)) (s + 2) = kap q (q ^ (t + 1)) (s + 1) *
        (q * (1 - q ^ (s + 1) * q ^ (t + 1)) / (1 - q ^ (s + 1))) from rfl]
  field_simp
  linear_combination q ^ (s + 2) * e

/-! ### The `q`-Vandermonde sum -/

/-- The bilinear sum evaluated by the `q`-Vandermonde identity. -/
private def pC_BB (q : K) (N s t : ℕ) : K :=
  ∑ f ∈ Finset.range N, hh q t f * (hh q s f + hh q s (f + 1))

private theorem pC_BB_succ (q : K) (N s t : ℕ) (hN : t < N + 1) :
    pC_BB q (N + 1) (s + 2) t =
      q * pC_BB q (N + 1) (s + 1) t + q ^ (s + 2) * pC_BB q (N + 1) t (s + 1) := by
  have h1 : ∑ f ∈ Finset.range (N + 1), hh q t f * hh q (s + 2) f =
      q * ∑ f ∈ Finset.range (N + 1), hh q t f * hh q (s + 1) f +
        q ^ (s + 2) * ∑ f ∈ Finset.range (N + 1), hh q (s + 1) f * hh q t (f + 1) := by
    have e1 : ∑ f ∈ Finset.range (N + 1), hh q t f * hh q (s + 1) f =
        ∑ f ∈ Finset.range N, hh q t (f + 1) * hh q (s + 1) (f + 1) := by
      rw [Finset.sum_range_succ', pC_hh_zero_right, zero_mul, add_zero]
    have e2 : ∑ f ∈ Finset.range (N + 1), hh q (s + 1) f * hh q t (f + 1) =
        ∑ f ∈ Finset.range N, hh q (s + 1) f * hh q t (f + 1) := by
      rw [Finset.sum_range_succ, pC_hh_gt q t (N + 1) hN, mul_zero, add_zero]
    rw [Finset.sum_range_succ', pC_hh_zero_right, zero_mul, add_zero, e1, e2, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [pC_hh_step']
    ring
  have h2 : ∑ f ∈ Finset.range (N + 1), hh q t f * hh q (s + 2) (f + 1) =
      q * ∑ f ∈ Finset.range (N + 1), hh q t f * hh q (s + 1) (f + 1) +
        q ^ (s + 2) * ∑ f ∈ Finset.range (N + 1), hh q (s + 1) f * hh q t f := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [pC_hh_step']
    ring
  simp only [pC_BB, mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

private theorem pC_hh_one (q : K) (t : ℕ) : hh q (t + 1) 1 = q ^ (t + 1) := by
  induction t with
  | zero => simp [hh]
  | succ t ih => rw [pC_hh_step q t 0, ih, pC_hh_zero_right]; ring

private theorem pC_vandermonde (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (N : ℕ) (n : ℕ) :
    ∀ s t, s + t = n → s < N + 1 → t < N → pC_BB q (N + 1) (s + 1) (t + 1) =
      kap q (q ^ (t + 1)) (s + 1) := by
  induction n with
  | zero =>
    intro s t hst hs ht
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [pC_BB, Finset.sum_eq_single 1]
    · simp [hh, kap]
    · intro b _ hb
      simp [hh, hb]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  | succ n ih =>
    intro s t hst hs ht
    match s, hst, hs with
    | 0, hst, hs =>
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [pC_BB, Finset.sum_eq_single 1]
      · rw [pC_hh_one]
        simp [hh, kap]
        ring
      · intro b _ hb
        match b, hb with
        | 0, _ => rw [pC_hh_zero_right, zero_mul]
        | b + 2, _ => simp [hh]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    | s + 1, hst, hs =>
      rw [pC_BB_succ q N s (t + 1) (by omega), ih s t (by omega) (by omega) ht,
        ih t s (by omega) (by omega) (by omega), pC_kap_pascal q h1 t s]

private theorem pC_BB_range (q : K) (s t M : ℕ) (hM : t + 1 ≤ M) :
    pC_BB q M s t = ∑ f ∈ Finset.range (t + 1), hh q t f * (hh q s f + hh q s (f + 1)) := by
  unfold pC_BB
  symm
  refine Finset.sum_subset (Finset.range_mono hM) fun f _ hf => ?_
  rw [pC_hh_gt q t f (by simpa using hf), zero_mul]

private theorem pC_BB_kap (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s t : ℕ) :
    ∑ f ∈ Finset.range (t + 2), hh q (t + 1) f * (hh q (s + 1) f + hh q (s + 1) (f + 1)) =
      kap q (q ^ (t + 1)) (s + 1) := by
  rw [← pC_vandermonde q h1 (s + t + 1) (s + t) s t rfl (by omega) (by omega),
    pC_BB_range q (s + 1) (t + 1) (s + t + 1 + 1) (by omega)]

/-! ### The second-order relation -/

private theorem pC_shift (q : K) (w : ℕ → K) (t : ℕ) :
    ∑ f ∈ Finset.range (t + 3), w f * hh q (t + 2) f =
      q * ∑ f ∈ Finset.range (t + 2), w f * hh q (t + 1) f +
        q ^ (t + 2) * ∑ f ∈ Finset.range (t + 2), w (f + 1) * hh q (t + 1) f := by
  have e : ∑ f ∈ Finset.range (t + 2), w f * hh q (t + 1) f =
      ∑ f ∈ Finset.range (t + 2), w (f + 1) * hh q (t + 1) (f + 1) := by
    rw [Finset.sum_range_succ' _ (t + 1), Finset.sum_range_succ _ (t + 1), pC_hh_zero_right,
      pC_hh_gt q (t + 1) (t + 1 + 1) (by omega), mul_zero, mul_zero]
  rw [Finset.sum_range_succ', pC_hh_zero_right, mul_zero, add_zero, e, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pC_hh_step']
  ring

private theorem pC_sig_rel (q : K) (t : ℕ) :
    sig q (t + 2) = q * (q ^ (t + 1) + 1) * sig q (t + 1) := by
  have h := pC_shift q (fun _ => 1) t
  simp only [one_mul] at h
  rw [sig, sig, h]
  ring

private theorem pC_sum_sg (q : K) (s f : ℕ) :
    ∑ e ∈ Finset.range (s + 1), (sg K e f - sg K e (f + 1)) * hh q s e =
      -(hh q s f + hh q s (f + 1)) := by
  have h : ∀ e, (sg K e f - sg K e (f + 1)) * hh q s e =
      (if e = f then -hh q s e else 0) + (if e = f + 1 then -hh q s e else 0) := by
    intro e
    unfold sg
    split_ifs <;> first | omega | simp
  have g : ∀ a, (if a ∈ Finset.range (s + 1) then -hh q s a else 0) = -hh q s a := by
    intro a
    split_ifs with ha
    · rfl
    · rw [pC_hh_gt q s a (by simpa using ha), neg_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', g]
  ring

private theorem pC_KK_rel (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s t : ℕ) :
    q * (q ^ (t + 1) + 1) * KK q (s + 1) (t + 1) - KK q (s + 1) (t + 2) =
      -(q * q ^ (t + 1) * kap q (q ^ (t + 1)) (s + 1)) := by
  have e1 : KK q (s + 1) (t + 2) = q * KK q (s + 1) (t + 1) + q ^ (t + 2) *
      ∑ e ∈ Finset.range (s + 1 + 1), ∑ f ∈ Finset.range (t + 2),
        sg K e (f + 1) * hh q (s + 1) e * hh q (t + 1) f := by
    unfold KK
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact pC_shift q (fun f => sg K e f * hh q (s + 1) e) t
  have e2 : KK q (s + 1) (t + 1) - ∑ e ∈ Finset.range (s + 1 + 1), ∑ f ∈ Finset.range (t + 2),
        sg K e (f + 1) * hh q (s + 1) e * hh q (t + 1) f = -kap q (q ^ (t + 1)) (s + 1) := by
    rw [← pC_BB_kap q h1 s t, KK, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun e _ =>
      (Finset.sum_sub_distrib _ _).symm, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h := pC_sum_sg q (s + 1) f
    rw [← mul_neg, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [e1]
  linear_combination q ^ (t + 2) * e2

private theorem pC_sg_rel (s t : ℕ) :
    (-1) ^ (s + t) * sg K s t + (-1) ^ (s + t + 1) * sg K s (t + 1) =
      -(if s = t then 1 else 0) + (if s = t + 1 then 1 else 0) := by
  rcases lt_trichotomy s t with h | h | h
  · have a1 : s ≠ t := by omega
    have a2 : s ≠ t + 1 := by omega
    have a3 : s < t + 1 := by omega
    simp [sg, h, a1, a2, a3]
    ring
  · subst h
    simp [sg, ← two_mul, pow_succ, pow_mul]
  · by_cases h2 : s = t + 1
    · subst h2
      have e : t + 1 + t = 2 * t + 1 := by ring
      simp [sg, e, pow_succ, pow_mul]
    · have a1 : s ≠ t := by omega
      have a3 : ¬ s < t + 1 := by omega
      have a4 : t + 1 < s := by omega
      have a5 : ¬ s < t := by omega
      simp [sg, h, h2, a1, a3, a4, a5]
      ring

/-- The second-order relation for one row. -/
private theorem pC_star_row (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s t : ℕ) :
    ro q (t + 2) * (q * (q ^ (t + 1) + 1) * Gm q s (t + 1) - Gm q s (t + 2))
      + ro q (t + 1) * (q * (q * q ^ (t + 1) + 1) * Gm q s (t + 2) - Gm q s (t + 3))
      = loc q (fun j => if s = j then 1 else 0) (t + 1) -
        q * q ^ (t + 1) * (ro q (t + 2) * kap q (q ^ (t + 1)) s
          + q * ro q (t + 1) * kap q (q ^ (t + 2)) s) := by
  have g1 := pC_sig_rel q t
  have g2 := pC_sig_rel q (t + 1)
  match s with
  | 0 =>
    have c1 : ¬ 0 = t + 1 := by omega
    have c2 : ¬ 0 = t + 1 + 1 := by omega
    have c3 : ¬ 0 = t + 1 + 2 := by omega
    simp only [Gm, loc, kap, ro, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
      ite_true, ite_false, c1, c2, c3]
    linear_combination -(q ^ (t + 3) + q + 1) * g1 - (q ^ (t + 2) + q + 1) * g2
  | s + 1 =>
    have a1 := pC_KK_rel q h1 s t
    have a2 := pC_KK_rel q h1 s (t + 1)
    have b1 := pC_sg_rel (K := K) (s + 1) (t + 1)
    have b2 := pC_sg_rel (K := K) (s + 1) (t + 2)
    simp only [Gm, loc, ro, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
      ite_false]
    linear_combination (q ^ (t + 3) + q + 1) * a1 + (q ^ (t + 2) + q + 1) * a2
      - (-1) ^ (s + 2) * ((q ^ (t + 3) + q + 1) * g1 + (q ^ (t + 2) + q + 1) * g2)
      - (q ^ (t + 3) + q + 1) * (q * (q ^ (t + 1) + 1)) * b1 + (q ^ (t + 2) + q + 1) * b2

private theorem star (q : K) (_h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (v : ℕ → K) (N : ℕ)
    (hv : ∀ j, N < j → v j = 0) (t : ℕ) (ht : 1 ≤ t) :
    ro q (t + 1) * (q * (q ^ t + 1) * (∑ s ∈ Finset.range (N + 1), v s * Gm q s t)
        - ∑ s ∈ Finset.range (N + 1), v s * Gm q s (t + 1))
      + ro q t * (q * (q * q ^ t + 1) * (∑ s ∈ Finset.range (N + 1), v s * Gm q s (t + 1))
        - ∑ s ∈ Finset.range (N + 1), v s * Gm q s (t + 2))
      = loc q v t - UU q v N t := by
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hs : ∀ j, v j = ∑ s ∈ Finset.range (N + 1), v s * (if s = j then 1 else 0) := by
    intro j
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact hv j (by omega)
  have hl : loc q v (t + 1) = ∑ s ∈ Finset.range (N + 1),
      v s * loc q (fun j => if s = j then 1 else 0) (t + 1) := by
    simp only [loc]
    rw [hs (t + 1), hs (t + 1 + 1), hs (t + 1 + 2), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hl]
  simp only [UU, SS, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  linear_combination v s * pC_star_row q h1 s t

/-! ### Nondegeneracy -/

private theorem pC_kap_poly_aux (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) :
    ∀ s t, s + t = n → ∃ p : Polynomial ℤ,
      kap q (q ^ (t + 1)) (s + 1) = q ^ (s + t + 2) * Polynomial.aeval q p := by
  induction n with
  | zero =>
    intro s t hst
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    exact ⟨1, by simp only [kap, map_one]; ring⟩
  | succ n ih =>
    intro s t hst
    match s, hst with
    | 0, _ => exact ⟨1, by simp only [kap, map_one]; ring⟩
    | s + 1, hst =>
      obtain ⟨p1, e1⟩ := ih s t (by omega)
      obtain ⟨p2, e2⟩ := ih t s (by omega)
      refine ⟨p1 + Polynomial.X ^ (s + 1) * p2, ?_⟩
      rw [pC_kap_pascal q h1 t s, e1, e2]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X]
      ring

/-- The polynomial `X ^ (t + 1) + X + 1`. -/
private noncomputable def pC_roP (t : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (t + 1) + Polynomial.X + 1

/-- The scaled matrix of the second-order relations. -/
private noncomputable def pC_A (p : ℕ → ℕ → Polynomial ℤ) (i j : ℕ) : Polynomial ℤ :=
  pC_roP (i + 2) * (1 + Polynomial.X ^ (i + 1)) * (if j = i then 1 else 0)
    - (pC_roP (i + 2) * (Polynomial.X + Polynomial.X ^ (i + 2)) + pC_roP (i + 1)) *
      (if j = i + 1 then 1 else 0)
    + Polynomial.X * pC_roP (i + 1) * (if j = i + 2 then 1 else 0)
    - Polynomial.X ^ (2 * j + i + 3) *
      (pC_roP (i + 2) * p j i + Polynomial.X ^ 2 * pC_roP (i + 1) * p j (i + 1))

private theorem pC_A_eval (p : ℕ → ℕ → Polynomial ℤ) (i j : ℕ) :
    Polynomial.eval 0 (pC_A p i j) =
      (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0) := by
  unfold pC_A pC_roP
  split_ifs <;> first | omega | simp

private theorem pC_det_ne (p : ℕ → ℕ → Polynomial ℤ) (N : ℕ) :
    (Matrix.of fun i j : Fin N => pC_A p i j).det ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.evalRingHom 0) h
  rw [RingHom.map_det, map_zero, Matrix.det_of_isUpperTriangular] at h2
  · simp [pC_A_eval] at h2
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    have e1 : ¬ (j : ℕ) = i := by omega
    have e2 : ¬ (j : ℕ) = i + 1 := by omega
    simp [pC_A_eval, e1, e2]

private theorem pC_A_entry (q : K) (p : ℕ → ℕ → Polynomial ℤ)
    (hp : ∀ s t, kap q (q ^ (t + 1)) (s + 1) = q ^ (s + t + 2) * Polynomial.aeval q (p s t))
    (i j : ℕ) :
    q ^ (i + 2) * Polynomial.aeval q (pC_A p i j) =
      q ^ (j + 1) * (loc q (fun k => if j + 1 = k then 1 else 0) (i + 1) -
        q * q ^ (i + 1) * (ro q (i + 2) * kap q (q ^ (i + 1)) (j + 1)
          + q * ro q (i + 1) * kap q (q ^ (i + 2)) (j + 1))) := by
  have e0 : (if j = i then 1 else 0 : K) * q ^ i = (if j = i then 1 else 0) * q ^ j := by
    split_ifs with h
    · rw [h]
    · simp
  have e1 : (if j = i + 1 then 1 else 0 : K) * q ^ (i + 1) =
      (if j = i + 1 then 1 else 0) * q ^ j := by
    split_ifs with h
    · rw [h]
    · simp
  have e2 : (if j = i + 2 then 1 else 0 : K) * q ^ (i + 2) =
      (if j = i + 2 then 1 else 0) * q ^ j := by
    split_ifs with h
    · rw [h]
    · simp
  rw [hp j i, hp j (i + 1)]
  simp only [pC_A, pC_roP, loc, ro, map_add, map_sub, map_mul, map_pow, map_one,
    Polynomial.aeval_X, apply_ite (Polynomial.aeval q), map_zero, Nat.add_right_cancel_iff,
    show i + 1 + 2 = i + 2 + 1 from rfl]
  linear_combination q ^ 2 * (q ^ (i + 3) + q + 1) * (1 + q ^ (i + 1)) * e0
    - q * ((q ^ (i + 3) + q + 1) * (q + q ^ (i + 2)) + (q ^ (i + 2) + q + 1)) * e1
    + q * (q ^ (i + 2) + q + 1) * e2

private theorem nondeg (q : K) (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0) (N : ℕ)
    (v : ℕ → K) (hv : ∀ j, N < j → v j = 0)
    (h : ∀ t, 1 ≤ t → t ≤ N → loc q v t = UU q v N t) : ∀ j, 1 ≤ j → v j = 0 := by
  have h0 : q ≠ 0 := by simpa using hq Polynomial.X Polynomial.X_ne_zero
  have h1 : ∀ k, 0 < k → q ^ k ≠ 1 := by
    intro k hk e
    refine hq (Polynomial.X ^ k - 1) ?_ (by simp [e])
    intro e'
    have := congrArg (Polynomial.eval 0) e'
    simp [hk.ne'] at this
  choose p hp using fun s t => pC_kap_poly_aux q h1 (s + t) s t rfl
  set A : Matrix (Fin N) (Fin N) (Polynomial ℤ) := Matrix.of fun i j : Fin N => pC_A p i j with hA
  set u : Fin N → K := fun j => (q ^ (j.1 + 1))⁻¹ * v (j.1 + 1) with hu
  have hvu : ∀ j : Fin N, v (j.1 + 1) = q ^ (j.1 + 1) * u j := by
    intro j
    rw [hu, mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
  have hs : ∀ k, v (k + 1) = ∑ j : Fin N, v (j.1 + 1) * (if j.1 + 1 = k + 1 then 1 else 0) := by
    intro k
    rw [← Finset.sum_range fun j => v (j + 1) * (if j + 1 = k + 1 then 1 else 0)]
    simp only [Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hv _ (by omega)
  have hS : ∀ T, SS q v N T = ∑ j : Fin N, v (j.1 + 1) * kap q T (j.1 + 1) := by
    intro T
    rw [SS, Finset.sum_range_succ', ← Finset.sum_range fun j => v (j + 1) * kap q T (j + 1)]
    simp [kap]
  have hmul : (A.map (Polynomial.aeval q)).mulVec u = 0 := by
    funext i
    have hi := h (i.1 + 1) (by omega) i.2
    rw [← sub_eq_zero] at hi
    have key : loc q v (i.1 + 1) - UU q v N (i.1 + 1) =
        q ^ (i.1 + 2) * ∑ j : Fin N, Polynomial.aeval q (pC_A p i j) * u j := by
      have hl : loc q v (i.1 + 1) = ∑ j : Fin N,
          v (j.1 + 1) * loc q (fun k => if j.1 + 1 = k then 1 else 0) (i.1 + 1) := by
        simp only [loc]
        rw [hs i.1, hs (i.1 + 1), show i.1 + 1 + 2 = i.1 + 2 + 1 from rfl, hs (i.1 + 2),
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      rw [hl, UU, hS, hS]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvu j]
      linear_combination -u j * pC_A_entry q p hp i.1 j.1
    rw [key] at hi
    simpa [Matrix.mulVec, dotProduct, hA] using
      (mul_eq_zero.1 hi).resolve_left (pow_ne_zero _ h0)
  have hdet : (A.map (Polynomial.aeval q)).det ≠ 0 := by
    have e : (A.map (Polynomial.aeval q)).det = Polynomial.aeval q A.det :=
      (AlgHom.map_det (Polynomial.aeval q) A).symm
    rw [e]
    exact hq _ (pC_det_ne p N)
  have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro j hj
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  by_cases hjN : j < N
  · rw [hvu ⟨j, hjN⟩, hu0, Pi.zero_apply, mul_zero]
  · exact hv _ (by omega)

end Skew

section VectorC

/-! ### The explicit kernel vectors -/

variable {K : Type*} [Field K]

/-- Coefficient of `y_j` in the source term of the recurrence of `c`, at `J = q ^ j`. -/
private def pE_a (q L J : K) : K := (1 + 1 / q) + 2 / q * L - (1 + L / q) * J - (1 + L) * J ^ 2

/-- Coefficient of `y_{j+1}` in the source term of the recurrence of `c`, at `J = q ^ j`. -/
private def pE_b (q L J : K) : K := -(1 + 1 / q) - 2 / q * L + (1 + L) * J + (q + L) * J ^ 2

/-- Coefficient of the transform of `y` at `T`. -/
private def pE_al (q L T : K) : K :=
  (1 + q ^ 2 + (1 + q) * L) - (L + q) * T - q ^ 2 * (L + 1) * T ^ 2

/-- Coefficient of the transform of `y` at `q T`. -/
private def pE_be (q L T : K) : K :=
  -(1 + q ^ 2 + (1 + q) * L) / q + q ^ 2 * (L + 1) * T + q ^ 2 * (L + q) * T ^ 2

/-- Downward recursion from the top index. -/
private lemma pE_down (n : ℕ) (f : ℕ → K → K) :
    ∃ c : ℕ → K, (∀ j, n < j → c j = 0) ∧ ∀ j, j ≤ n → c j = f j (c (j + 1)) := by
  let g : ℕ → K := fun k => Nat.rec 0 (fun k x => f (n - k) x) k
  refine ⟨fun j => g (n + 1 - j), fun j hj => ?_, fun j hj => ?_⟩
  · have : n + 1 - j = 0 := by omega
    simp [this, g]
  · have h1 : n + 1 - j = (n - j) + 1 := by omega
    have h2 : n + 1 - (j + 1) = n - j := by omega
    have h3 : n - (n - j) = j := by omega
    simp only [h1, h2]
    change f (n - (n - j)) (g (n - j)) = _
    rw [h3]

/-- The ratio of `kap` at `q T` and `T`. -/
private lemma pE_kap_shift (q T : K) (hT : 1 - q * T ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s : ℕ) :
    kap q (q * T) (s + 1) = kap q T (s + 1) * (q * (1 - q ^ (s + 1) * T) / (1 - q * T)) := by
  induction s with
  | zero => simp only [kap]; field_simp; ring
  | succ s ih =>
    have h := sub_ne_zero.mpr (h1 (s + 1) (Nat.succ_pos s)).symm
    simp only [kap] at ih ⊢
    rw [ih]
    field_simp
    ring

/-- The local identity between `c` and `y`. -/
private lemma pE_local (q L : K) (h0 : q ≠ 0) (t : ℕ) (c y : ℕ → K) (h2 : q * q ^ t + 2 ≠ 0)
    (hc0 : (q ^ t + 2) * c (t + 1) - (q * q ^ t + 2) * (1 + q ^ t) * c t
      = pE_a q L (q ^ t) * y t + pE_b q L (q ^ t) * y (t + 1))
    (hc1 : (q * q ^ t + 2) * c (t + 2) - (q ^ 2 * q ^ t + 2) * (1 + q * q ^ t) * c (t + 1)
      = pE_a q L (q * q ^ t) * y (t + 1) + pE_b q L (q * q ^ t) * y (t + 2))
    (hy : ((q ^ 2 * q ^ t) ^ 2 - L * (q ^ 2 * q ^ t) + q) * y (t + 2)
      + q * ((q * q ^ t) ^ 2 - L * (q * q ^ t) + q) * y t
      = (L * (q ^ 2 * q ^ t) ^ 2 / q - 2 * L * (q ^ 2 * q ^ t) + q + q ^ 2) * y (t + 1)) :
    loc q c t = pE_al q L (q ^ t) * (y (t + 1) - y t)
      + pE_be q L (q ^ t) * (y (t + 2) - y (t + 1)) := by
  refine mul_left_cancel₀ h2 ?_
  have e1 : ro q (t + 1) = q ^ 2 * q ^ t + q + 1 := by simp only [ro]; ring
  have e0 : ro q t = q * q ^ t + q + 1 := by simp only [ro]; ring
  simp only [loc, e1, e0]
  simp only [pE_a, pE_b, pE_al, pE_be] at hc0 hc1 ⊢
  generalize q ^ t = J at *
  field_simp at hc0 hc1 hy ⊢
  linear_combination (-(q ^ 2 * J + q + 1) * q) * hc0 + (q * J + q + 1) * hc1
    + (q - 1) ^ 2 * hy

/-- The summation weight of `c`, for `x = kap q T s` and `X = q ^ s`. -/
private def pE_Om (q T x X : K) : K :=
  -(q ^ 2 * T * x * (1 - X * T) * ((q * T + q + 1) * (q * X) + 2 * q ^ 2 * T + q ^ 2 + q + 2)) /
    ((1 - q * T) * X * (X + 2) * (q * X + 2))

/-- The certificate of the recurrence of `y` at index `s + 1`. -/
private def pE_G1 (q T x X : K) : K :=
  x * (1 - X * T) * (q - X) * (q - 1) * T / ((1 - q * T) * X ^ 2 * (X + 2))

/-- The certificate of the recurrence of `y` at index `s + 2`. -/
private def pE_G2 (q T x X : K) : K :=
  x * (1 - X * T) * (1 - q * X * T) * (q - 1) * T / ((1 - q * T) * X ^ 2 * (q * X + 2))

/-- The boundary term of the telescoping sum, with `u = y_s` and `v = y_{s+1}`. -/
private def pE_F (q L T x X u v : K) : K :=
  pE_b q L X * pE_Om q T x X * v
    - pE_G1 q T x X * ((q * X) ^ 2 - L * (q * X) + q) * v
    + q * pE_G2 q T x X * ((q * X) ^ 2 - L * (q * X) + q) * u

set_option maxRecDepth 4000 in
/-- One step of the telescoping sum behind the transform of `c`. -/
private lemma pE_step (q L T J k y0 y1 y2 : K) (h0 : q ≠ 0) (hJ : J ≠ 0) (hT : 1 - q * T ≠ 0)
    (hJ1 : 1 - J ≠ 0) (h2 : J + 2 ≠ 0) (h3 : q * J + 2 ≠ 0) (h4 : q ^ 2 * J + 2 ≠ 0)
    (hy : ((q ^ 2 * J) ^ 2 - L * (q ^ 2 * J) + q) * y2 + q * ((q * J) ^ 2 - L * (q * J) + q) * y0
      = (L * (q ^ 2 * J) ^ 2 / q - 2 * L * (q ^ 2 * J) + q + q ^ 2) * y1)
    (k' : K) (hk : k' = k * (q * (1 - J * T) / (1 - J))) :
    pE_F q L T k' (q * J) y1 y2 - pE_F q L T k J y0 y1 =
      pE_Om q T k' (q * J) * (pE_a q L (q * J) * y1 + pE_b q L (q * J) * y2)
        - (pE_al q L T * k' + pE_be q L T * (k' * (q * (1 - q * J * T) / (1 - q * T)))) * y1 := by
  have key : pE_G1 q T k' (q * J) = pE_G2 q T k J := by
    simp only [pE_G1, pE_G2, hk]
    field_simp
  have key2 : pE_F q L T k' (q * J) y1 y2 - pE_F q L T k J y0 y1 =
      pE_b q L (q * J) * pE_Om q T k' (q * J) * y2 - pE_b q L J * pE_Om q T k J * y1
        + pE_G1 q T k J * ((q * J) ^ 2 - L * (q * J) + q) * y1
        + q * pE_G2 q T k' (q * J) * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q) * y1
        - pE_G2 q T k J *
          ((L * (q ^ 2 * J) ^ 2 / q - 2 * L * (q ^ 2 * J) + q + q ^ 2) * y1) := by
    rw [← hy]
    simp only [pE_F, key]
    ring
  have hsplit : pE_b q L J * pE_Om q T k J - pE_G1 q T k J * ((q * J) ^ 2 - L * (q * J) + q)
      - q * pE_G2 q T k' (q * J) * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q)
      + pE_G2 q T k J * (L * (q ^ 2 * J) ^ 2 / q - 2 * L * (q ^ 2 * J) + q + q ^ 2)
      + pE_Om q T k' (q * J) * pE_a q L (q * J)
      - (pE_al q L T * k' + pE_be q L T * (k' * (q * (1 - q * J * T) / (1 - q * T)))) = 0 := by
    simp only [pE_Om, pE_G1, pE_G2, hk, pE_a, pE_b, pE_al, pE_be]
    have h3' : q * (q * J) + 2 ≠ 0 := by rwa [← mul_assoc, ← sq]
    field_simp
    ring
  rw [key2]
  linear_combination (-y1) * hsplit

/-- The summation by parts for `c`, one step. -/
private lemma pE_parts (q T J k : K) (h0 : q ≠ 0) (hJ : J ≠ 0) (hT : 1 - q * T ≠ 0)
    (hJ1 : 1 - J ≠ 0) (h2 : J + 2 ≠ 0) (h3 : q * J + 2 ≠ 0) (h4 : q ^ 2 * J + 2 ≠ 0)
    (k' : K) (hk : k' = k * (q * (1 - J * T) / (1 - J))) :
    q * T * ((q ^ 2 * T + q + 1) * k' +
        q * (q * T + q + 1) * (k' * (q * (1 - q * J * T) / (1 - q * T)))) =
      (J + 2) * pE_Om q T k J - (q ^ 2 * J + 2) * (1 + q * J) * pE_Om q T k' (q * J) := by
  simp only [pE_Om, hk]
  have h3' : q * (q * J) + 2 ≠ 0 := by rwa [← mul_assoc, ← sq]
  field_simp
  ring

set_option maxRecDepth 4000 in
/-- The first partial sum. -/
private lemma pE_base (q L T c1 c2 y1 y2 : K) (h0 : q ≠ 0) (hT : 1 - q * T ≠ 0)
    (h3 : q + 2 ≠ 0) (h4 : q ^ 2 + 2 ≠ 0)
    (hc : (q + 2) * c2 - (q ^ 2 + 2) * (1 + q) * c1 = pE_a q L q * y1 + pE_b q L q * y2) :
    c1 * (q * T * ((q ^ 2 * T + q + 1) * (q * T) + q * (q * T + q + 1) * (q * (q * T)))) =
      (pE_al q L T * (q * T) + pE_be q L T * (q * (q * T))) * y1
        + pE_F q L T (q * T) q y1 y2 - (q + 2) * pE_Om q T (q * T) q * c2 := by
  have e : (q + 2) * pE_Om q T (q * T) q * c2 = pE_Om q T (q * T) q *
      ((q ^ 2 + 2) * (1 + q) * c1 + (pE_a q L q * y1 + pE_b q L q * y2)) := by
    rw [← hc]; ring
  rw [e]
  have h4' : q * q + 2 ≠ 0 := by rwa [← sq]
  simp only [pE_F, pE_Om, pE_G1, pE_G2, pE_a, pE_b, pE_al, pE_be]
  field_simp
  ring

/-- The transform of `c` in terms of the transform of `y`. -/
private lemma pE_transform (q L T : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1)
    (h2 : ∀ k, q ^ k + 2 ≠ 0) (hT : 1 - q * T ≠ 0) (c y : ℕ → K)
    (hc : ∀ j, 1 ≤ j → (q ^ j + 2) * c (j + 1) - (q * q ^ j + 2) * (1 + q ^ j) * c j
      = pE_a q L (q ^ j) * y j + pE_b q L (q ^ j) * y (j + 1))
    (hy : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - L * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - L * (q * q ^ j) + q) * y j
      = (L * (q ^ 2 * q ^ j) ^ 2 / q - 2 * L * (q ^ 2 * q ^ j) + q + q ^ 2) * y (j + 1))
    (N : ℕ) :
    q * T * ((q ^ 2 * T + q + 1) * SS q c (N + 1) T + q * (q * T + q + 1) * SS q c (N + 1) (q * T))
      = pE_al q L T * SS q y (N + 1) T + pE_be q L T * SS q y (N + 1) (q * T)
        + pE_F q L T (kap q T (N + 1)) (q ^ (N + 1)) (y (N + 1)) (y (N + 2))
        - (q ^ (N + 1) + 2) * pE_Om q T (kap q T (N + 1)) (q ^ (N + 1)) * c (N + 2) := by
  induction N with
  | zero =>
    have hb := pE_base q L T (c 1) (c 2) (y 1) (y 2) h0 hT (by simpa using h2 1) (h2 2)
      (by have := hc 1 le_rfl; simp only [pow_one, one_add_one_eq_two] at this
          rw [← this]; ring)
    simp only [SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, pow_one, zero_add]
    linear_combination hb
  | succ N ih =>
    have hJ1 : 1 - q ^ (N + 1) ≠ 0 := sub_ne_zero.mpr (h1 (N + 1) (Nat.succ_pos N)).symm
    have a3 : q * q ^ (N + 1) + 2 ≠ 0 := by
      have := h2 (N + 2); rwa [pow_succ' q (N + 1)] at this
    have a4 : q ^ 2 * q ^ (N + 1) + 2 ≠ 0 := by
      have := h2 (2 + (N + 1)); rwa [pow_add q 2] at this
    have hk : kap q T (N + 1 + 1) =
        kap q T (N + 1) * (q * (1 - q ^ (N + 1) * T) / (1 - q ^ (N + 1))) := rfl
    have s1 := pE_step q L T (q ^ (N + 1)) (kap q T (N + 1)) (y (N + 1)) (y (N + 2)) (y (N + 3))
      h0 (pow_ne_zero _ h0) hT hJ1 (h2 _) a3 a4 (hy (N + 1) (Nat.succ_pos N)) _ hk
    have s2 := pE_parts q T (q ^ (N + 1)) (kap q T (N + 1)) h0 (pow_ne_zero _ h0) hT hJ1 (h2 _)
      a3 a4 _ hk
    have hs := pE_kap_shift q T hT h1 (N + 1)
    have hc' := hc (N + 2) (by omega)
    simp only [SS] at ih ⊢
    rw [Finset.sum_range_succ _ (N + 1 + 1), Finset.sum_range_succ _ (N + 1 + 1),
      Finset.sum_range_succ _ (N + 1 + 1), Finset.sum_range_succ _ (N + 1 + 1), hs]
    rw [pow_succ' q (N + 1)] at hc' ⊢
    linear_combination ih + c (N + 2) * s2 - s1
      + pE_Om q T (kap q T (N + 1 + 1)) (q * q ^ (N + 1)) * hc'

/-- Both parts of the second-order relation are homogeneous. -/
private lemma pE_div (q K0 : K) (c : ℕ → K) (n t : ℕ) :
    loc q (fun j => c j / K0) t = loc q c t / K0 ∧
      UU q (fun j => c j / K0) n t = UU q c n t / K0 := by
  have hS : ∀ T, SS q (fun j => c j / K0) n T = SS q c n T / K0 := fun T => by
    simp only [SS, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · simp only [loc]; ring
  · simp only [UU, hS]; ring

/-- **The vector `c`.** The kernel vectors in explicit form, built from the vectors `y`. -/
private theorem partD2 (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h2 : ∀ k, q ^ k + 2 ≠ 0)
    (h3 : ∀ k, q ^ k + 1 ≠ 0) (n : ℕ) (hn : 2 ≤ n) (y : ℕ → K) (yn : y n = 1)
    (y0 : ∀ j, n < j → y j = 0)
    (hy : ∀ j, 1 ≤ j → PP q n (q ^ (j + 2)) * y (j + 2) + q * PP q n (q ^ (j + 1)) * y j
          = mi q n (q ^ (j + 2)) * y (j + 1))
    (hL : ∀ t, 1 ≤ t → t < n → SS q y n (q ^ t) = y (t + 1) - y t)
    (hE : SS q y n (q ^ n) = EE q n - 1)
    (hE' : SS q y n (q ^ (n + 1)) =
        q ^ 2 * q ^ n * (1 - q ^ n) / ((1 - q) * (1 + q * q ^ n)) * EE q n) :
    ∃ c : ℕ → K, c n = 1 ∧ c (n - 1) = ct q n ∧ (∀ j, n < j → c j = 0) ∧
      (∀ t, 1 ≤ t → t + 2 ≤ n → loc q c t = UU q c n t) ∧
      loc q c (n - 1) - UU q c n (n - 1) = -(ro q (n - 1) * RR q n) ∧
      loc q c n - UU q c n n =
        (ro q n * (q * (q * q ^ n + 1) + ct q (n + 2)) - ro q (n + 1)) * RR q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set L := lm q (m + 1) with hLdef
  obtain ⟨c, c0, hc⟩ := pE_down (m + 1) (fun j x => ((q ^ j + 2) * x -
    (pE_a q L (q ^ j) * y j + pE_b q L (q ^ j) * y (j + 1))) / ((q * q ^ j + 2) * (1 + q ^ j)))
  have d1 : ∀ j, q * q ^ j + 2 ≠ 0 := fun j => by have := h2 (j + 1); rwa [pow_succ'] at this
  have d2 : ∀ j, 1 + q ^ j ≠ 0 := fun j => by have := h3 j; rwa [add_comm] at this
  have hc' : ∀ j, 1 ≤ j → (q ^ j + 2) * c (j + 1) - (q * q ^ j + 2) * (1 + q ^ j) * c j
      = pE_a q L (q ^ j) * y j + pE_b q L (q ^ j) * y (j + 1) := by
    intro j hj
    by_cases h : j ≤ m + 1
    · rw [hc j h, mul_div_cancel₀ _ (mul_ne_zero (d1 j) (d2 j))]; ring
    · rw [c0 j (by omega), c0 (j + 1) (by omega), y0 j (by omega), y0 (j + 1) (by omega)]; ring
  have hy' : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - L * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - L * (q * q ^ j) + q) * y j
      = (L * (q ^ 2 * q ^ j) ^ 2 / q - 2 * L * (q ^ 2 * q ^ j) + q + q ^ 2) * y (j + 1) := by
    intro j hj
    have := hy j hj
    simp only [PP, mi, ← hLdef] at this
    have e1 : q ^ (j + 1) = q * q ^ j := pow_succ' q j
    have e2 : q ^ (j + 2) = q ^ 2 * q ^ j := by ring
    rwa [e1, e2] at this
  -- the difference of the local and the nonlocal part
  have hdiff : ∀ t, 1 ≤ t → loc q c t - UU q c (m + 1) t =
      pE_al q L (q ^ t) * (y (t + 1) - y t - SS q y (m + 1) (q ^ t))
      + pE_be q L (q ^ t) * (y (t + 2) - y (t + 1) - SS q y (m + 1) (q ^ (t + 1))) := by
    intro t ht
    have hT : 1 - q * q ^ t ≠ 0 := by
      rw [← pow_succ']; exact sub_ne_zero.mpr (h1 (t + 1) (Nat.succ_pos t)).symm
    have l1 := pE_local q L h0 t c y (d1 t) (hc' t ht) (by
      have := hc' (t + 1) (by omega)
      have e2 : q * (q * q ^ t) = q ^ 2 * q ^ t := by ring
      rwa [pow_succ' q t, e2] at this) (hy' t ht)
    have l2 := pE_transform q L (q ^ t) h0 h1 h2 hT c y hc' hy' m
    rw [c0 (m + 2) (by omega), y0 (m + 2) (by omega)] at l2
    have hP : (q * q ^ (m + 1)) ^ 2 - L * (q * q ^ (m + 1)) + q = 0 := by
      have := pow_ne_zero (m + 1) h0
      rw [hLdef]; simp only [lm]; field_simp; ring
    have hF : pE_F q L (q ^ t) (kap q (q ^ t) (m + 1)) (q ^ (m + 1)) (y (m + 1)) 0 = 0 := by
      simp only [pE_F, hP]; ring
    rw [hF] at l2
    have e1 : ro q (t + 1) = q ^ 2 * q ^ t + q + 1 := by simp only [ro]; ring
    have e0 : ro q t = q * q ^ t + q + 1 := by simp only [ro]; ring
    rw [l1]
    simp only [UU, e1, e0, pow_succ' q t]
    linear_combination -l2
  have hM : q ^ (m + 1) = q * q ^ m := pow_succ' q m
  have hm : (q : K) ^ m ≠ 0 := pow_ne_zero m h0
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (h1 1 one_pos).symm)
  have hKK : q * (q ^ (m + 1)) ^ 3 - 1 ≠ 0 := by
    have := sub_ne_zero.mpr (h1 (1 + (m + 1) * 3) (by omega))
    rwa [pow_add, pow_one, pow_mul] at this
  have hM1 := h3 (m + 1)
  have cn : c (m + 1) = (q * (q ^ (m + 1)) ^ 3 - 1) / (q * q ^ (m + 1) * (q ^ (m + 1) + 1)) := by
    rw [hc (m + 1) le_rfl, c0 (m + 1 + 1) (by omega), yn, y0 (m + 1 + 1) (by omega)]
    have a1 := d1 (m + 1)
    have a2 := d2 (m + 1)
    have hM0 := pow_ne_zero (m + 1) h0
    rw [hLdef]
    simp only [pE_a, pE_b, lm]
    clear hE hE' hdiff hc hc' hy'
    generalize q ^ (m + 1) = M at *
    have a1' : 2 + M * q ≠ 0 := by rwa [add_comm, mul_comm M q]
    rw [div_eq_div_iff (mul_ne_zero a1 a2) (mul_ne_zero (mul_ne_zero h0 hM0) hM1)]
    field_simp
    ring
  have hm1 : 1 ≤ m := by omega
  have cK : c (m + 1) ≠ 0 := by
    rw [cn]
    exact div_ne_zero hKK (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero _ h0)) hM1)
  -- the two top values of `y`
  have hPm : q * (((q ^ (m + 1)) ^ 2 - L * q ^ (m + 1) + q) * y m) =
      L * (q * q ^ (m + 1)) ^ 2 / q - 2 * L * (q * q ^ (m + 1)) + q + q ^ 2 := by
    have := hy m hm1
    rw [y0 (m + 2) (by omega), yn, pow_succ' q (m + 1)] at this
    simp only [PP, mi, ← hLdef] at this
    linear_combination this
  have hM2 : 1 - (q ^ (m + 1)) ^ 2 ≠ 0 := by
    rw [← pow_mul]; exact sub_ne_zero.mpr (h1 _ (by omega)).symm
  have hM0 := pow_ne_zero (m + 1) h0
  have ym : y m = -(q * (q ^ (m + 1)) ^ 2 - q * q ^ (m + 1) - q + 1) /
      ((q - 1) * (q ^ (m + 1) + 1)) := by
    have hq1' : q - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
    have hp : (q ^ (m + 1)) ^ 2 - L * q ^ (m + 1) + q =
        (1 - (q ^ (m + 1)) ^ 2) * (q - 1) := by
      rw [hLdef]; simp only [lm]; field_simp; ring
    rw [hp] at hPm
    refine mul_left_cancel₀ (mul_ne_zero h0 (mul_ne_zero hM2 hq1')) ?_
    calc _ = q * ((1 - (q ^ (m + 1)) ^ 2) * (q - 1) * y m) := by ring
      _ = _ := hPm
      _ = _ := by rw [hLdef]; simp only [lm]; field_simp; ring
  have hE1 : loc q c m - UU q c (m + 1) m = -(pE_be q L (q ^ m) * EE q (m + 1)) := by
    rw [hdiff m hm1, hL m hm1 (by omega), hE, yn, y0 (m + 2) (by omega)]; ring
  have hE2 : loc q c (m + 1) - UU q c (m + 1) (m + 1) =
      -(pE_al q L (q ^ (m + 1)) * EE q (m + 1) + pE_be q L (q ^ (m + 1)) *
        (q ^ 2 * q ^ (m + 1) * (1 - q ^ (m + 1)) / ((1 - q) * (1 + q * q ^ (m + 1))) *
          EE q (m + 1))) := by
    rw [hdiff (m + 1) (by omega), hE, hE', yn, y0 (m + 1 + 1) (by omega),
      y0 (m + 1 + 2) (by omega)]
    ring
  have cm : c m = ((q ^ m + 2) * c (m + 1) -
      (pE_a q L (q ^ m) * y m + pE_b q L (q ^ m))) / ((q * q ^ m + 2) * (1 + q ^ m)) := by
    rw [hc m (by omega), yn, mul_one]
  have hqM : 1 + q * q ^ (m + 1) ≠ 0 := by
    have := h3 (m + 2); rw [pow_succ' q (m + 1)] at this; rwa [add_comm]
  have hqm := d2 m
  have hqm2 := d1 m
  have hqM3 : 1 + q ^ 2 * q ^ (m + 1) ≠ 0 := by
    have := h3 (2 + (m + 1)); rw [pow_add q 2] at this; rwa [add_comm]
  have hq1' : q - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have r1 : c m / c (m + 1) = ct q (m + 1) := by
    rw [cm, cn, ym, hLdef]
    simp only [ct, lm, pE_a, pE_b, hM] at hKK hM1 ⊢
    clear hE1 hE2 cm hPm ym cn hE hE' hdiff hc hc' hy hy' hL
    generalize q ^ m = J at *
    have hs : q + q * J ≠ 0 := by
      have := mul_ne_zero h0 hqm; rwa [mul_add, mul_one] at this
    have e1 : J * q + 2 ≠ 0 := by rwa [mul_comm J]
    have e2 : J * q + 1 ≠ 0 := by rwa [mul_comm J]
    rw [div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hqm2 hqm)
      (div_ne_zero hKK (mul_ne_zero (mul_ne_zero h0 (mul_ne_zero h0 hm)) hM1)))
      (mul_ne_zero hq1' hs)]
    field_simp
    ring
  have r2 : pE_be q L (q ^ m) * EE q (m + 1) / c (m + 1) = ro q m * RR q (m + 1) := by
    rw [cn, hLdef]
    simp only [ro, RR, lm, pE_be, hM] at hKK hM1 ⊢
    generalize EE q (m + 1) = E
    clear hE1 hE2 cm hPm ym cn hE hE' hdiff hc hc' hy hy' hL
    generalize q ^ m = J at *
    rw [div_eq_iff (div_ne_zero hKK (mul_ne_zero (mul_ne_zero h0 (mul_ne_zero h0 hm)) hM1))]
    have e2 : J * q + 1 ≠ 0 := by rwa [mul_comm J]
    have e3 : q ^ 4 * J ^ 3 - 1 ≠ 0 := by
      have : q * (q * J) ^ 3 - 1 = q ^ 4 * J ^ 3 - 1 := by ring
      rwa [this] at hKK
    field_simp
    ring
  have r3 : (pE_al q L (q ^ (m + 1)) * EE q (m + 1) + pE_be q L (q ^ (m + 1)) *
        (q ^ 2 * q ^ (m + 1) * (1 - q ^ (m + 1)) / ((1 - q) * (1 + q * q ^ (m + 1))) *
          EE q (m + 1))) / c (m + 1) =
      -((ro q (m + 1) * (q * (q * q ^ (m + 1) + 1) + ct q (m + 1 + 2)) - ro q (m + 1 + 1))
        * RR q (m + 1)) := by
    rw [cn, hLdef]
    simp only [ro, RR, lm, pE_al, pE_be, ct]
    have e3 : q ^ (m + 1 + 2) = q ^ 2 * q ^ (m + 1) := by ring
    have e5 : q ^ (m + 1 + 1) = q * q ^ (m + 1) := by ring
    have e7 : q + q ^ 2 * q ^ (m + 1) ≠ 0 := by
      have := mul_ne_zero h0 hqM
      rwa [mul_add, mul_one, ← mul_assoc, ← sq] at this
    rw [e3, e5]
    generalize EE q (m + 1) = E
    clear hE1 hE2 cm hPm ym cn hE hE' hdiff hc hc' hy hy' hL
    generalize q ^ (m + 1) = M at *
    rw [div_eq_iff (div_ne_zero hKK (mul_ne_zero (mul_ne_zero h0 hM0) hM1))]
    field_simp
    ring
  refine ⟨fun j => c j / c (m + 1), div_self cK, ?_, fun j hj => ?_, fun t ht1 ht2 => ?_, ?_, ?_⟩
  · simpa using r1
  · simp [c0 j hj]
  · rw [(pE_div q _ c (m + 1) t).1, (pE_div q _ c (m + 1) t).2]
    congr 1
    refine sub_eq_zero.mp ?_
    have ha := hL (t + 1) (by omega) (by omega)
    rw [hdiff t ht1, hL t ht1 (by omega), ha]
    ring
  · rw [(pE_div q _ c (m + 1) _).1, (pE_div q _ c (m + 1) _).2, ← sub_div, Nat.add_sub_cancel,
      hE1, neg_div, r2]
  · rw [(pE_div q _ c (m + 1) _).1, (pE_div q _ c (m + 1) _).2, ← sub_div, hE2, neg_div, r3,
      neg_neg]

end VectorC

section VectorY

/-! ### The vectors `y` -/

variable {K : Type*} [Field K]

/-- Downward recursion of order two from the top index. -/
private lemma pD_down (n : ℕ) (f : ℕ → K → K → K) :
    ∃ y : ℕ → K, y n = 1 ∧ (∀ j, n < j → y j = 0) ∧
      ∀ j, j < n → y j = f j (y (j + 1)) (y (j + 2)) := by
  let g : ℕ → K × K := fun k => Nat.rec (1, 0) (fun k x => (f (n - k - 1) x.1 x.2, x.1)) k
  refine ⟨fun j => if j ≤ n then (g (n - j)).1 else 0, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp [g]
  · simp [not_le.mpr hj]
  · have h1 : n - j = (n - (j + 1)) + 1 := by omega
    have h3 : n - (n - (j + 1)) - 1 = j := by omega
    have h4 : (g (n - (j + 1))).2 = if j + 2 ≤ n then (g (n - (j + 2))).1 else 0 := by
      by_cases h : j + 2 ≤ n
      · have h5 : n - (j + 1) = (n - (j + 2)) + 1 := by omega
        simp only [h, ite_true, h5]
        rfl
      · have h5 : n - (j + 1) = 0 := by omega
        simp only [h, ite_false, h5]
        rfl
    have h6 : j + 1 ≤ n := hj
    simp only [hj.le, h6, ite_true, ← h4]
    rw [h1]
    change f (n - (n - (j + 1)) - 1) _ _ = _
    rw [h3]

/-- Uniqueness for the downward recursion. -/
private lemma pD_unique (n : ℕ) (f : ℕ → K → K → K) (y z : ℕ → K) (h1 : y n = z n)
    (hy : ∀ j, n < j → y j = 0) (hz : ∀ j, n < j → z j = 0) (a : ℕ)
    (hy' : ∀ j, a ≤ j → j < n → y j = f j (y (j + 1)) (y (j + 2)))
    (hz' : ∀ j, a ≤ j → j < n → z j = f j (z (j + 1)) (z (j + 2))) :
    ∀ j, a ≤ j → y j = z j := by
  have key : ∀ k j, a ≤ j → n ≤ j + k → y j = z j ∧ y (j + 1) = z (j + 1) := by
    intro k
    induction k with
    | zero =>
      intro j _ hj
      refine ⟨?_, by rw [hy _ (by omega), hz _ (by omega)]⟩
      rcases Nat.eq_or_lt_of_le hj with h | h
      · rw [add_zero] at h; rw [← h, h1]
      · rw [hy _ (by omega), hz _ (by omega)]
    | succ k ih =>
      intro j ha hj
      have h := ih (j + 1) (by omega) (by omega)
      refine ⟨?_, h.1⟩
      by_cases hjn : j < n
      · rw [hy' j ha hjn, hz' j ha hjn, h.1, h.2]
      · rcases Nat.eq_or_lt_of_le (not_lt.mp hjn) with h | h
        · rw [← h, h1]
        · rw [hy _ h, hz _ h]
  exact fun j hj => (key n j hj (by omega)).1

private lemma pD_PP (q : K) (h0 : q ≠ 0) (n j : ℕ) :
    PP q n (q ^ j) = (q ^ (j + n) - 1) * (q ^ j - q ^ (n + 1)) / q ^ n := by
  have := pow_ne_zero n h0
  simp only [PP, lm, pow_add, pow_one]
  field_simp
  ring

private lemma pD_PP_top (q : K) (h0 : q ≠ 0) (n : ℕ) : PP q n (q ^ (n + 1)) = 0 := by
  rw [pD_PP q h0]; simp

private lemma pD_pow_ne (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) {i j : ℕ} (h : i < j) :
    q ^ i - q ^ j ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have : q ^ i - q ^ (i + k + 1) = q ^ i * (1 - q ^ (k + 1)) := by ring
  rw [this]
  exact mul_ne_zero (pow_ne_zero _ h0) (sub_ne_zero.mpr (h1 _ (Nat.succ_pos k)).symm)

private lemma pD_PP_ne (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n j : ℕ) (hj : 1 ≤ j)
    (hjn : j ≤ n) : PP q n (q ^ j) ≠ 0 := by
  rw [pD_PP q h0]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (h1 _ (by omega)))
    (pD_pow_ne q h0 h1 (by omega))) (pow_ne_zero _ h0)

/-- `kap` at `X` and at `q X`. -/
private lemma pD_kap_succ (q X : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (s : ℕ) :
    kap q X (s + 2) * (1 - q ^ (s + 1)) = kap q (q * X) (s + 1) * (1 - q * X) := by
  induction s with
  | zero =>
    have := sub_ne_zero.mpr (h1 1 one_pos).symm
    simp only [kap, zero_add, pow_one] at this ⊢; field_simp
  | succ s ih =>
    have a1 := sub_ne_zero.mpr (h1 (s + 1) (Nat.succ_pos s)).symm
    have a2 := sub_ne_zero.mpr (h1 (s + 2) (Nat.succ_pos _)).symm
    have e1 : kap q X (s + 1 + 2) =
        kap q X (s + 2) * (q * (1 - q ^ (s + 2) * X) / (1 - q ^ (s + 2))) := rfl
    have e2 : kap q (q * X) (s + 1 + 1) =
        kap q (q * X) (s + 1) * (q * (1 - q ^ (s + 1) * (q * X)) / (1 - q ^ (s + 1))) := rfl
    have e3 : kap q X (s + 2) = kap q (q * X) (s + 1) * (1 - q * X) / (1 - q ^ (s + 1)) := by
      rw [← ih, mul_div_cancel_right₀ _ a1]
    rw [e1, e2, e3]
    field_simp
    ring

/-- The left side of the `q`-difference equation for the transform, on one value. -/
private def pD_op (q L T u0 u1 u2 : K) : K :=
  q ^ 2 * (1 - L * T + q * T ^ 2) * u0 + (1 - L * (q ^ 2 * T) + q * (q ^ 2 * T) ^ 2) / q * u2
    + (-(1 + q) + L * (q + q ^ 2) * T - L * q ^ 3 * T ^ 2) * u1

/-- The boundary term of the telescoping sum, for `x = kap q (q ^ 2 T) (N - 1)`,
`x' = kap q (q ^ 2 T) N`, `X = q ^ N`, `u = y_N` and `v = y_{N+1}`. -/
private def pD_F (q L T x x' X u v : K) : K :=
  -(x * q ^ 3 * T ^ 2 / X ^ 2 * ((q * X) ^ 2 - L * (q * X) + q) * v)
    + q * (x' * q * T ^ 2 / X ^ 2) * ((q * X) ^ 2 - L * (q * X) + q) * u

/-- One summation step for the `q`-difference equation. -/
private lemma pD_rec_step (q L T J x : K) (h0 : q ≠ 0) (hJ : J ≠ 0) (a1 : 1 - J ≠ 0)
    (a2 : 1 - q * J ≠ 0) (k0 k1 k2 k3 k4 y0 y1 y2 : K)
    (e1 : k2 = x * (q * (1 - J * (q ^ 2 * T)) / (1 - J)))
    (e2 : k3 = k2 * (q * (1 - q * J * (q ^ 2 * T)) / (1 - q * J)))
    (e3 : k1 * (1 - q * J) = k2 * (1 - q * (q * T)))
    (e4 : k0 * (1 - q * J) = k4 * (1 - q * T)) (e5 : k4 * (1 - J) = x * (1 - q * (q * T)))
    (hy : ((q ^ 2 * (q * J)) ^ 2 - L * (q ^ 2 * (q * J)) + q) * y2
      + q * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q) * y0
      = (L * (q ^ 2 * (q * J)) ^ 2 / q - 2 * L * (q ^ 2 * (q * J)) + q + q ^ 2) * y1) :
    pD_F q L T k2 k3 (q * (q * J)) y1 y2 - pD_F q L T x k2 (q * J) y0 y1
      = pD_op q L T k0 k1 k3 * y1 := by
  have f4 : k4 = x * (1 - q * (q * T)) / (1 - J) := by rw [← e5, mul_div_cancel_right₀ _ a1]
  have f0 : k0 = k4 * (1 - q * T) / (1 - q * J) := by rw [← e4, mul_div_cancel_right₀ _ a2]
  have f1 : k1 = k2 * (1 - q * (q * T)) / (1 - q * J) := by
    rw [← e3, mul_div_cancel_right₀ _ a2]
  have key : -(k2 * q ^ 3 * T ^ 2 / (q * (q * J)) ^ 2 *
        (L * (q ^ 2 * (q * J)) ^ 2 / q - 2 * L * (q ^ 2 * (q * J)) + q + q ^ 2))
      + q * (k3 * q * T ^ 2 / (q * (q * J)) ^ 2) *
        ((q * (q * (q * J))) ^ 2 - L * (q * (q * (q * J))) + q)
      + x * q ^ 3 * T ^ 2 / (q * J) ^ 2 * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q)
      = pD_op q L T k0 k1 k3 := by
    simp only [pD_op, f0, f1, e2, f4, e1]
    field_simp
    ring
  have e : pD_F q L T k2 k3 (q * (q * J)) y1 y2 - pD_F q L T x k2 (q * J) y0 y1 =
      -(k2 * q ^ 3 * T ^ 2 / (q * (q * J)) ^ 2 *
        (((q ^ 2 * (q * J)) ^ 2 - L * (q ^ 2 * (q * J)) + q) * y2
          + q * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q) * y0))
      + q * (k3 * q * T ^ 2 / (q * (q * J)) ^ 2) *
        ((q * (q * (q * J))) ^ 2 - L * (q * (q * (q * J))) + q) * y1
      + x * q ^ 3 * T ^ 2 / (q * J) ^ 2 * ((q * (q * J)) ^ 2 - L * (q * (q * J)) + q) * y1 := by
    simp only [pD_F]
    field_simp
    ring
  rw [e, hy, ← key]
  ring

/-- The first partial sum of the `q`-difference equation. -/
private lemma pD_rec_base (q L T y1 y2 y3 : K) (h0 : q ≠ 0) (a1 : 1 - q ≠ 0)
    (hy : ((q ^ 2 * q) ^ 2 - L * (q ^ 2 * q) + q) * y3
      + q * ((q * q) ^ 2 - L * (q * q) + q) * y1
      = (L * (q ^ 2 * q) ^ 2 / q - 2 * L * (q ^ 2 * q) + q + q ^ 2) * y2) :
    pD_op q L T (q * T) (q * (q * T)) (q * (q ^ 2 * T)) * y1
      + pD_op q L T (q * T * (q * (1 - q * T) / (1 - q)))
        (q * (q * T) * (q * (1 - q * (q * T)) / (1 - q)))
        (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q))) * y2
      = pD_F q L T (q * (q ^ 2 * T)) (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q)))
        (q * q) y2 y3 := by
  have b1 : pD_op q L T (q * T) (q * (q * T)) (q * (q ^ 2 * T)) =
      q ^ 2 * T ^ 3 * (q * ((q * q) ^ 2 - L * (q * q) + q)) := by
    simp only [pD_op]; field_simp; ring
  have b2 : pD_op q L T (q * T * (q * (1 - q * T) / (1 - q)))
        (q * (q * T) * (q * (1 - q * (q * T)) / (1 - q)))
        (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q)))
      - q * (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q)) * q * T ^ 2 / (q * q) ^ 2) *
        ((q * (q * q)) ^ 2 - L * (q * (q * q)) + q) =
      -(q ^ 2 * T ^ 3 *
        (L * (q ^ 2 * q) ^ 2 / q - 2 * L * (q ^ 2 * q) + q + q ^ 2)) := by
    simp only [pD_op]; field_simp; ring
  have b3 : pD_F q L T (q * (q ^ 2 * T)) (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q)))
        (q * q) y2 y3 = -(q ^ 2 * T ^ 3 * (((q ^ 2 * q) ^ 2 - L * (q ^ 2 * q) + q) * y3))
      + q * (q * (q ^ 2 * T) * (q * (1 - q * (q ^ 2 * T)) / (1 - q)) * q * T ^ 2 / (q * q) ^ 2) *
        ((q * (q * q)) ^ 2 - L * (q * (q * q)) + q) * y2 := by
    simp only [pD_F]; field_simp
  rw [b3]
  linear_combination y1 * b1 + y2 * b2 + q ^ 2 * T ^ 3 * hy

/-- The `q`-difference equation for partial sums of the transform. -/
private lemma pD_rec_sum (q L T : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (y : ℕ → K)
    (hy : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - L * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - L * (q * q ^ j) + q) * y j
      = (L * (q ^ 2 * q ^ j) ^ 2 / q - 2 * L * (q ^ 2 * q ^ j) + q + q ^ 2) * y (j + 1)) (N : ℕ) :
    pD_op q L T (SS q y (N + 2) T) (SS q y (N + 2) (q * T)) (SS q y (N + 2) (q ^ 2 * T))
      = pD_F q L T (kap q (q ^ 2 * T) (N + 1)) (kap q (q ^ 2 * T) (N + 2)) (q * q ^ (N + 1))
        (y (N + 2)) (y (N + 3)) := by
  induction N with
  | zero =>
    have a1 : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (h1 1 one_pos).symm)
    have hb := pD_rec_base q L T (y 1) (y 2) (y 3) h0 a1 (by simpa using hy 1 le_rfl)
    simp only [SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, zero_add, pow_one]
    rw [← hb]
    simp only [pD_op]
    ring
  | succ N ih =>
    have a1 := sub_ne_zero.mpr (h1 (N + 1) (Nat.succ_pos N)).symm
    have a2 := sub_ne_zero.mpr (h1 (N + 2) (Nat.succ_pos _)).symm
    rw [pow_succ' q (N + 1)] at a2
    have hk := pD_rec_step q L T (q ^ (N + 1)) (kap q (q ^ 2 * T) (N + 1)) h0
      (pow_ne_zero _ h0) a1 a2 (kap q T (N + 3)) (kap q (q * T) (N + 3))
      (kap q (q ^ 2 * T) (N + 2)) (kap q (q ^ 2 * T) (N + 3)) (kap q (q * T) (N + 2))
      (y (N + 2)) (y (N + 3)) (y (N + 4)) rfl
      (by rw [← pow_succ' q (N + 1)]; rfl)
      (by
        have := pD_kap_succ q (q * T) h1 (N + 1)
        have e : q * (q * T) = q ^ 2 * T := by ring
        rw [pow_succ' q (N + 1), e] at this
        rw [e]
        exact this)
      (by
        have := pD_kap_succ q T h1 (N + 1)
        rwa [pow_succ' q (N + 1)] at this)
      (by
        have := pD_kap_succ q (q * T) h1 N
        have e : q * (q * T) = q ^ 2 * T := by ring
        rw [e] at this ⊢
        exact this)
      (by have := hy (N + 2) (by omega); rwa [pow_succ' q (N + 1)] at this)
    have hS : ∀ X, SS q y (N + 1 + 2) X = SS q y (N + 2) X + y (N + 3) * kap q X (N + 3) :=
      fun X => Finset.sum_range_succ _ _
    rw [pow_succ' q (N + 1), hS, hS, hS]
    have hlin : pD_op q L T (SS q y (N + 2) T + y (N + 3) * kap q T (N + 3))
        (SS q y (N + 2) (q * T) + y (N + 3) * kap q (q * T) (N + 3))
        (SS q y (N + 2) (q ^ 2 * T) + y (N + 3) * kap q (q ^ 2 * T) (N + 3)) =
      pD_op q L T (SS q y (N + 2) T) (SS q y (N + 2) (q * T)) (SS q y (N + 2) (q ^ 2 * T))
        + pD_op q L T (kap q T (N + 3)) (kap q (q * T) (N + 3)) (kap q (q ^ 2 * T) (N + 3))
          * y (N + 3) := by
      simp only [pD_op]; ring
    rw [hlin, ih, ← hk]
    ring

/-- The `q`-difference equation for the transform. -/
private lemma pD_rec (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) (y : ℕ → K)
    (y0 : ∀ j, n < j → y j = 0)
    (hy : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - lm q n * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - lm q n * (q * q ^ j) + q) * y j
      = (lm q n * (q ^ 2 * q ^ j) ^ 2 / q - 2 * lm q n * (q ^ 2 * q ^ j) + q + q ^ 2) * y (j + 1))
    (T : K) :
    pD_op q (lm q n) T (SS q y n T) (SS q y n (q * T)) (SS q y n (q ^ 2 * T)) = 0 := by
  have h := pD_rec_sum q (lm q n) T h0 h1 y hy n
  have hS : ∀ X, SS q y (n + 2) X = SS q y n X := fun X => by
    simp only [SS]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, y0 (n + 2) (by omega), y0 (n + 1) (by omega)]
    ring
  rw [hS, hS, hS, y0 (n + 2) (by omega), y0 (n + 3) (by omega)] at h
  rw [h]
  simp only [pD_F]; ring

private lemma pD_Pt (q : K) (n t : ℕ) :
    q * (1 - lm q n * q ^ t + q * (q ^ t) ^ 2) = PP q n (q ^ (t + 1)) := by
  simp only [PP]; ring

/-- The transform of `y` at `q ^ t`, below the top. -/
private lemma pD_low (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) (y : ℕ → K)
    (y0 : ∀ j, n < j → y j = 0)
    (hy : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - lm q n * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - lm q n * (q * q ^ j) + q) * y j
      = (lm q n * (q ^ 2 * q ^ j) ^ 2 / q - 2 * lm q n * (q ^ 2 * q ^ j) + q + q ^ 2) * y (j + 1)) :
    (∀ t, 1 ≤ t → pD_op q (lm q n) (q ^ t) (y (t + 1) - y t) (y (t + 2) - y (t + 1))
      (y (t + 3) - y (t + 2)) = 0) ∧
    ∀ t, 1 ≤ t → t < n → SS q y n (q ^ t) = y (t + 1) - y t := by
  have hrec := pD_rec q h0 h1 n y y0 hy
  have hd : ∀ t, 1 ≤ t → pD_op q (lm q n) (q ^ t) (y (t + 1) - y t) (y (t + 2) - y (t + 1))
      (y (t + 3) - y (t + 2)) = 0 := by
    intro t ht
    have a := hy t ht
    have b := hy (t + 1) (by omega)
    rw [pow_succ' q t] at b
    simp only [pD_op]
    field_simp at a b ⊢
    linear_combination (-q ^ 2) * a + b
  refine ⟨hd, ?_⟩
  have hPt : ∀ t, t < n → 1 - lm q n * q ^ t + q * (q ^ t) ^ 2 ≠ 0 := fun t ht h => by
    have := pD_Pt q n t
    rw [h, mul_zero] at this
    exact pD_PP_ne q h0 h1 n (t + 1) (by omega) (by omega) this.symm
  -- values at `q⁻¹` and `q⁻²`
  have k1 : ∀ s, kap q q⁻¹ (s + 2) = 0 := fun s => by
    have a := sub_ne_zero.mpr (h1 (s + 1) (Nat.succ_pos s)).symm
    have := pD_kap_succ q q⁻¹ h1 s
    rw [mul_inv_cancel₀ h0, sub_self, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_right a
  have k2 : ∀ s, kap q (q ^ 2)⁻¹ (s + 3) = 0 := fun s => by
    have a := sub_ne_zero.mpr (h1 (s + 2) (Nat.succ_pos _)).symm
    have := pD_kap_succ q (q ^ 2)⁻¹ h1 (s + 1)
    have e : q * (q ^ 2)⁻¹ = q⁻¹ := by field_simp
    rw [e, k1, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right a
  have hS : ∀ X, SS q y (n + 2) X = SS q y n X := fun X => by
    simp only [SS]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, y0 (n + 2) (by omega), y0 (n + 1) (by omega)]
    ring
  have v1 : SS q y n q⁻¹ = y 1 := by
    rw [← hS]
    simp only [SS]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp only [kap]; field_simp; ring
    · intro s _; rw [k1, mul_zero]
  have v2 : SS q y n (q ^ 2)⁻¹ = (y 1 - y 2) / q := by
    have a : 1 - q ^ 1 ≠ 0 := sub_ne_zero.mpr (h1 1 one_pos).symm
    rw [← hS]
    simp only [SS]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero]
    · simp only [kap, zero_add]; rw [pow_one] at a ⊢; field_simp; ring
    · intro s _; rw [k2, mul_zero]
  have r2 := hrec (q ^ 2)⁻¹
  have r1 := hrec q⁻¹
  have r0 := hrec 1
  have e1 : q * (q ^ 2)⁻¹ = q⁻¹ := by field_simp
  have e2 : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 h0)
  have e3 : q * q⁻¹ = 1 := mul_inv_cancel₀ h0
  have e4 : q ^ 2 * q⁻¹ = q := by field_simp
  rw [e1, e2, v1, v2] at r2
  rw [e3, e4, v1] at r1
  rw [mul_one, mul_one] at r0
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht1 htn
  obtain rfl | rfl | ⟨s, rfl⟩ : t = 1 ∨ t = 2 ∨ ∃ s, t = s + 3 := by
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨t - 3, by omega⟩)
  · have a0 := hPt 0 (by omega)
    have a1 := hPt 1 (by omega)
    rw [pow_one] at a1 ⊢
    rw [pow_zero] at a0
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (mul_ne_zero a0 a1))
    simp only [pD_op] at r1 r2
    field_simp at r1 r2 ⊢
    generalize lm q n = L at *
    linear_combination (1 - L + q) * r1 - ((1 + q) * (-1 + L) - q * L) * r2
  · have a2 := hPt 2 (by omega)
    have h1' := ih 1 (by omega) le_rfl (by omega)
    rw [pow_one] at h1'
    rw [h1'] at r0
    have a := hy 1 le_rfl
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left a2)
    simp only [pD_op] at r0 r2
    field_simp at r0 r2 a ⊢
    generalize lm q n = L at *
    linear_combination r0 - q ^ 2 * r2 - a
  · have i1 := ih (s + 1) (by omega) (by omega) (by omega)
    have i2 := ih (s + 2) (by omega) (by omega) (by omega)
    have r := hrec (q ^ (s + 1))
    have d := hd (s + 1) (by omega)
    have f1 : q * q ^ (s + 1) = q ^ (s + 2) := (pow_succ' q (s + 1)).symm
    have f2 : q ^ 2 * q ^ (s + 1) = q ^ (s + 3) := by ring
    have a3 := hPt (s + 3) (by omega)
    rw [f1, f2, i1, i2] at r
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left a3)
    simp only [pD_op, f2] at r d
    have : (1 - lm q n * q ^ (s + 3) + q * (q ^ (s + 3)) ^ 2) / q *
        (SS q y n (q ^ (s + 3)) - (y (s + 3 + 1) - y (s + 3))) = 0 := by
      linear_combination r - d
    rw [div_mul_eq_mul_div, div_eq_zero_iff] at this
    exact this.resolve_right h0

/-- The quadratic factor of `pD_A`. -/
private def pD_QA (q M X : K) : K :=
  X ^ 2 - 2 * (1 + 1 / q) / (M * (1 + M)) * X - (1 - 3 * M + M ^ 2) / (q * M ^ 4)

/-- The quadratic factor of `pD_B`. -/
private def pD_QB (M X : K) : K :=
  X ^ 2 - 2 * (1 / M - 1 + M) * X - (1 - 3 * M + M ^ 2) / M

/-- The ladder vector at `X = q ^ j`, for `u = y_j`, `v = y_{j+1}` and `M = q ^ n`. -/
private def pD_z (q M X u v : K) : K :=
  (-M * (X - M) * pD_QA q M X * u + (X - 1 / (q * M)) * pD_QB M X * v) / (X * (1 / M - X))

set_option maxRecDepth 4000 in
/-- The ladder vector satisfies the recurrence of index `n - 1`. -/
private lemma pD_z_rec (q M J y0 y1 y2 y3 : K) (h0 : q ≠ 0) (hM : M ≠ 0) (hJ : J ≠ 0)
    (hM1 : 1 + M ≠ 0)
    (a0 : 1 / M - J ≠ 0) (a1 : 1 / M - q * J ≠ 0) (a2 : 1 / M - q ^ 2 * J ≠ 0)
    (r1 : ((q ^ 2 * J) ^ 2 - (1 / M + q * M) * (q ^ 2 * J) + q) * y2
      + q * ((q * J) ^ 2 - (1 / M + q * M) * (q * J) + q) * y0
      = ((1 / M + q * M) * (q ^ 2 * J) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * J) + q
        + q ^ 2) * y1)
    (r2 : ((q ^ 2 * (q * J)) ^ 2 - (1 / M + q * M) * (q ^ 2 * (q * J)) + q) * y3
      + q * ((q * (q * J)) ^ 2 - (1 / M + q * M) * (q * (q * J)) + q) * y1
      = ((1 / M + q * M) * (q ^ 2 * (q * J)) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * (q * J)) + q
        + q ^ 2) * y2) :
    ((q ^ 2 * J) ^ 2 - (q / M + M) * (q ^ 2 * J) + q) * pD_z q M (q ^ 2 * J) y2 y3
      + q * ((q * J) ^ 2 - (q / M + M) * (q * J) + q) * pD_z q M J y0 y1
      = ((q / M + M) * (q ^ 2 * J) ^ 2 / q - 2 * (q / M + M) * (q ^ 2 * J) + q + q ^ 2)
        * pD_z q M (q * J) y1 y2 := by
  have b0 : 1 - M * J ≠ 0 := fun h => a0 (by field_simp; linear_combination h)
  have b1 : 1 - q * M * J ≠ 0 := fun h => a1 (by field_simp; linear_combination h)
  have b2 : 1 - q ^ 2 * M * J ≠ 0 := fun h => a2 (by field_simp; linear_combination h)
  have z : ∀ X u v, 1 - M * X ≠ 0 → X ≠ 0 → pD_z q M X u v =
      -M * (X - M) * pD_QA q M X * M / (X * (1 - M * X)) * u
        + (X - 1 / (q * M)) * pD_QB M X * M / (X * (1 - M * X)) * v := by
    intro X u v hX hX0
    have : 1 / M - X = (1 - M * X) / M := by field_simp
    simp only [pD_z, this]
    field_simp
  rw [z J y0 y1 b0 hJ, z (q * J) y1 y2 (by rwa [mul_left_comm, ← mul_assoc]) (mul_ne_zero h0 hJ),
    z (q ^ 2 * J) y2 y3 (by rwa [mul_left_comm, ← mul_assoc]) (mul_ne_zero (pow_ne_zero 2 h0) hJ)]
  have hM1' : M + 1 ≠ 0 := by rwa [add_comm]
  have b1' : q * M * J - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have c0 : 1 - J * M ≠ 0 := by rwa [mul_comm J]
  have c1 : J * q * M - 1 ≠ 0 := by rwa [mul_assoc, mul_comm J]
  have c1' : q * J * M - 1 ≠ 0 := by have := b1'; rwa [mul_right_comm q M J] at this
  have c2 : 1 - J * q * M ≠ 0 := by rwa [mul_assoc, mul_comm J]
  have c2' : 1 - q * J * M ≠ 0 := by have := b1; rwa [mul_right_comm q M J] at this
  have c3 : 1 - J * q ^ 2 * M ≠ 0 := by rwa [mul_assoc, mul_comm J]
  have c3' : 1 - q ^ 2 * J * M ≠ 0 := by have := b2; rwa [mul_right_comm (q ^ 2) M J] at this
  have k0 : q * ((q * J) ^ 2 - (q / M + M) * (q * J) + q) *
        (-M * (J - M) * pD_QA q M J * M / (J * (1 - M * J)))
      = M ^ 2 * pD_QA q M J * (q * J - M) / ((q * M * J - 1) * J) *
        (q * ((q * J) ^ 2 - (1 / M + q * M) * (q * J) + q)) := by
    generalize pD_QA q M J = Q
    field_simp
    ring
  have k3 : ((q ^ 2 * J) ^ 2 - (q / M + M) * (q ^ 2 * J) + q) *
        ((q ^ 2 * J - 1 / (q * M)) * pD_QB M (q ^ 2 * J) * M / (q ^ 2 * J * (1 - M * (q ^ 2 * J))))
      = pD_QB M (q ^ 2 * J) * (q * M * J - 1) / (q ^ 3 * J * (1 - q ^ 2 * M * J)) *
        ((q ^ 2 * (q * J)) ^ 2 - (1 / M + q * M) * (q ^ 2 * (q * J)) + q) := by
    generalize pD_QB M (q ^ 2 * J) = Q
    have : 1 - M * (q ^ 2 * J) = 1 - q ^ 2 * M * J := by ring
    rw [this]
    field_simp
    ring
  have k1 : q * ((q * J) ^ 2 - (q / M + M) * (q * J) + q) *
        ((J - 1 / (q * M)) * pD_QB M J * M / (J * (1 - M * J)))
      - ((q / M + M) * (q ^ 2 * J) ^ 2 / q - 2 * (q / M + M) * (q ^ 2 * J) + q + q ^ 2) *
        (-M * (q * J - M) * pD_QA q M (q * J) * M / (q * J * (1 - q * M * J)))
      = -(M ^ 2 * pD_QA q M J * (q * J - M) / ((q * M * J - 1) * J) *
          ((1 / M + q * M) * (q ^ 2 * J) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * J) + q + q ^ 2))
        + pD_QB M (q ^ 2 * J) * (q * M * J - 1) / (q ^ 3 * J * (1 - q ^ 2 * M * J)) *
          (q * ((q * (q * J)) ^ 2 - (1 / M + q * M) * (q * (q * J)) + q)) := by
    simp only [pD_QA, pD_QB]
    field_simp
    ring
  have k2 : ((q ^ 2 * J) ^ 2 - (q / M + M) * (q ^ 2 * J) + q) *
        (-M * (q ^ 2 * J - M) * pD_QA q M (q ^ 2 * J) * M / (q ^ 2 * J * (1 - q ^ 2 * M * J)))
      - ((q / M + M) * (q ^ 2 * J) ^ 2 / q - 2 * (q / M + M) * (q ^ 2 * J) + q + q ^ 2) *
        ((q * J - 1 / (q * M)) * pD_QB M (q * J) * M / (q * J * (1 - q * M * J)))
      = M ^ 2 * pD_QA q M J * (q * J - M) / ((q * M * J - 1) * J) *
          ((q ^ 2 * J) ^ 2 - (1 / M + q * M) * (q ^ 2 * J) + q)
        - pD_QB M (q ^ 2 * J) * (q * M * J - 1) / (q ^ 3 * J * (1 - q ^ 2 * M * J)) *
          ((1 / M + q * M) * (q ^ 2 * (q * J)) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * (q * J)) + q
            + q ^ 2) := by
    simp only [pD_QA, pD_QB]
    field_simp
    ring
  have m1 : 1 - M * (q * J) = 1 - q * M * J := by ring
  have m2 : 1 - M * (q ^ 2 * J) = 1 - q ^ 2 * M * J := by ring
  rw [m2] at k3
  rw [m1, m2]
  linear_combination y0 * k0 + y1 * k1 + y2 * k2 + y3 * k3
    + M ^ 2 * pD_QA q M J * (q * J - M) / ((q * M * J - 1) * J) * r1
    + pD_QB M (q ^ 2 * J) * (q * M * J - 1) / (q ^ 3 * J * (1 - q ^ 2 * M * J)) * r2

/-- Ratio of the transforms of the ladder vector and of `y` at `q T`, for `q T = M`. -/
private def pD_DD (q M : K) : K := (M - 1) * (q * M ^ 2 - 1) / (q * M ^ 2)

/-- The top value of the ladder vector. -/
private def pD_th (q M : K) : K :=
  (M ^ 3 - 1) * (q * M ^ 3 - 1) * (M ^ 3 - q) / (q * M ^ 2 * (M ^ 2 - q) * (M + 1) ^ 2)

/-- Coefficient of the transform of `y` at `T`, for `q T = M`. -/
private def pD_CC (q M : K) : K :=
  (pD_DD q M - pD_th q M) * ((q - 1) * (M + 1)) / (M * (q * M - 1))

/-- The linear factor of the ladder certificate, up to its denominator. -/
private def pD_hh (q M X : K) : K :=
  ((2 * q ^ 2 - (q ^ 3 + q ^ 2 - q) * M - (q ^ 2 + 3 * q) * M ^ 2 + (2 * q ^ 2 + q) * M ^ 3) / M
    + (-q + (q ^ 2 - q - 1) * M + (2 * q + 2) * M ^ 2 - (2 * q - 1) * M ^ 3 - M ^ 4) * X) /
    ((M - 1) * (q * M - 1) * (M ^ 2 - q))

/-- The boundary term of the ladder sum. -/
private def pD_G (q M k X u v : K) : K :=
  (X - 1 / (q * M)) * pD_QB M X * M / (X * (1 - X * M)) * k * v
    + k * (q - X) * M * pD_hh q M (q * X) / (q ^ 3 * X ^ 2 * (1 - X * M)) *
      ((q * X) ^ 2 - (1 / M + q * M) * (q * X) + q) * v
    + q * (k * (X * M - q) * M * pD_hh q M (q ^ 2 * X) / (q ^ 4 * X ^ 2 * (1 - X * (q * M)))) *
      ((q * X) ^ 2 - (1 / M + q * M) * (q * X) + q) * u

private lemma pD_z_eq (q M X u v : K) (hM : M ≠ 0) (hX : X ≠ 0) :
    pD_z q M X u v = -M * (X - M) * pD_QA q M X * M / (X * (1 - X * M)) * u
        + (X - 1 / (q * M)) * pD_QB M X * M / (X * (1 - X * M)) * v := by
  have : 1 / M - X = (1 - X * M) / M := by field_simp
  simp only [pD_z, this]
  field_simp

set_option maxRecDepth 8000 in
/-- One step of the ladder sum. -/
private lemma pD_ladder_step (q M J k y0 y1 y2 : K) (h0 : q ≠ 0) (hM : M ≠ 0) (hJ : J ≠ 0)
    (hM1 : M + 1 ≠ 0) (hM2 : M - 1 ≠ 0) (hM3 : q * M - 1 ≠ 0) (hM4 : M ^ 2 - q ≠ 0)
    (hJ1 : 1 - J ≠ 0) (a0 : 1 - J * M ≠ 0) (a1 : 1 - J * (q * M) ≠ 0) (a2 : 1 - J * (q ^ 2 * M) ≠ 0)
    (r1 : ((q ^ 2 * J) ^ 2 - (1 / M + q * M) * (q ^ 2 * J) + q) * y2
      + q * ((q * J) ^ 2 - (1 / M + q * M) * (q * J) + q) * y0
      = ((1 / M + q * M) * (q ^ 2 * J) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * J) + q
        + q ^ 2) * y1)
    (k' : K) (hk : k' = k * (q * (1 - J * (M / q)) / (1 - J))) :
    pD_G q M k' (q * J) y1 y2 - pD_G q M k J y0 y1 = pD_z q M (q * J) y1 y2 * k'
      - (pD_CC q M * k' + pD_DD q M * (k' * (q * (1 - q * J * (M / q)) / (1 - M)))) * y1 := by
  have hM2' : 1 - M ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have a1' : 1 - q * J * M ≠ 0 := by rwa [mul_comm q J, mul_assoc]
  have a2' : 1 - q * (q * J) * M ≠ 0 := by
    have e : q * (q * J) * M = J * (q ^ 2 * M) := by ring
    rwa [e]
  -- the certificate at index `s + 2` is the shifted certificate at index `s + 1`
  have key : k' * (q - q * J) * M * pD_hh q M (q * (q * J)) /
        (q ^ 3 * (q * J) ^ 2 * (1 - q * J * M)) =
      -(k * (J * M - q) * M * pD_hh q M (q ^ 2 * J) / (q ^ 4 * J ^ 2 * (1 - J * (q * M)))) := by
    have e1 : q * (q * J) = q ^ 2 * J := by ring
    have e2 : q * J * M = J * (q * M) := by ring
    rw [e1, e2, hk]
    generalize pD_hh q M (q ^ 2 * J) = H
    field_simp
    ring
  have ez := pD_z_eq q M (q * J) y1 y2 hM (mul_ne_zero h0 hJ)
  have main : (J - 1 / (q * M)) * pD_QB M J * M / (J * (1 - J * M)) * k
      + k * (q - J) * M * pD_hh q M (q * J) / (q ^ 3 * J ^ 2 * (1 - J * M)) *
        ((q * J) ^ 2 - (1 / M + q * M) * (q * J) + q)
      - q * (k' * (q * J * M - q) * M * pD_hh q M (q ^ 2 * (q * J)) /
          (q ^ 4 * (q * J) ^ 2 * (1 - q * J * (q * M)))) *
        ((q * (q * J)) ^ 2 - (1 / M + q * M) * (q * (q * J)) + q)
      + k * (J * M - q) * M * pD_hh q M (q ^ 2 * J) / (q ^ 4 * J ^ 2 * (1 - J * (q * M))) *
        ((1 / M + q * M) * (q ^ 2 * J) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * J) + q + q ^ 2)
      + -M * (q * J - M) * pD_QA q M (q * J) * M / (q * J * (1 - q * J * M)) * k'
      - (pD_CC q M * k' + pD_DD q M * (k' * (q * (1 - q * J * (M / q)) / (1 - M)))) = 0 := by
    have u1 : 1 - q * J * (q * M) ≠ 0 := by
      have e : q * J * (q * M) = J * (q ^ 2 * M) := by ring
      rwa [e]
    have u2 : 1 - q ^ 2 * J * M ≠ 0 := by
      have e : q ^ 2 * J * M = J * (q ^ 2 * M) := by ring
      rwa [e]
    have u3 : 1 - J * q * M ≠ 0 := by rwa [mul_assoc]
    have u4 : 1 - J * q ^ 2 * M ≠ 0 := by rwa [mul_assoc]
    have u5 : 1 + M ≠ 0 := by rwa [add_comm]
    simp only [hk, pD_QB, pD_QA, pD_hh, pD_CC, pD_DD, pD_th]
    field_simp
    ring
  simp only [pD_G]
  rw [key, ez]
  linear_combination (-y1) * main
    - k * (J * M - q) * M * pD_hh q M (q ^ 2 * J) / (q ^ 4 * J ^ 2 * (1 - J * (q * M))) * r1

set_option maxRecDepth 8000 in
/-- The first partial sum of the ladder sum. -/
private lemma pD_ladder_base (q M y1 y2 : K) (h0 : q ≠ 0) (hM : M ≠ 0)
    (hM1 : M + 1 ≠ 0) (hM2 : M - 1 ≠ 0) (hM3 : q * M - 1 ≠ 0) (hM4 : M ^ 2 - q ≠ 0)
    (a1 : 1 - q * (q * M) ≠ 0) :
    pD_z q M q y1 y2 * M = (pD_CC q M * M + pD_DD q M * (q * M)) * y1 + pD_G q M M q y1 y2 := by
  have a0 : 1 - q * M ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have u5 : 1 + M ≠ 0 := by rwa [add_comm]
  have u6 : 1 - q ^ 2 * M ≠ 0 := by rwa [sq, mul_assoc]
  have u1 : 1 - M * q ≠ 0 := by rwa [mul_comm]
  have u2 : M * q - 1 ≠ 0 := by rwa [mul_comm]
  have u3 : 1 - M * q ^ 2 ≠ 0 := by rwa [mul_comm]
  rw [pD_z_eq q M q y1 y2 hM h0]
  simp only [pD_G, sub_self, mul_zero, zero_mul, zero_div, add_zero]
  have main : -M * (q - M) * pD_QA q M q * M / (q * (1 - q * M)) * M
      - q * (M * (q * M - q) * M * pD_hh q M (q ^ 2 * q) / (q ^ 4 * q ^ 2 * (1 - q * (q * M)))) *
        ((q * q) ^ 2 - (1 / M + q * M) * (q * q) + q)
      = pD_CC q M * M + pD_DD q M * (q * M) := by
    simp only [pD_QA, pD_hh, pD_CC, pD_DD, pD_th]
    field_simp
    ring
  linear_combination y1 * main

/-- The ladder sum. -/
private lemma pD_ladder_sum (q M : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (hM : M ≠ 0)
    (hM1 : M + 1 ≠ 0) (hM2 : M - 1 ≠ 0) (hM3 : q * M - 1 ≠ 0) (hM4 : M ^ 2 - q ≠ 0)
    (hs : ∀ s, 1 - q ^ s * M ≠ 0) (y : ℕ → K)
    (hy : ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - (1 / M + q * M) * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - (1 / M + q * M) * (q * q ^ j) + q) * y j
      = ((1 / M + q * M) * (q ^ 2 * q ^ j) ^ 2 / q - 2 * (1 / M + q * M) * (q ^ 2 * q ^ j) + q
        + q ^ 2) * y (j + 1)) (N : ℕ) :
    SS q (fun s => pD_z q M (q ^ s) (y s) (y (s + 1))) (N + 1) (M / q) =
      pD_CC q M * SS q y (N + 1) (M / q) + pD_DD q M * SS q y (N + 1) M
        + pD_G q M (kap q (M / q) (N + 1)) (q ^ (N + 1)) (y (N + 1)) (y (N + 2)) := by
  have eT : q * (M / q) = M := mul_div_cancel₀ _ h0
  have hM2' : 1 - M ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  induction N with
  | zero =>
    have hb := pD_ladder_base q M (y 1) (y 2) h0 hM hM1 hM2 hM3 hM4
      (by have := hs 2; rwa [sq, mul_assoc] at this)
    simp only [SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, pow_one, zero_add, eT]
    linear_combination hb
  | succ N ih =>
    have hk : kap q (M / q) (N + 1 + 1) = kap q (M / q) (N + 1) *
        (q * (1 - q ^ (N + 1) * (M / q)) / (1 - q ^ (N + 1))) := rfl
    have hsh := pE_kap_shift q (M / q) (by rwa [eT]) h1 (N + 1)
    rw [eT, pow_succ' q (N + 1)] at hsh
    have st := pD_ladder_step q M (q ^ (N + 1)) (kap q (M / q) (N + 1)) (y (N + 1)) (y (N + 2))
      (y (N + 3)) h0 hM (pow_ne_zero _ h0) hM1 hM2 hM3 hM4
      (sub_ne_zero.mpr (h1 (N + 1) (Nat.succ_pos N)).symm) (hs _)
      (by have := hs (N + 1 + 1); rwa [pow_succ, mul_assoc] at this)
      (by have := hs (N + 1 + 2); rwa [pow_add, mul_assoc] at this)
      (hy (N + 1) (Nat.succ_pos N)) _ hk
    simp only [SS] at ih ⊢
    rw [Finset.sum_range_succ _ (N + 1 + 1), Finset.sum_range_succ _ (N + 1 + 1),
      Finset.sum_range_succ _ (N + 1 + 1), hsh, pow_succ' q (N + 1)]
    linear_combination ih - st

/-- Existence of the vectors `y`. -/
private lemma pD_exists (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) :
    ∃ y : ℕ → K, y n = 1 ∧ (∀ j, n < j → y j = 0) ∧
      ∀ j, 1 ≤ j → PP q n (q ^ (j + 2)) * y (j + 2) + q * PP q n (q ^ (j + 1)) * y j
          = mi q n (q ^ (j + 2)) * y (j + 1) := by
  obtain ⟨y, y1, y0, hy⟩ := pD_down (K := K) n (fun j u v =>
    (mi q n (q ^ (j + 2)) * u - PP q n (q ^ (j + 2)) * v) / (q * PP q n (q ^ (j + 1))))
  refine ⟨y, y1, y0, fun j hj => ?_⟩
  rcases lt_trichotomy j n with h | rfl | h
  · have := mul_ne_zero h0 (pD_PP_ne q h0 h1 n (j + 1) (by omega) (by omega))
    rw [hy j h, mul_div_cancel₀ _ this]; ring
  · rw [pD_PP_top q h0, y0 (j + 2) (by omega), y0 (j + 1) (by omega)]; ring
  · rw [y0 j h, y0 (j + 2) (by omega), y0 (j + 1) (by omega)]; ring

private lemma pD_explicit (q : K) (n : ℕ) (y : ℕ → K)
    (hy : ∀ j, 1 ≤ j → PP q n (q ^ (j + 2)) * y (j + 2) + q * PP q n (q ^ (j + 1)) * y j
          = mi q n (q ^ (j + 2)) * y (j + 1)) :
    ∀ j, 1 ≤ j → ((q ^ 2 * q ^ j) ^ 2 - lm q n * (q ^ 2 * q ^ j) + q) * y (j + 2)
      + q * ((q * q ^ j) ^ 2 - lm q n * (q * q ^ j) + q) * y j
      = (lm q n * (q ^ 2 * q ^ j) ^ 2 / q - 2 * lm q n * (q ^ 2 * q ^ j) + q + q ^ 2)
        * y (j + 1) := by
  intro j hj
  have := hy j hj
  simp only [PP, mi] at this
  have e1 : q ^ (j + 1) = q * q ^ j := pow_succ' q j
  have e2 : q ^ (j + 2) = q ^ 2 * q ^ j := by ring
  rwa [e1, e2] at this

/-- **The vectors `y`.** Existence, recurrence and transform. -/
private theorem partD1 (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ y : ℕ → K, y n = 1 ∧ (∀ j, n < j → y j = 0) ∧
      (∀ j, 1 ≤ j → PP q n (q ^ (j + 2)) * y (j + 2) + q * PP q n (q ^ (j + 1)) * y j
          = mi q n (q ^ (j + 2)) * y (j + 1)) ∧
      (∀ t, 1 ≤ t → t < n → SS q y n (q ^ t) = y (t + 1) - y t) ∧
      SS q y n (q ^ n) = EE q n - 1 ∧
      SS q y n (q ^ (n + 1)) =
        q ^ 2 * q ^ n * (1 - q ^ n) / ((1 - q) * (1 + q * q ^ n)) * EE q n := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (h1 1 one_pos).symm)
  have hq1' : q - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
  have hp : ∀ k, 0 < k → 1 + q ^ k ≠ 0 := fun k hk h => h1 (k * 2) (by omega) (by
    rw [pow_mul]; linear_combination (q ^ k - 1) * h)
  have hE1 : EE q 1 = 1 + q ^ 2 := by
    have a2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr (h1 2 two_pos).symm
    have a3 : 1 - q ^ 3 ≠ 0 := sub_ne_zero.mpr (h1 3 three_pos).symm
    have a1 : 1 + q ≠ 0 := by simpa using hp 1 one_pos
    have e1 : 1 - q ^ 2 / q = 1 - q := by field_simp
    have e2 : 1 - q ^ 3 / q = 1 - q ^ 2 := by field_simp
    have e3 : 1 - q * q ^ 2 = 1 - q ^ 3 := by ring
    simp only [EE, zero_add, pow_one, one_mul, e1, e2, e3]
    field_simp
    ring
  -- the last value follows from the one before it
  suffices H : ∃ y : ℕ → K, y n = 1 ∧ (∀ j, n < j → y j = 0) ∧
      (∀ j, 1 ≤ j → PP q n (q ^ (j + 2)) * y (j + 2) + q * PP q n (q ^ (j + 1)) * y j
          = mi q n (q ^ (j + 2)) * y (j + 1)) ∧ SS q y n (q ^ n) = EE q n - 1 by
    obtain ⟨y, y1, y0, hy, hE⟩ := H
    have hy' := pD_explicit q n y hy
    obtain ⟨hd, hlow⟩ := pD_low q h0 h1 n y y0 hy'
    refine ⟨y, y1, y0, hy, hlow, hE, ?_⟩
    have hM := pow_ne_zero n h0
    have hqM : 1 + q * q ^ n ≠ 0 := by rw [← pow_succ']; exact hp _ (Nat.succ_pos n)
    have hqM' : 1 - q * q ^ n ≠ 0 := by
      rw [← pow_succ']; exact sub_ne_zero.mpr (h1 _ (Nat.succ_pos n)).symm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hJ := pow_ne_zero m h0
    -- the equation at `t = n - 1`
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hE1]
      simp only [SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, zero_add, pow_one, y1]
      rw [zero_add, pow_one] at hqM hqM'
      have : 1 + q ^ 2 ≠ 0 := by rwa [sq]
      field_simp
      ring
    · have hr := pD_rec q h0 h1 (m + 1) y y0 hy' (q ^ m)
      have hdm := hd m hm
      have e1 : q * q ^ m = q ^ (m + 1) := (pow_succ' q m).symm
      have e2 : q ^ 2 * q ^ m = q ^ (m + 1 + 1) := by ring
      rw [e1, e2, hlow m hm (by omega), hE, y1] at hr
      rw [y0 (m + 2) (by omega), y0 (m + 3) (by omega), y1] at hdm
      simp only [pD_op, e2] at hr hdm
      have hP : 1 - lm q (m + 1) * q ^ (m + 1 + 1) + q * (q ^ (m + 1 + 1)) ^ 2 =
          (1 - q) * ((1 + q * q ^ (m + 1)) * (1 - q * q ^ (m + 1))) := by
        simp only [lm, pow_succ' q (m + 1)]; field_simp; ring
      have hQ : -(1 + q) + lm q (m + 1) * (q + q ^ 2) * q ^ m - lm q (m + 1) * q ^ 3 * (q ^ m) ^ 2 =
          -(q * q ^ (m + 1) * (1 - q ^ (m + 1)) * (1 - q * q ^ (m + 1))) := by
        simp only [lm, pow_succ' q m]; field_simp; ring
      have hfin : (1 - q) * ((1 + q * q ^ (m + 1)) * (1 - q * q ^ (m + 1))) / q *
          SS q y (m + 1) (q ^ (m + 1 + 1)) =
          q * q ^ (m + 1) * (1 - q ^ (m + 1)) * (1 - q * q ^ (m + 1)) * EE q (m + 1) := by
        rw [hP, hQ] at hr hdm
        linear_combination hr - hdm
      have hne : (1 - q) * ((1 + q * q ^ (m + 1)) * (1 - q * q ^ (m + 1))) / q ≠ 0 :=
        div_ne_zero (mul_ne_zero hq1 (mul_ne_zero hqM hqM')) h0
      refine mul_left_cancel₀ hne (hfin.trans ?_)
      generalize EE q (m + 1) = E
      generalize q ^ (m + 1) = M at *
      field_simp
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨y, y1, y0, hy⟩ := pD_exists q h0 h1 1
    refine ⟨y, y1, y0, hy, ?_⟩
    rw [hE1]
    simp only [SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, zero_add, pow_one, y1]
    ring
  | succ n hn ih =>
    obtain ⟨u, u1, u0, hu, huE⟩ := ih
    obtain ⟨y, y1, y0, hy⟩ := pD_exists q h0 h1 (n + 1)
    refine ⟨y, y1, y0, hy, ?_⟩
    have hy' := pD_explicit q (n + 1) y hy
    obtain ⟨-, hlow⟩ := pD_low q h0 h1 (n + 1) y y0 hy'
    set M := q ^ (n + 1) with hMdef
    have hM : M ≠ 0 := pow_ne_zero _ h0
    have hL : lm q (n + 1) = 1 / M + q * M := by simp only [lm, ← hMdef, one_div]
    have hL' : lm q n = q / M + M := by
      have := pow_ne_zero n h0
      simp only [lm, hMdef, pow_succ' q n]; field_simp
    have hM1 : M + 1 ≠ 0 := by rw [add_comm]; exact hp _ (Nat.succ_pos n)
    have hM2 : M - 1 ≠ 0 := sub_ne_zero.mpr (h1 _ (Nat.succ_pos n))
    have hM3 : q * M - 1 ≠ 0 := by
      rw [hMdef, ← pow_succ']; exact sub_ne_zero.mpr (h1 _ (Nat.succ_pos _))
    have hM4 : M ^ 2 - q ≠ 0 := by
      have e : M ^ 2 - q = q ^ ((n + 1) * 2) - q ^ 1 := by rw [pow_mul, pow_one]
      rw [e, ← neg_ne_zero, neg_sub]
      exact pD_pow_ne q h0 h1 (by omega)
    have hs : ∀ s, 1 - q ^ s * M ≠ 0 := fun s => by
      rw [hMdef, ← pow_add]; exact sub_ne_zero.mpr (h1 _ (by omega)).symm
    have eT : M / q = q ^ n := by rw [hMdef, pow_succ, mul_div_cancel_right₀ _ h0]
    rw [hL] at hy'
    have hsum := pD_ladder_sum q M h0 h1 hM hM1 hM2 hM3 hM4 hs y hy' n
    have hG : pD_G q M (kap q (M / q) (n + 1)) M (y (n + 1)) (y (n + 2)) = 0 := by
      have hP : (q * M) ^ 2 - (1 / M + q * M) * (q * M) + q = 0 := by field_simp; ring
      rw [y0 (n + 2) (by omega)]
      simp only [pD_G, hP]; ring
    rw [← hMdef, hG, add_zero, eT, hlow n hn (Nat.lt_succ_self n), y1] at hsum
    have hMq : M = q * q ^ n := by rw [hMdef, pow_succ']
    have hM22 : 1 - M ^ 2 ≠ 0 := by
      have : 1 - M ^ 2 = -((M - 1) * (M + 1)) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hM2 hM1)
    -- the entry below the top
    have yn : 1 - y n = M * (q * M - 1) / ((q - 1) * (M + 1)) := by
      have h := hy' n hn
      rw [y0 (n + 2) (by omega), y1, sq q, mul_assoc q q, ← hMq] at h
      have hp1 : M ^ 2 - (1 / M + q * M) * M + q = (1 - M ^ 2) * (q - 1) := by field_simp; ring
      rw [hp1] at h
      have hne : q * ((1 - M ^ 2) * (q - 1)) ≠ 0 := mul_ne_zero h0 (mul_ne_zero hM22 hq1')
      refine mul_left_cancel₀ hne ?_
      have h' : q * ((1 - M ^ 2) * (q - 1)) * y n =
          (1 / M + q * M) * (q * M) ^ 2 / q - 2 * (1 / M + q * M) * (q * M) + q + q * q := by
        linear_combination h
      rw [mul_sub, mul_one, h']
      field_simp
      ring
    set Z : ℕ → K := fun s => pD_z q M (q ^ s) (y s) (y (s + 1)) with hZ
    have hd0 : ∀ s, 1 / M - q ^ s ≠ 0 := fun s h => hs s (by field_simp at h; linear_combination h)
    have hZ0 : ∀ j, n < j → Z j = 0 := by
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
      · subst h
        simp only [hZ, Nat.succ_eq_add_one, ← hMdef, y0 (n + 1 + 1) (by omega), pD_z]
        simp
      · simp only [hZ, y0 j h, y0 (j + 1) (by omega), pD_z]; simp
    have hZn : Z n = pD_th q M := by
      have e : q ^ n = M / q := eT.symm
      have hy2 : y n = 1 - M * (q * M - 1) / ((q - 1) * (M + 1)) := by rw [← yn]; ring
      have hd1 := hd0 n
      simp only [hZ, y1, hy2, e] at hd1 ⊢
      have hq2 : q - M ^ 2 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
      have e2 : 1 / M - M / q = (q - M ^ 2) / (M * q) := by field_simp
      have h1M : 1 + M ≠ 0 := by rwa [add_comm]
      simp only [pD_z, e2, pD_th, pD_QA, pD_QB]
      field_simp
      ring
    have hZu : ∀ s, 1 ≤ s → Z s = pD_th q M * u s := by
      refine pD_unique n (fun j a b => (mi q n (q ^ (j + 2)) * a - PP q n (q ^ (j + 2)) * b) /
        (q * PP q n (q ^ (j + 1)))) Z (fun s => pD_th q M * u s) (by simp [hZn, u1]) hZ0
        (fun j hj => by simp [u0 j hj]) 1 (fun j hj hjn => ?_) (fun j hj hjn => ?_)
      · have hne := mul_ne_zero h0 (pD_PP_ne q h0 h1 n (j + 1) (by omega) (by omega))
        rw [eq_div_iff hne]
        have r1 := hy' j hj
        have r2 := hy' (j + 1) (by omega)
        rw [pow_succ' q j] at r2
        have hz := pD_z_rec q M (q ^ j) (y j) (y (j + 1)) (y (j + 2)) (y (j + 3)) h0 hM
          (pow_ne_zero _ h0) (by rwa [add_comm]) (hd0 j) (by rw [← pow_succ']; exact hd0 _)
          (by have := hd0 (2 + j); rwa [pow_add] at this) r1 r2
        have e1 : q ^ (j + 1) = q * q ^ j := pow_succ' q j
        have e2 : q ^ (j + 2) = q ^ 2 * q ^ j := by ring
        simp only [hZ, PP, mi, hL', e1, e2]
        linear_combination hz
      · have hne := mul_ne_zero h0 (pD_PP_ne q h0 h1 n (j + 1) (by omega) (by omega))
        rw [eq_div_iff hne]
        linear_combination pD_th q M * hu j hj
    have hsZ : SS q Z (n + 1) (q ^ n) = pD_th q M * (EE q n - 1) := by
      rw [← huE]
      simp only [SS]
      rw [Finset.sum_range_succ, hZ0 (n + 1) (Nat.lt_succ_self n), zero_mul, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp [kap]
      · rw [hZu s h]; ring
    rw [hsZ, yn] at hsum
    have hM5 : q * M ^ 2 - 1 ≠ 0 := by
      have e : q * M ^ 2 = q ^ (1 + (n + 1) * 2) := by rw [pow_add, pow_mul, pow_one]
      rw [e]; exact sub_ne_zero.mpr (h1 _ (by omega))
    have hDD : pD_DD q M ≠ 0 :=
      div_ne_zero (mul_ne_zero hM2 hM5) (mul_ne_zero h0 (pow_ne_zero 2 hM))
    have hCC : pD_CC q M * (M * (q * M - 1) / ((q - 1) * (M + 1))) =
        pD_DD q M - pD_th q M := by
      simp only [pD_CC]; field_simp
    rw [hCC] at hsum
    have hfin : pD_DD q M * (SS q y (n + 1) M + 1) = pD_th q M * EE q n := by
      linear_combination -hsum
    have hratio : pD_DD q M * EE q (n + 1) = pD_th q M * EE q n := by
      simp only [EE, ← hMdef, pD_DD, pD_th]
      have g1 : 1 - q * M ^ 2 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
      have g1' : 1 - M ^ 2 * q ≠ 0 := by rwa [mul_comm]
      have g2 : q - M ^ 2 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
      have g3 : 1 - M ^ 2 / q = (q - M ^ 2) / q := by field_simp
      have g4 : 1 + M ≠ 0 := by rwa [add_comm]
      rw [g3]
      field_simp
      ring
    have := mul_left_cancel₀ hDD (hfin.trans hratio.symm)
    rw [← this]; ring

end VectorY

section Product

/-! ### The product side -/

variable {K : Type*} [Field K]

/-- Numerator of the ratio of consecutive products. -/
private def pF_N (q : K) (n : ℕ) : K := ∏ j ∈ Finset.range (n + 1), (1 - q ^ (2 * j + n + 2))

/-- Denominator of the ratio of consecutive products. -/
private def pF_D (q : K) (n : ℕ) : K := ∏ j ∈ Finset.range (n + 1), (1 - q ^ (j + n + 1))

private lemma pF_N_succ (q : K) (m : ℕ) : pF_N q (m + 2) * (1 - q ^ (m + 2)) = pF_N q m *
    ((1 - q ^ (3 * m + 4)) * (1 - q ^ (3 * m + 6)) * (1 - q ^ (3 * m + 8))) := by
  have h : ∏ j ∈ Finset.range (m + 4), (1 - q ^ (2 * j + m + 2)) =
      pF_N q (m + 2) * (1 - q ^ (m + 2)) := by
    rw [Finset.prod_range_succ', pF_N]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by congr 2; ring
    · congr 2; ring
  rw [← h, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, pF_N]
  have e1 : 2 * (m + 1) + m + 2 = 3 * m + 4 := by ring
  have e2 : 2 * (m + 2) + m + 2 = 3 * m + 6 := by ring
  have e3 : 2 * (m + 3) + m + 2 = 3 * m + 8 := by ring
  rw [e1, e2, e3]
  ring

private lemma pF_D_succ (q : K) (m : ℕ) : pF_D q (m + 2) * ((1 - q ^ (m + 1)) * (1 - q ^ (m + 2))) =
    pF_D q m * ((1 - q ^ (2 * m + 2)) * (1 - q ^ (2 * m + 3)) * (1 - q ^ (2 * m + 4)) *
      (1 - q ^ (2 * m + 5))) := by
  have h : ∏ j ∈ Finset.range (m + 5), (1 - q ^ (j + m + 1)) =
      pF_D q (m + 2) * ((1 - q ^ (m + 1)) * (1 - q ^ (m + 2))) := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ', pF_D, mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by congr 2; ring
    · rw [mul_comm]; congr 3 <;> ring
  rw [← h, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, pF_D]
  have e1 : m + 1 + m + 1 = 2 * m + 2 := by ring
  have e2 : m + 2 + m + 1 = 2 * m + 3 := by ring
  have e3 : m + 3 + m + 1 = 2 * m + 4 := by ring
  have e4 : m + 4 + m + 1 = 2 * m + 5 := by ring
  rw [e1, e2, e3, e4]
  ring

private lemma pF_tele (q : K) (a k : ℕ) : (∏ i ∈ Finset.range k, (1 - q ^ (i + a + 1))) *
    (1 - q ^ a) =
    (∏ i ∈ Finset.range k, (1 - q ^ (i + a))) * (1 - q ^ (k + a)) := by
  rw [← Finset.prod_range_succ (fun i => 1 - q ^ (i + a)), Finset.prod_range_succ', zero_add]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by congr 2; ring

private lemma pF_triples (f : ℕ → K) (n : ℕ) : ∏ c ∈ sortedTriples (n + 1), f (coordinateSum c) =
    (∏ c ∈ sortedTriples n, f (coordinateSum c)) *
      ∏ j ∈ Finset.range (n + 1), ∏ i ∈ Finset.range (j + 1), f (i + j + n) := by
  classical
  have key : ∀ m, ∏ c ∈ sortedTriples m, f (coordinateSum c) =
      ∏ k ∈ Finset.range m, ∏ j ∈ Finset.range (k + 1), ∏ i ∈ Finset.range (j + 1),
        f (i + j + k) := by
    intro m
    simp_rw [Finset.prod_sigma']
    refine Finset.prod_bij' (fun c _ => ⟨c.2.2, c.2.1, c.1⟩) (fun x _ => (x.2.2, x.2.1, x.1))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ hc
      simp only [sortedTriples, box, Finset.product_eq_sprod, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hc ⊢
      omega
    · rintro ⟨k, j, i⟩ hx
      simp only [sortedTriples, box, Finset.product_eq_sprod, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hx ⊢
      omega
    · rintro ⟨i, j, k⟩ _; rfl
    · rintro ⟨k, j, i⟩ _; rfl
    · rintro ⟨i, j, k⟩ _; rfl
  rw [key, key, Finset.prod_range_succ]

private lemma pF_ratio (q : K) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), ∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + j + n + 2))) *
        pF_D q n =
      (∏ j ∈ Finset.range (n + 1), ∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + j + n + 1))) *
        pF_N q n := by
  rw [pF_D, pF_N, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := pF_tele q (j + n + 1) (j + 1)
  have e1 : ∀ i, i + (j + n + 1) + 1 = i + j + n + 2 := fun i => by ring
  have e2 : ∀ i, i + (j + n + 1) = i + j + n + 1 := fun i => by ring
  have e3 : j + 1 + (j + n + 1) = 2 * j + n + 2 := by ring
  simp only [e1] at h
  rw [e3] at h
  simpa only [e2] using h

/-- The ratio `RR` as a product of two consecutive ratios. -/
private lemma pF_RR (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h3 : ∀ k, q ^ k + 1 ≠ 0)
    (m : ℕ) :
    RR q (m + 1) * (pF_D q m * pF_D q (m + 1)) = pF_N q m * pF_N q (m + 1) := by
  have hs : ∀ k, 0 < k → 1 - q ^ k ≠ 0 := fun k hk => sub_ne_zero.mpr (h1 k hk).symm
  induction m with
  | zero =>
    have a1 := hs 1 one_pos
    have a2 := hs 2 two_pos
    have a3 := hs 3 three_pos
    have a4 := hs 4 four_pos
    have hp := h3 1
    rw [pow_one] at a1 hp
    have hp' : 1 + q ≠ 0 := by rwa [add_comm]
    have a4' : q * q ^ 3 - 1 ≠ 0 := by
      have e : q * q ^ 3 - 1 = -(1 - q ^ 4) := by ring
      rw [e]; exact neg_ne_zero.mpr a4
    have a4'' : q ^ 4 - 1 ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
    have e1 : 1 - q ^ 2 / q = 1 - q := by field_simp
    have e2 : 1 - q ^ 3 / q = 1 - q ^ 2 := by field_simp
    have e3 : 1 - q * q ^ 2 = 1 - q ^ 3 := by ring
    simp only [RR, EE, pF_D, pF_N, Finset.prod_range_succ, Finset.prod_range_zero, zero_add,
      pow_one, one_mul, e1, e2, e3, mul_zero, mul_one, add_zero]
    field_simp
    ring
  | succ m ih =>
    have hN := pF_N_succ q m
    have hD := pF_D_succ q m
    have b1 := hs (m + 1) (by omega)
    have b2 := hs (m + 2) (by omega)
    have hR : RR q (m + 2) * ((1 - q ^ (2 * m + 2)) * (1 - q ^ (2 * m + 3)) * (1 - q ^ (2 * m + 4))
          * (1 - q ^ (2 * m + 5))) =
        RR q (m + 1) * ((1 - q ^ (m + 1)) * ((1 - q ^ (3 * m + 4)) * (1 - q ^ (3 * m + 6)) *
          (1 - q ^ (3 * m + 8)))) := by
      have hJ := pow_ne_zero (m + 1) h0
      have p1 : q ^ (2 * m + 2) = (q ^ (m + 1)) ^ 2 := by ring
      have p2 : q ^ (2 * m + 3) = q * (q ^ (m + 1)) ^ 2 := by ring
      have p3 : q ^ (2 * m + 4) = q ^ 2 * (q ^ (m + 1)) ^ 2 := by ring
      have p4 : q ^ (2 * m + 5) = q ^ 3 * (q ^ (m + 1)) ^ 2 := by ring
      have p5 : q ^ (3 * m + 4) = q * (q ^ (m + 1)) ^ 3 := by ring
      have p6 : q ^ (3 * m + 6) = q ^ 3 * (q ^ (m + 1)) ^ 3 := by ring
      have p7 : q ^ (3 * m + 8) = q ^ 5 * (q ^ (m + 1)) ^ 3 := by ring
      have p8 : q ^ (m + 1 + 1) = q * q ^ (m + 1) := pow_succ' q (m + 1)
      have p9 : q ^ (3 * m + 7) = q ^ 4 * (q ^ (m + 1)) ^ 3 := by ring
      have n1 := hs (2 * m + 3) (by omega)
      have n2 := hs (2 * m + 4) (by omega)
      have n3 := hs (2 * m + 5) (by omega)
      have n4 := sub_ne_zero.mpr (h1 (3 * m + 7) (by omega))
      have n5 := sub_ne_zero.mpr (h1 (3 * m + 4) (by omega))
      have n6 := h3 (m + 1)
      have n7 := h3 (m + 1 + 1)
      rw [p2] at n1
      rw [p3] at n2
      rw [p4] at n3
      rw [p9] at n4
      rw [p5] at n5
      rw [p8] at n7
      have hE : EE q (m + 2) = EE q (m + 1) *
          ((1 - (q ^ (m + 1 + 1)) ^ 3) * (1 - q * (q ^ (m + 1 + 1)) ^ 3) *
            (1 - (q ^ (m + 1 + 1)) ^ 3 / q) / ((1 - (q ^ (m + 1 + 1)) ^ 2 / q) *
            (1 - (q ^ (m + 1 + 1)) ^ 2) * (1 - q * (q ^ (m + 1 + 1)) ^ 2) *
              (1 + q ^ (m + 1 + 1)))) := rfl
      simp only [RR]
      rw [hE, p1, p2, p3, p4, p5, p6, p7, p8]
      generalize EE q (m + 1) = E
      generalize q ^ (m + 1) = J at *
      have e1 : 1 - (q * J) ^ 3 / q = 1 - q ^ 2 * J ^ 3 := by field_simp
      have e2 : 1 - (q * J) ^ 2 / q = 1 - q * J ^ 2 := by field_simp
      have e3 : 1 - (q * J) ^ 2 = 1 - q ^ 2 * J ^ 2 := by ring
      have e4 : 1 - q * (q * J) ^ 2 = 1 - q ^ 3 * J ^ 2 := by ring
      have e5 : q * (q * J) ^ 3 - 1 = q ^ 4 * J ^ 3 - 1 := by ring
      have n7' : 1 + q * J ≠ 0 := by rwa [add_comm]
      rw [e1, e2, e3, e4, e5]
      field_simp
      ring
    have hne : (1 - q ^ (m + 1)) * (1 - q ^ (m + 2)) * (1 - q ^ (m + 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero b1 b2) b2
    refine mul_right_cancel₀ hne ?_
    calc RR q (m + 2) * (pF_D q (m + 1) * pF_D q (m + 2)) *
          ((1 - q ^ (m + 1)) * (1 - q ^ (m + 2)) * (1 - q ^ (m + 2)))
        = RR q (m + 2) * pF_D q (m + 1) * (1 - q ^ (m + 2)) *
          (pF_D q (m + 2) * ((1 - q ^ (m + 1)) * (1 - q ^ (m + 2)))) := by ring
      _ = (RR q (m + 2) * ((1 - q ^ (2 * m + 2)) * (1 - q ^ (2 * m + 3)) * (1 - q ^ (2 * m + 4))
          * (1 - q ^ (2 * m + 5)))) * (pF_D q m * pF_D q (m + 1)) * (1 - q ^ (m + 2)) := by
          rw [hD]; ring
      _ = (RR q (m + 1) * (pF_D q m * pF_D q (m + 1))) * ((1 - q ^ (m + 1)) *
          ((1 - q ^ (3 * m + 4)) * (1 - q ^ (3 * m + 6)) * (1 - q ^ (3 * m + 8)))) *
          (1 - q ^ (m + 2)) := by rw [hR]; ring
      _ = pF_N q (m + 1) * (1 - q ^ (m + 1)) * (1 - q ^ (m + 2)) * (pF_N q m *
          ((1 - q ^ (3 * m + 4)) * (1 - q ^ (3 * m + 6)) * (1 - q ^ (3 * m + 8)))) := by
          rw [ih]; ring
      _ = _ := by rw [← hN]; ring

end Product

section Assembly

/-! ### Induction on the kernel vectors -/

variable {K : Type*} [Field K]

/-- A skew-symmetric form restricted to an interval of odd length has a kernel vector. -/
private lemma pF_ker [CharZero K] (G : ℕ → ℕ → K) (hG : ∀ s t, G s t = -G t s) (a m : ℕ)
    (hm : Odd m) :
    ∃ w : ℕ → K, (∃ s, w s ≠ 0) ∧ (∀ s, s < a → w s = 0) ∧ (∀ s, a + m ≤ s → w s = 0) ∧
      ∀ t, a ≤ t → t < a + m → ∑ s ∈ Finset.range (a + m), w s * G s t = 0 := by
  classical
  let A : Matrix (Fin m) (Fin m) K := fun i j => G (a + i) (a + j)
  have hA : A.transpose = -A := by
    ext i j; exact hG _ _
  have hdet : A.det = 0 := by
    have h := Matrix.det_transpose A
    rw [hA, Matrix.det_neg, Fintype.card_fin, hm.neg_one_pow] at h
    have h2 : (2 : K) * A.det = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  let w : ℕ → K := fun s => if h : a ≤ s ∧ s - a < m then v ⟨s - a, h.2⟩ else 0
  have hw : ∀ i : Fin m, w (a + i) = v i := fun i => by
    have h : a ≤ a + (i : ℕ) ∧ a + (i : ℕ) - a < m := ⟨by omega, by omega⟩
    simp only [w, h, and_self, dite_true]
    congr 1
    ext
    simp
  refine ⟨w, ⟨a + i, by rw [hw]; exact hi⟩, fun s hs => ?_, fun s hs => ?_, fun t h1 h2 => ?_⟩
  · have : ¬(a ≤ s ∧ s - a < m) := by omega
    simp only [w, this, dite_false]
  · have : ¬(a ≤ s ∧ s - a < m) := by omega
    simp only [w, this, dite_false]
  · have h3 := congrFun hvA ⟨t - a, by omega⟩
    rw [Finset.sum_range_add]
    have h0 : ∑ s ∈ Finset.range a, w s * G s t = 0 := Finset.sum_eq_zero fun s hs => by
      have : ¬(a ≤ s ∧ s - a < m) := by have := Finset.mem_range.mp hs; omega
      simp only [w, this, dite_false, zero_mul]
    rw [h0, zero_add, Finset.sum_range]
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw]
    have : a + (t - a) = t := by omega
    simp only [A, this]

/-- Kernel data at level `n`: a vector supported on `[0, n]`, one at `n`, zero at `0` for odd
`n`, orthogonal to rows `1, …, n` (and row `0` when `n` is even), whose next two pairings are `ρ`
and `-ct q (n + 2) ρ`. -/
private def pF_Ker (q : K) (n : ℕ) (ρ : K) : Prop :=
  ∃ r : ℕ → K, r n = 1 ∧ (∀ j, n < j → r j = 0) ∧ (Odd n → r 0 = 0) ∧
    (∀ t, 1 ≤ t → t ≤ n → ∑ s ∈ Finset.range (n + 1), r s * Gm q s t = 0) ∧
    (Even n → ∑ s ∈ Finset.range (n + 1), r s * Gm q s 0 = 0) ∧
    ∑ s ∈ Finset.range (n + 1), r s * Gm q s (n + 1) = ρ ∧
    ∑ s ∈ Finset.range (n + 1), r s * Gm q s (n + 2) = -(ct q (n + 2) * ρ)

private lemma pF_Ker_zero (q : K) (hq1 : q - 1 ≠ 0) (h0 : q ≠ 0) (h2 : q + 1 ≠ 0) :
    pF_Ker q 0 (1 + q) := by
  refine ⟨fun j => if j = 0 then 1 else 0, by simp, fun j hj => by simp [hj.ne'],
    fun h => by simp at h, fun t h1 h2 => by omega, fun _ => by simp [Gm], ?_, ?_⟩
  · simp [gm01]
  · simp only [zero_add, Finset.sum_range_one, ite_true, one_mul, gm02, ct]
    have : q + q ^ 2 ≠ 0 := by
      have e : q + q ^ 2 = q * (q + 1) := by ring
      rw [e]; exact mul_ne_zero h0 h2
    have h2' : 1 + q ≠ 0 := by rwa [add_comm]
    field_simp
    ring

private lemma pF_ro (q : K) (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0) (t : ℕ) :
    ro q t ≠ 0 := by
  have h := hq (Polynomial.X ^ (t + 1) + Polynomial.X + 1) (fun h => by
    have := congrArg (Polynomial.eval 0) h; simp at this)
  simpa [ro] using h

private lemma pF_SS_ext (q : K) (w : ℕ → K) (n k : ℕ) (hw : ∀ j, n < j → w j = 0) (T : K) :
    SS q w (n + k) T = SS q w n T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    simp only [SS]
    rw [← add_assoc, Finset.sum_range_succ, hw (n + k + 1) (by omega), zero_mul, add_zero]

private lemma pF_lin (q W : K) (w c : ℕ → K) (n t : ℕ) :
    loc q (fun j => w j / W - c j) t = loc q w t / W - loc q c t ∧
      UU q (fun j => w j / W - c j) n t = UU q w n t / W - UU q c n t := by
  have hS : ∀ T, SS q (fun j => w j / W - c j) n T = SS q w n T / W - SS q c n T := fun T => by
    simp only [SS]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · simp only [loc]; ring
  · simp only [UU, hS]; ring

/-- **Induction step.** Kernel data at level `n` give kernel data at level `n + 2`. -/
private theorem pF_step [CharZero K] (q : K)
    (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0) (h0 : q ≠ 0)
    (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h2 : ∀ k, q ^ k + 2 ≠ 0) (h3 : ∀ k, q ^ k + 1 ≠ 0) (n : ℕ)
    (ρ : K) (hρ : ρ ≠ 0) (H : pF_Ker q n ρ) : pF_Ker q (n + 2) (RR q (n + 2)) := by
  obtain ⟨r, r1, r0, rodd, rk, reven, rA, rB⟩ := H
  obtain ⟨y, y1, y0, hy, hL, hE, hE'⟩ := partD1 q h0 h1 (n + 2) (by omega)
  obtain ⟨c, c1, c2, c0, cu, cA, cB⟩ :=
    partD2 q h0 h1 h2 h3 (n + 2) (by omega) y y1 y0 hy hL hE hE'
  obtain ⟨a, m, ha, hm, ham⟩ : ∃ a m, (a = 0 ∧ Even n ∨ a = 1 ∧ Odd n) ∧ Odd m ∧ a + m = n + 3 := by
    rcases Nat.even_or_odd n with h | h
    · exact ⟨0, n + 3, Or.inl ⟨rfl, h⟩, by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, by ring⟩, by ring⟩
    · exact ⟨1, n + 2, Or.inr ⟨rfl, h⟩, by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, by ring⟩, by ring⟩
  have ha1 : a ≤ 1 := by omega
  obtain ⟨w, ⟨s0, hs0⟩, wlow, whigh, wk⟩ := pF_ker (Gm q) (gm_symm q) a m hm
  rw [ham] at whigh wk
  -- the entry below the top, from the pairing with the previous vector
  have hw1 : w (n + 1) = ct q (n + 2) * w (n + 2) := by
    have hz : ∑ t ∈ Finset.range (n + 3), w t * ∑ s ∈ Finset.range (n + 1), r s * Gm q s t = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsn := Finset.mem_range.mp hs
      by_cases hsa : s < a
      · have : r s = 0 := by
          have hs' : s = 0 := by omega
          rw [hs']; exact rodd (ha.resolve_left (fun h => by omega)).2
        simp [this]
      · have h := wk s (by omega) (by omega)
        calc _ = -(r s * ∑ t ∈ Finset.range (n + 3), w t * Gm q t s) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun t _ => by rw [gm_symm q s t]; ring
          _ = 0 := by rw [h]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, rA, rB, Finset.sum_eq_zero] at hz
    · refine mul_right_cancel₀ hρ ?_
      linear_combination hz
    · intro t ht
      have htn := Finset.mem_range.mp ht
      rcases Nat.eq_zero_or_pos t with rfl | h
      · by_cases h0a : 0 < a
        · rw [wlow 0 h0a, zero_mul]
        · rw [reven (ha.resolve_right (fun h => h0a (by omega))).2, mul_zero]
      · rw [rk t h (by omega), mul_zero]
  have wu : ∀ t, 1 ≤ t → t ≤ n → loc q w t = UU q w (n + 2) t := by
    intro t ht htn
    have h := star q h0 h1 w (n + 2) (fun j hj => whigh j (by omega)) t ht
    rw [wk t (by omega) (by omega), wk (t + 1) (by omega) (by omega),
      wk (t + 2) (by omega) (by omega)] at h
    exact (sub_eq_zero.mp (by rw [← h]; ring))
  have hU : ∀ (u : ℕ → K) (t : ℕ), (∀ j, n < j → u j = 0) → UU q u (n + 2) t = UU q u n t := by
    intro u t hu
    simp only [UU, pF_SS_ext q u n 2 hu]
  -- the top entry does not vanish
  have hW : w (n + 2) ≠ 0 := by
    intro h
    have hz : ∀ j, n < j → w j = 0 := by
      intro j hj
      rcases (by omega : j = n + 1 ∨ j = n + 2 ∨ n + 3 ≤ j) with rfl | rfl | hj'
      · rw [hw1, h, mul_zero]
      · exact h
      · exact whigh j hj'
    have hall := nondeg q hq n w hz fun t ht htn => by rw [wu t ht htn, hU w t hz]
    have hs00 : s0 = 0 := by
      by_contra hne
      exact hs0 (hall s0 (Nat.pos_of_ne_zero hne))
    subst hs00
    have ha0 : ¬ 0 < a := fun h' => hs0 (wlow 0 h')
    have h4 := wk 1 (by omega) (by omega)
    rw [Finset.sum_eq_single 0 (fun s _ hs => by rw [hall s (Nat.pos_of_ne_zero hs), zero_mul])
      (fun h' => absurd (Finset.mem_range.mpr (by omega)) h'), gm01] at h4
    have h5 := h3 1
    rw [pow_one, add_comm] at h5
    exact (mul_ne_zero hs0 h5) h4
  -- the kernel vector is the explicit one
  have hRc : ∀ j, 1 ≤ j → w j / w (n + 2) = c j := by
    have hvz : ∀ j, n < j → w j / w (n + 2) - c j = 0 := by
      intro j hj
      rcases (by omega : j = n + 1 ∨ j = n + 2 ∨ n + 3 ≤ j) with rfl | rfl | hj'
      · have : c (n + 1) = ct q (n + 2) := c2
        rw [this, hw1, mul_div_cancel_right₀ _ hW, sub_self]
      · rw [c1, div_self hW, sub_self]
      · rw [whigh j hj', c0 j (by omega), zero_div, sub_zero]
    have hall := nondeg q hq n (fun j => w j / w (n + 2) - c j) hvz fun t ht htn => by
      rw [← hU _ t hvz, (pF_lin q _ w c (n + 2) t).1, (pF_lin q _ w c (n + 2) t).2,
        wu t ht htn, cu t ht (by omega)]
    exact fun j hj => sub_eq_zero.mp (hall j hj)
  have hdiv : ∀ t, ∑ s ∈ Finset.range (n + 3), w s / w (n + 2) * Gm q s t =
      (∑ s ∈ Finset.range (n + 3), w s * Gm q s t) / w (n + 2) := fun t => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
  have hker : ∀ t, a ≤ t → t ≤ n + 2 →
      ∑ s ∈ Finset.range (n + 3), w s / w (n + 2) * Gm q s t = 0 := fun t h h' => by
    rw [hdiv, wk t h (by omega), zero_div]
  have hlocc : ∀ t, 1 ≤ t → loc q (fun j => w j / w (n + 2)) t = loc q c t := fun t ht => by
    simp only [loc, hRc t ht, hRc (t + 1) (by omega), hRc (t + 2) (by omega)]
  have hUUc : ∀ t, UU q (fun j => w j / w (n + 2)) (n + 2) t = UU q c (n + 2) t := fun t => by
    have hS : ∀ T, SS q (fun j => w j / w (n + 2)) (n + 2) T = SS q c (n + 2) T := fun T => by
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp [kap]
      · simp only [hRc s h]
    simp only [UU, hS]
  have hst := fun t ht => star q h0 h1 (fun j => w j / w (n + 2)) (n + 2)
    (fun j hj => by simp only [whigh j (by omega), zero_div]) t ht
  have hA : ∑ s ∈ Finset.range (n + 3), w s / w (n + 2) * Gm q s (n + 3) = RR q (n + 2) := by
    have h := hst (n + 1) (by omega)
    have hc : loc q c (n + 1) - UU q c (n + 2) (n + 1) = -(ro q (n + 1) * RR q (n + 2)) := cA
    rw [hlocc (n + 1) (by omega), hUUc, hc, hker (n + 1) (by omega) (by omega),
      hker (n + 1 + 1) (by omega) (by omega)] at h
    refine mul_left_cancel₀ (pF_ro q hq (n + 1)) ?_
    linear_combination -h
  refine ⟨fun j => w j / w (n + 2), div_self hW, fun j hj => ?_, fun ho => ?_, fun t ht htn => ?_,
    fun he => ?_, hA, ?_⟩
  · simp only [whigh j (by omega), zero_div]
  · have : 0 < a := by
      rcases ha with ⟨_, he⟩ | ⟨h, _⟩
      · rw [Nat.odd_add] at ho; exact absurd (ho.mpr even_two) (by rwa [Nat.not_odd_iff_even])
      · omega
    simp only [wlow 0 this, zero_div]
  · exact hker t (by omega) htn
  · have : a = 0 := by
      rcases ha with ⟨h, _⟩ | ⟨_, ho⟩
      · exact h
      · rw [Nat.even_add] at he; exact absurd (he.mpr even_two) (by rwa [Nat.not_even_iff_odd])
    exact hker 0 (by omega) (by omega)
  · have h := hst (n + 2) (by omega)
    rw [hlocc (n + 2) (by omega), hUUc, cB, hker (n + 2) (by omega) le_rfl] at h
    have hA' : ∑ s ∈ Finset.range (n + 2 + 1), w s / w (n + 2) * Gm q s (n + 2 + 1) =
        RR q (n + 2) := hA
    rw [hA'] at h
    refine mul_left_cancel₀ (pF_ro q hq (n + 2)) ?_
    linear_combination -h

private lemma pF_RR_one (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h0 : q ≠ 0)
    (h3 : ∀ k, q ^ k + 1 ≠ 0) :
    RR q 1 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  have h := pF_RR q h0 h1 h3 0
  have hs : ∀ k, 0 < k → 1 - q ^ k ≠ 0 := fun k hk => sub_ne_zero.mpr (h1 k hk).symm
  have a1 := hs 1 one_pos
  have a2 := hs 2 two_pos
  have a3 := hs 3 three_pos
  rw [pow_one] at a1
  simp only [pF_D, pF_N, Finset.prod_range_succ, Finset.prod_range_zero, zero_add, pow_one,
    one_mul, mul_zero, mul_one, add_zero] at h
  refine mul_right_cancel₀ (mul_ne_zero a1 (mul_ne_zero a2 a3)) ?_
  linear_combination h

private lemma pF_Ker_one [CharZero K] (q : K)
    (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0)
    (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h3 : ∀ k, q ^ k + 1 ≠ 0) :
    pF_Ker q 1 (RR q 1) := by
  have h11 : Gm q 1 1 = 0 := by
    have h := gm_symm q 1 1
    have h2 : (2 : K) * Gm q 1 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsum : ∀ t, ∑ s ∈ Finset.range 2, (if s = 1 then (1 : K) else 0) * Gm q s t = Gm q 1 t :=
    fun t => by simp
  have h12 : Gm q 1 2 = RR q 1 := by rw [gm12, pF_RR_one q h1 h0 h3]
  refine ⟨fun j => if j = 1 then 1 else 0, by simp, fun j hj => by simp [(show j ≠ 1 by omega)],
    fun _ => by simp, fun t ht1 ht2 => ?_, fun h => by simp at h, ?_, ?_⟩
  · obtain rfl : t = 1 := by omega
    exact (hsum 1).trans h11
  · exact (hsum 2).trans h12
  · refine (hsum 3).trans ?_
    have hst := star q h0 h1 (fun j => if j = 1 then 1 else 0) 1
      (fun j hj => by simp [(show j ≠ 1 by omega)]) 1 le_rfl
    simp only [Nat.reduceAdd, hsum, h11, h12] at hst
    simp only [loc, UU, SS, Finset.sum_range_succ, Finset.sum_range_zero, kap, ro] at hst
    have hr := pF_ro q hq 1
    simp only [ro] at hr
    have h4 : q - 1 ≠ 0 := by simpa using sub_ne_zero.mpr (h1 1 one_pos)
    have h6 := h3 2
    have h5 : q + q ^ 3 ≠ 0 := by
      have e : q + q ^ 3 = q * (q ^ 2 + 1) := by ring
      rw [e]; exact mul_ne_zero h0 h6
    have hct : ct q 3 * (q ^ 2 + 1) = -(q ^ 5 + q ^ 4 + q ^ 3 - 1) := by
      simp only [ct]
      have h6' : 1 + q ^ 2 ≠ 0 := by rwa [add_comm]
      field_simp
      ring
    refine mul_left_cancel₀ (mul_ne_zero h6 hr) ?_
    rw [pF_RR_one q h1 h0 h3] at hst ⊢
    simp at hst
    linear_combination (-(q ^ 2 + 1)) * hst
      + (q ^ (1 + 1) + q + 1) * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * hct

private lemma pF_N_ne (q : K) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (n : ℕ) : pF_N q n ≠ 0 ∧ pF_D q n ≠ 0 :=
  ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => sub_ne_zero.mpr (h1 _ (by omega)).symm,
    Finset.prod_ne_zero_iff.mpr fun _ _ => sub_ne_zero.mpr (h1 _ (by omega)).symm⟩

private lemma pF_RR_ne (q : K) (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h3 : ∀ k, q ^ k + 1 ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) : RR q n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have := pF_RR q h0 h1 h3 m
  rw [h, zero_mul] at this
  exact mul_ne_zero (pF_N_ne q h1 m).1 (pF_N_ne q h1 (m + 1)).1 this.symm

/-- Kernel data at every level. -/
private lemma pF_all [CharZero K] (q : K)
    (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0)
    (h0 : q ≠ 0) (h1 : ∀ k, 0 < k → q ^ k ≠ 1) (h2 : ∀ k, q ^ k + 2 ≠ 0)
    (h3 : ∀ k, q ^ k + 1 ≠ 0) (n : ℕ) : pF_Ker q (n + 1) (RR q (n + 1)) := by
  have hstep := pF_step q hq h0 h1 h2 h3
  induction n using Nat.twoStepInduction with
  | zero => exact pF_Ker_one q hq h0 h1 h3
  | one =>
    have h31 : q + 1 ≠ 0 := by simpa using h3 1
    refine hstep 0 (1 + q) (by rwa [add_comm]) (pF_Ker_zero q ?_ h0 h31)
    simpa using sub_ne_zero.mpr (h1 1 one_pos)
  | more n ih _ => exact hstep (n + 1) _ (pF_RR_ne q h0 h1 h3 (n + 1) (by omega)) ih

/-- The product formula for a transcendental value of `q`. -/
private lemma pF_field [CharZero K] (q : K)
    (hq : ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval q p ≠ 0)
    (n : ℕ) : Polynomial.aeval q (generatingPolynomial n) *
      ∏ c ∈ sortedTriples n, (1 - q ^ (coordinateSum c + 1)) =
        ∏ c ∈ sortedTriples n, (1 - q ^ (coordinateSum c + 2)) := by
  have h0 : q ≠ 0 := by simpa using hq Polynomial.X Polynomial.X_ne_zero
  have h1 : ∀ k, 0 < k → q ^ k ≠ 1 := fun k hk h => hq (Polynomial.X ^ k - 1)
    (fun h' => by
      have := congrArg (Polynomial.eval 0) h'
      simp [hk.ne'] at this) (by simp [h])
  have h2 : ∀ k, q ^ k + 2 ≠ 0 := fun k h => hq (Polynomial.X ^ k + Polynomial.C 2)
    (fun h' => by
      have := congrArg (Polynomial.eval 1) h'
      simp at this) (by
        rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        simpa using h)
  have h3 : ∀ k, q ^ k + 1 ≠ 0 := fun k h => hq (Polynomial.X ^ k + 1)
    (fun h' => by
      have := congrArg (Polynomial.eval 1) h'
      simp at this) (by simpa using h)
  obtain ⟨Φ, hΦ, hrec⟩ := partB K
  have hT := partA q Φ hΦ
  simp_rw [← hT]
  have t0 : Φ (aw q 0) = 1 := by simpa [aw] using hΦ [] List.Pairwise.nil
  have t1 : Φ (aw q 1) = 1 + q := by
    have e0 : Φ 1 = 1 := by simpa using hΦ [] List.Pairwise.nil
    have e1 : Φ (ExteriorAlgebra.ι K (Finsupp.single 1 (1 : K))) = 1 := by
      simpa using hΦ [1] (List.pairwise_singleton _ _)
    have e2 : vv q 1 = q • Finsupp.single 1 (1 : K) := by
      simp [vv, Finset.sum_range_succ, hh]
    simp only [aw, List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, zero_add]
    rw [e2, map_smul, map_add, map_smul, e0, e1, smul_eq_mul, mul_one]
  have t2 : ∀ m, Φ (aw q (m + 2)) = RR q (m + 1) * Φ (aw q m) := by
    intro m
    obtain ⟨r, r1, r0, rodd, rk, reven, rA, -⟩ := pF_all q hq h0 h1 h2 h3 m
    rw [hrec q m r r1 rodd rk reven, ← rA]
  have hD : ∀ m, ∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 1)) ≠ 0 := fun m =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => sub_ne_zero.mpr (h1 _ (by omega)).symm
  have hs : ∀ m, (∏ c ∈ sortedTriples (m + 1), (1 - q ^ (coordinateSum c + 2))) *
      ((∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 1))) * pF_D q m) =
      (∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 2))) *
        ((∏ c ∈ sortedTriples (m + 1), (1 - q ^ (coordinateSum c + 1))) * pF_N q m) := by
    intro m
    rw [pF_triples (fun s => 1 - q ^ (s + 2)) m, pF_triples (fun s => 1 - q ^ (s + 1)) m]
    have h := pF_ratio q m
    linear_combination (∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 2))) *
      (∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 1))) * h
  have hemp : sortedTriples 0 = ∅ := by simp [sortedTriples, box]
  induction n using Nat.twoStepInduction with
  | zero => rw [t0, hemp]; simp
  | one =>
    rw [t1]
    have h := hs 0
    rw [hemp] at h
    simp only [Finset.prod_empty, one_mul, pF_D, pF_N, zero_add, Finset.prod_range_one, mul_zero,
      pow_one] at h
    have h4 : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (h1 1 one_pos).symm)
    refine mul_right_cancel₀ h4 ?_
    rw [h]; ring
  | more m ih _ =>
    have a1 := hs m
    have a2 := hs (m + 1)
    have hR := pF_RR q h0 h1 h3 m
    rw [t2]
    have hne : (∏ c ∈ sortedTriples (m + 1), (1 - q ^ (coordinateSum c + 1))) *
        ((∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 1))) *
          (pF_D q m * pF_D q (m + 1))) ≠ 0 :=
      mul_ne_zero (hD _) (mul_ne_zero (hD _) (mul_ne_zero (pF_N_ne q h1 _).2 (pF_N_ne q h1 _).2))
    refine mul_right_cancel₀ hne ?_
    have e1 : m + 1 + 1 = m + 2 := rfl
    rw [e1] at a2
    generalize ∏ c ∈ sortedTriples (m + 2), (1 - q ^ (coordinateSum c + 2)) = A2 at *
    generalize ∏ c ∈ sortedTriples (m + 2), (1 - q ^ (coordinateSum c + 1)) = D2 at *
    generalize ∏ c ∈ sortedTriples (m + 1), (1 - q ^ (coordinateSum c + 2)) = A1 at *
    generalize ∏ c ∈ sortedTriples (m + 1), (1 - q ^ (coordinateSum c + 1)) = D1 at *
    generalize ∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 2)) = A0 at *
    generalize ∏ c ∈ sortedTriples m, (1 - q ^ (coordinateSum c + 1)) = D0 at *
    linear_combination (-(D0 * pF_D q m)) * a2 - D2 * pF_N q (m + 1) * a1
      + D1 * D2 * pF_N q m * pF_N q (m + 1) * ih + Φ (aw q m) * D0 * D1 * D2 * hR

/-- Transport of the product formula along an embedding of the polynomial ring in a field. -/
private lemma pF_inj (f : Polynomial ℤ →+* K) (hf : Function.Injective f) (n : ℕ) :
    f (generatingPolynomial n * ∏ c ∈ sortedTriples n,
      (1 - Polynomial.X ^ (coordinateSum c + 1))) =
    f (∏ c ∈ sortedTriples n, (1 - Polynomial.X ^ (coordinateSum c + 2))) := by
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := Polynomial ℤ) (hf (by simpa using h))⟩
  have hae : ∀ p : Polynomial ℤ, Polynomial.aeval (f Polynomial.X) p = f p := fun p => by
    have e : (Polynomial.aeval (f Polynomial.X) : Polynomial ℤ →ₐ[ℤ] K).toRingHom = f :=
      Polynomial.ringHom_ext (by simp) (by simp)
    exact congrArg (fun g : Polynomial ℤ →+* K => g p) e
  have h := pF_field (f Polynomial.X) (fun p hp h => hp (hf (by rw [← hae, h, map_zero]))) n
  rw [hae] at h
  simpa only [map_mul, map_prod, map_sub, map_one, map_pow] using h

/-- The final statement. -/
private theorem final (n : ℕ) :
    generatingPolynomial n *
      (∏ c ∈ sortedTriples n, (1 - Polynomial.X ^ (coordinateSum c + 1))) =
    ∏ c ∈ sortedTriples n, (1 - (Polynomial.X : Polynomial ℤ) ^ (coordinateSum c + 2)) :=
  IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
    (pF_inj _ (IsFractionRing.injective _ _) n)

end Assembly

noncomputable section

local notation "q" => (Polynomial.X : Polynomial ℤ)

/- To avoid any worries about division by zero, we
   multiply by the denominator of the right-hand side.
   Our Cell coordinates start from 0, while the usual
   statement of the q-TSPP theorem starts from 1, so
   care is needed to get the exponent of q right. -/
/-- **The $q$-TSPP theorem.** Fix $n$ and let $B_n = \{0, \dots, n - 1\}^3$. A totally symmetric
plane partition in $B_n$ is a subset $\pi \subseteq B_n$ that is a lower set of $\mathbb{N}^3$ for
the componentwise order and is invariant under every permutation of the three coordinates; the
empty set is one. Let $T_n$ be the set of triples $(i, j, k) \in B_n$ with $i \le j \le k$, and
let $o(\pi)$ be the number of elements of $\pi$ in $T_n$ (the number of orbits of $\pi$ under the
permutations of the coordinates). Then, in $\mathbb{Z}[q]$,

$$
\Big(\sum_{\pi} q^{o(\pi)}\Big) \prod_{(i,j,k) \in T_n} \big(1 - q^{i+j+k+1}\big) =
\prod_{(i,j,k) \in T_n} \big(1 - q^{i+j+k+2}\big),
$$

where the sum runs over all totally symmetric plane partitions $\pi$ in $B_n$.

Coordinates start at $0$ and the denominator is cleared: with coordinates $1, \dots, n$ this is
the formula $\sum_{\pi} q^{o(\pi)} = \prod_{1 \le i \le j \le k \le n}
(1 - q^{i+j+k-1}) / (1 - q^{i+j+k-2})$ of Koutschan, Kauers and Zeilberger.

Source: Koutschan, Kauers, and Zeilberger (2011), Theorem 1. DOI: 10.1073/pnas.1019186108 Via
leanprover/lean-eval@38361be, problem `q_tspp`. -/
public theorem q_tspp (n : ℕ) :
    generatingPolynomial n *
      (∏ c ∈ sortedTriples n,
        (1 - q ^ (coordinateSum c + 1))) =
    ∏ c ∈ sortedTriples n,
      (1 - q ^ (coordinateSum c + 2)) :=
  final n

end

end QTSPP

end MathlibExt.Combinatorics.QTSPPWanted
