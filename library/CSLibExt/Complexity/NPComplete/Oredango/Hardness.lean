/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OREDANGO is NP-hard

Source:
T. Takahata, N. Minamikawa and T. Okuno, "Computational Complexity and Integer Programming
Formulation of the Oredango Puzzle", arXiv:2503.10393v1 (2025) (Section 1, Theorem 1.1, p. 3;
Section 2, pp. 3-9). In the source a skewer may also join diagonally adjacent circles (Section 1,
Figure 1, p. 2), and the source's 1-in-3SAT reduction produces diagonal skewers (Section 2.2,
Figure 6, p. 5), so Theorem 1.1 does not cover the side-adjacent form defined by
`OredangoDefs.SideAdjacent`. NP-hardness of this side-adjacent form, which implies the source's,
is derived here by a reduction from 3-COLOR.
-/
module

public import CSLibExt.Complexity.NPComplete.OredangoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# OREDANGO is NP-hard

This module proves that every language in `MetaMathlibExt.ComplexityTheory.NP` reduces to
`oredangoDec` in polynomial time (`oredangoDec_npHard`), via the repository's SAT-to-3-COLOR
reduction (`Cslib.Complexity.Karp.reduceCol`).

## Reduction from 3-COLOR

Given a loopless graph `(n, es)` on vertices `0, …, n - 1` encoded by `x = encodeE n es` of length
`L`, every vertex-color pair `(v, c)` (`c ∈ {0, 1, 2}`) gets a dedicated column
`vCol v c = 4 * ones v + c` (where `ones t = 2 ^ (t + 1) - 1`). Each edge `e_k = (u, v)` gets a
disjoint 32-row band starting at `eRow k 0 = 32 * ones k` and three dedicated right columns
`rCol n k c = 4 * ones (n + k) + c` (one circle each):

1. Choice prelude (`pairBlock` at rows `4c, 4c+1, 4c+2` for `c = 0, 1, 2`): singletons with clues
   `1`, free, `0` at `vCol u c` and `vCol v c` (two circles per row).
2. Vertex choice (`sk3` at rows `11` and `15`): horizontal side-adjacent three-circle (length-2)
   skewers with clue `1` across `vCol u 0, 1, 2` and `vCol v 0, 1, 2`, forcing one of the three
   color circles to be black.
3. Edge conflict (`confBlock` at rows `16 + 4c + {0, 1, 2, 3}` for `c = 0, 1, 2`): another
   `(1, free, 0, free)` block at `vCol u c` and `vCol v c`, together with a forced-black singleton
   at `rCol n k c` in row `16 + 4c + 3`. By row rule (c), the two free endpoints cannot both be
   black.

In every variable column `vCol w c`, the circles occur in repeating 4-blocks whose row residues
modulo `4` cycle `0, 1, 2, 3`: forced `1`, free helper, forced `0`, variable copy. Column rule (d)
therefore propagates a black circle downward across every subsequent block (`black_propagates`),
while a proper 3-coloring `col` yields a valid coloring determined solely by `(row % 4, col)`
(`coloring`).

In Takahata, Minamikawa and Okuno (2025), a skewer may also join diagonally adjacent circles
(Section 1, Figure 1, p. 2), and their 1-in-3SAT reduction (Section 2, pp. 3-9) produces diagonal
skewers in its G1 gadget (Section 2.2, Figure 6, p. 5), so Theorem 1.1 does not cover the
side-adjacent form defined by `OredangoDefs.SideAdjacent`. NP-hardness of this side-adjacent form,
which implies the source's, is derived here by a reduction from 3-COLOR using only side-adjacent
skewers.

## Polynomial-time encoding

Every coordinate `4 * ones t + c` or `32 * ones t + j` has a canonical binary encoding formed by
prepending 2 or 5 fixed bits to `List.replicate (t + 1) true`. A 5-stack `TM2` machine computes
quadratic padding `sqPad` (`isPolyTime_sqPad`), and bounded iteration (`IsPolyTime.iterate`) of
finite-state scans attaches edge indices and emits the skewer encodings in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Coordinates and binary encodings -/

private def onesPos : ℕ → PosNum
  | 0 => .one
  | t + 1 => .bit1 (onesPos t)

private def ones (t : ℕ) : ℕ := (onesPos t : ℕ)

private theorem ones_pos (t : ℕ) : 0 < ones t := by
  induction t with
  | zero => decide
  | succ t _ =>
    change 0 < (PosNum.bit1 (onesPos t) : ℕ)
    rw [PosNum.cast_bit1]
    omega

private theorem ones_eq (t : ℕ) : ones t = 2 ^ (t + 1) - 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (PosNum.bit1 (onesPos t) : ℕ) = 2 ^ (t + 2) - 1
    rw [PosNum.cast_bit1]
    have h1 : (onesPos t : ℕ) = ones t := rfl
    have hp : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring
    rw [h1, ih, h2]
    omega

private theorem ones_strictMono : StrictMono ones := by
  intro a b hab
  rw [ones_eq, ones_eq]
  have h1 : 2 ^ (a + 1) < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  omega

private theorem ones_injective : Function.Injective ones := ones_strictMono.injective

private theorem log2_ones (t : ℕ) : (ones t).log2 = t := by
  rw [Nat.log2_eq_iff (by have := ones_pos t; omega), ones_eq]
  have h0 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h1 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
  omega

private theorem bitEncode_ones (t : ℕ) : bitEncode (ones t) = List.replicate (t + 1) true := by
  change encodeNum ((onesPos t : ℕ) : Num) = _
  rw [PosNum.of_to_nat]
  change encodePosNum (onesPos t) = _
  induction t with
  | zero => rfl
  | succ t ih => simp [onesPos, encodePosNum, List.replicate_succ, ih]

private theorem bitEncode_two_mul_add {a : ℕ} (ha : 0 < a) (b : Bool) :
    bitEncode (2 * a + b.toNat) = b :: bitEncode a := by
  have hnum : ∃ p : PosNum, (p : ℕ) = a := by
    cases h : (a : Num) with
    | zero =>
      have := Num.to_of_nat a
      rw [h] at this
      change 0 = a at this
      omega
    | pos p =>
      have := Num.to_of_nat a
      rw [h] at this
      exact ⟨p, this⟩
  obtain ⟨p, rfl⟩ := hnum
  cases b with
  | false =>
    change encodeNum ((2 * (p : ℕ) : ℕ) : Num) = false :: encodeNum ((p : ℕ) : Num)
    have h1 : (2 * (p : ℕ) : ℕ) = (PosNum.bit0 p : ℕ) := by rw [PosNum.cast_bit0]; omega
    rw [h1, PosNum.of_to_nat, PosNum.of_to_nat]
    rfl
  | true =>
    change encodeNum ((2 * (p : ℕ) + 1 : ℕ) : Num) = true :: encodeNum ((p : ℕ) : Num)
    have h1 : (2 * (p : ℕ) + 1 : ℕ) = (PosNum.bit1 p : ℕ) := by rw [PosNum.cast_bit1]; omega
    rw [h1, PosNum.of_to_nat, PosNum.of_to_nat]
    rfl

private def vCol (v c : ℕ) : ℕ := 4 * ones v + c
private def eRow (k j : ℕ) : ℕ := 32 * ones k + j
private def rCol (n k c : ℕ) : ℕ := 4 * ones (n + k) + c

private def bits2 (c : ℕ) : List Bool := [c.testBit 0, c.testBit 1]
private def bits5 (j : ℕ) : List Bool :=
  [j.testBit 0, j.testBit 1, j.testBit 2, j.testBit 3, j.testBit 4]

private theorem bitEncode_mul4_add {t c : ℕ} (hc : c < 4) :
    bitEncode (4 * ones t + c) = bits2 c ++ List.replicate (t + 1) true := by
  have hp := ones_pos t
  interval_cases c
  · have h1 : 4 * ones t + 0 = 2 * (2 * ones t + false.toNat) + false.toNat := by simp; omega
    rw [h1, bitEncode_two_mul_add (by simp; omega), bitEncode_two_mul_add hp, bitEncode_ones]; rfl
  · have h1 : 4 * ones t + 1 = 2 * (2 * ones t + false.toNat) + true.toNat := by simp; omega
    rw [h1, bitEncode_two_mul_add (by simp; omega), bitEncode_two_mul_add hp, bitEncode_ones]; rfl
  · have h1 : 4 * ones t + 2 = 2 * (2 * ones t + true.toNat) + false.toNat := by simp; omega
    rw [h1, bitEncode_two_mul_add (by simp), bitEncode_two_mul_add hp, bitEncode_ones]; rfl
  · have h1 : 4 * ones t + 3 = 2 * (2 * ones t + true.toNat) + true.toNat := by simp; omega
    rw [h1, bitEncode_two_mul_add (by simp), bitEncode_two_mul_add hp, bitEncode_ones]; rfl

private theorem bitEncode_mul32_add {t j : ℕ} (hj : j < 32) :
    bitEncode (32 * ones t + j) = bits5 j ++ List.replicate (t + 1) true := by
  have hp := ones_pos t
  have step (m d : ℕ) (hm : 0 < m) (hd : d < 2) :
      bitEncode (2 * m + d) = decide (d = 1) :: bitEncode m := by
    interval_cases d
    · simpa using bitEncode_two_mul_add hm false
    · simpa using bitEncode_two_mul_add hm true
  have heq : 32 * ones t + j =
      2 * (2 * (2 * (2 * (2 * ones t + j / 16) + (j / 8) % 2) + (j / 4) % 2) + (j / 2) % 2) +
        j % 2 := by omega
  rw [heq, step _ _ (by omega) (by omega), step _ _ (by omega) (by omega),
    step _ _ (by omega) (by omega), step _ _ (by omega) (by omega),
    step _ _ hp (by omega), bitEncode_ones]
  have hbits : [decide (j % 2 = 1), decide ((j / 2) % 2 = 1), decide ((j / 4) % 2 = 1),
      decide ((j / 8) % 2 = 1), decide (j / 16 = 1)] = bits5 j := by
    interval_cases j <;> decide
  simpa [List.cons_append] using congrArg (· ++ List.replicate (t + 1) true) hbits

/-! ### The Oredango construction from a graph -/

private def sk1 (r c : ℕ) (flag : Bool) (clue : ℕ) : List (ℕ × ℕ) × Bool × ℕ :=
  ([(r, c)], flag, clue)

private def sk3 (r c0 : ℕ) : List (ℕ × ℕ) × Bool × ℕ :=
  ([(r, c0), (r, c0 + 1), (r, c0 + 2)], true, 1)

private def pairBlock (r₀ c₁ c₂ : ℕ) : List (List (ℕ × ℕ) × Bool × ℕ) :=
  [sk1 r₀ c₁ true 1, sk1 r₀ c₂ true 1,
   sk1 (r₀ + 1) c₁ false 0, sk1 (r₀ + 1) c₂ false 0,
   sk1 (r₀ + 2) c₁ true 0, sk1 (r₀ + 2) c₂ true 0]

private def confBlock (r₀ c₁ c₂ rC : ℕ) : List (List (ℕ × ℕ) × Bool × ℕ) :=
  pairBlock r₀ c₁ c₂ ++ [sk1 (r₀ + 3) c₁ false 0, sk1 (r₀ + 3) c₂ false 0, sk1 (r₀ + 3) rC true 1]

private def edgeSkewers (n k u v : ℕ) : List (List (ℕ × ℕ) × Bool × ℕ) :=
  let R := eRow k
  pairBlock (R 0) (vCol u 0) (vCol v 0) ++
  pairBlock (R 4) (vCol u 1) (vCol v 1) ++
  pairBlock (R 8) (vCol u 2) (vCol v 2) ++
  [sk3 (R 11) (vCol u 0), sk3 (R 15) (vCol v 0)] ++
  confBlock (R 16) (vCol u 0) (vCol v 0) (rCol n k 0) ++
  confBlock (R 20) (vCol u 1) (vCol v 1) (rCol n k 1) ++
  confBlock (R 24) (vCol u 2) (vCol v 2) (rCol n k 2)

private def oredangoOfGraph (n L : ℕ) (es : List (ℕ × ℕ)) : OredangoInstance :=
  (32 * ones L, 4 * ones L, es.zipIdx.flatMap fun p => edgeSkewers n p.2 p.1.1 p.1.2)

/-! ### Structural properties of `pairBlock`, `confBlock`, and `edgeSkewers` -/

private theorem eRow_div32 {k j : ℕ} (hj : j < 32) : eRow k j / 32 = ones k := by
  unfold eRow; omega

private theorem vCol_lt_rCol {n k v c₁ c₂ : ℕ} (hv : v < n) (hc1 : c₁ < 4) :
    vCol v c₁ < rCol n k c₂ := by
  unfold vCol rCol
  have h1 : ones v < ones (n + k) := ones_strictMono (by omega)
  omega

private theorem vCol_inj {u v c₁ c₂ : ℕ} (hc1 : c₁ < 4) (hc2 : c₂ < 4)
    (heq : vCol u c₁ = vCol v c₂) : u = v ∧ c₁ = c₂ := by
  unfold vCol at heq
  exact ⟨ones_injective (by omega), by omega⟩

private theorem rCol_inj {n k₁ k₂ c₁ c₂ : ℕ} (hc1 : c₁ < 4) (hc2 : c₂ < 4)
    (heq : rCol n k₁ c₁ = rCol n k₂ c₂) : k₁ = k₂ ∧ c₁ = c₂ := by
  unfold rCol at heq
  have hk := ones_injective (by omega : ones (n + k₁) = ones (n + k₂))
  exact ⟨by omega, by omega⟩

private theorem mem_zipIdx_get {α : Type} {l : List α} {a : α} {k : ℕ}
    (h : (a, k) ∈ l.zipIdx) : ∃ hk : k < l.length, l[k] = a := by
  have h1 := List.mem_zipIdx h
  exact ⟨by omega, by simpa using h1.2.2.symm⟩

private theorem mem_circles_oredangoOfGraph {n L : ℕ} {es : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ circles (oredangoOfGraph n L es) ↔
      ∃ q ∈ es.zipIdx, p ∈ (edgeSkewers n q.2 q.1.1 q.1.2).flatMap (·.1) := by
  simp only [circles, oredangoOfGraph, List.mem_flatMap]
  constructor
  · rintro ⟨s, ⟨q, hq, hs⟩, hp⟩
    exact ⟨q, hq, s, hs, hp⟩
  · rintro ⟨q, hq, s, hs, hp⟩
    exact ⟨s, ⟨q, hq, hs⟩, hp⟩

private theorem pairBlock_circles (r₀ c₁ c₂ : ℕ) :
    (pairBlock r₀ c₁ c₂).flatMap (·.1) =
      [(r₀, c₁), (r₀, c₂), (r₀ + 1, c₁), (r₀ + 1, c₂), (r₀ + 2, c₁), (r₀ + 2, c₂)] := rfl

private theorem confBlock_circles (r₀ c₁ c₂ rC : ℕ) :
    (confBlock r₀ c₁ c₂ rC).flatMap (·.1) =
      [(r₀, c₁), (r₀, c₂), (r₀ + 1, c₁), (r₀ + 1, c₂), (r₀ + 2, c₁), (r₀ + 2, c₂),
       (r₀ + 3, c₁), (r₀ + 3, c₂), (r₀ + 3, rC)] := rfl

private theorem nodup_append_of_row_lt {xs ys : List (ℕ × ℕ)} (hx : xs.Nodup) (hy : ys.Nodup)
    (B : ℕ) (h1 : ∀ p ∈ xs, p.1 < B) (h2 : ∀ p ∈ ys, B ≤ p.1) : (xs ++ ys).Nodup := by
  rw [List.nodup_append]
  exact ⟨hx, hy, fun a ha b hb heq => by subst heq; have := h1 a ha; have := h2 a hb; omega⟩

private theorem pairBlock_nodup {r₀ c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) :
    ((pairBlock r₀ c₁ c₂).flatMap (·.1)).Nodup := by
  rw [pairBlock_circles]
  have h2 (r : ℕ) : ([(r, c₁), (r, c₂)]).Nodup := by simp [hne]
  change ([(r₀, c₁), (r₀, c₂)] ++
    ([(r₀ + 1, c₁), (r₀ + 1, c₂)] ++ [(r₀ + 2, c₁), (r₀ + 2, c₂)])).Nodup
  refine nodup_append_of_row_lt (h2 r₀) (nodup_append_of_row_lt (h2 (r₀ + 1)) (h2 (r₀ + 2))
    (r₀ + 2)
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> omega)
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> omega))
    (r₀ + 1)
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl <;> omega)
    (fun p hp => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with (rfl | rfl) | (rfl | rfl) <;> omega)

private theorem confBlock_nodup {r₀ c₁ c₂ rC : ℕ} (h12 : c₁ ≠ c₂) (h1r : c₁ ≠ rC) (h2r : c₂ ≠ rC) :
    ((confBlock r₀ c₁ c₂ rC).flatMap (·.1)).Nodup := by
  have hp := pairBlock_nodup (r₀ := r₀) h12
  have htail : ([(r₀ + 3, c₁), (r₀ + 3, c₂), (r₀ + 3, rC)]).Nodup := by
    simp [h12, h1r, h2r]
  change ((pairBlock r₀ c₁ c₂).flatMap (·.1) ++ [(r₀ + 3, c₁), (r₀ + 3, c₂), (r₀ + 3, rC)]).Nodup
  rw [List.nodup_append]
  refine ⟨hp, htail, fun a ha b hb heq => ?_⟩
  subst heq
  rw [pairBlock_circles] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with h | h | h <;> cases h

private theorem mem_pairBlock_row {r₀ c₁ c₂ : ℕ} {p : ℕ × ℕ}
    (h : p ∈ (pairBlock r₀ c₁ c₂).flatMap (·.1)) :
    r₀ ≤ p.1 ∧ p.1 ≤ r₀ + 2 ∧ (p.2 = c₁ ∨ p.2 = c₂) := by
  rw [pairBlock_circles] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem mem_confBlock_row {r₀ c₁ c₂ rC : ℕ} {p : ℕ × ℕ}
    (h : p ∈ (confBlock r₀ c₁ c₂ rC).flatMap (·.1)) :
    r₀ ≤ p.1 ∧ p.1 ≤ r₀ + 3 ∧ (p.2 = c₁ ∨ p.2 = c₂ ∨ p.2 = rC) := by
  rw [confBlock_circles] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem edgeCircles_row_bounds {n k u v : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (edgeSkewers n k u v).flatMap (·.1)) :
    eRow k 0 ≤ p.1 ∧ p.1 ≤ eRow k 27 := by
  simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, sk3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h) | h
  · have := mem_pairBlock_row h; unfold eRow at *; omega
  · have := mem_pairBlock_row h; unfold eRow at *; omega
  · have := mem_pairBlock_row h; unfold eRow at *; omega
  · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> unfold eRow <;> omega
  · have := mem_confBlock_row h; unfold eRow at *; omega
  · have := mem_confBlock_row h; unfold eRow at *; omega
  · have := mem_confBlock_row h; unfold eRow at *; omega

private theorem edgeCircles_row_div {n k u v : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (edgeSkewers n k u v).flatMap (·.1)) : p.1 / 32 = ones k := by
  have ⟨h1, h2⟩ := edgeCircles_row_bounds hp
  unfold eRow at h1 h2
  omega

private theorem nodup_bands :
    ∀ (bs : List (List (ℕ × ℕ) × ℕ × ℕ)),
      (∀ b ∈ bs, b.1.Nodup ∧ ∀ p ∈ b.1, b.2.1 ≤ p.1 ∧ p.1 < b.2.2) →
      bs.Pairwise (fun a b => a.2.2 ≤ b.2.1) → (bs.flatMap (·.1)).Nodup
  | [], _, _ => List.nodup_nil
  | b :: bs, hall, hpw => by
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨hb, hrel⟩ := List.pairwise_cons.1 hpw
    have ⟨hnd, hbd⟩ := hall b (List.mem_cons_self)
    refine ⟨hnd, nodup_bands bs (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hrel,
      fun p hp q hq heq => ?_⟩
    subst heq
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 hq
    have := (hbd p hp).2
    have := ((hall x (List.mem_cons_of_mem _ hx)).2 p hpx).1
    have := hb x hx
    omega

private theorem edgeCircles_nodup {n k u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    ((edgeSkewers n k u v).flatMap (·.1)).Nodup := by
  have hvu (c : ℕ) (hc : c < 4) : vCol u c ≠ vCol v c := fun h => huv (vCol_inj hc hc h).1
  have hur (c : ℕ) (hc : c < 4) : vCol u c ≠ rCol n k c := Nat.ne_of_lt (vCol_lt_rCol hu hc)
  have hvr (c : ℕ) (hc : c < 4) : vCol v c ≠ rCol n k c := Nat.ne_of_lt (vCol_lt_rCol hv hc)
  have hpb (r c : ℕ) (hc : c < 3) :
      ((pairBlock (eRow k r) (vCol u c) (vCol v c)).flatMap (·.1)).Nodup ∧
        ∀ p ∈ (pairBlock (eRow k r) (vCol u c) (vCol v c)).flatMap (·.1),
          eRow k r ≤ p.1 ∧ p.1 < eRow k (r + 3) :=
    ⟨pairBlock_nodup (hvu c (by omega)), fun p hp => by
      have ⟨h1, h2, _⟩ := mem_pairBlock_row hp; unfold eRow at *; omega⟩
  have hcb (r c : ℕ) (hc : c < 3) :
      ((confBlock (eRow k r) (vCol u c) (vCol v c) (rCol n k c)).flatMap (·.1)).Nodup ∧
        ∀ p ∈ (confBlock (eRow k r) (vCol u c) (vCol v c) (rCol n k c)).flatMap (·.1),
          eRow k r ≤ p.1 ∧ p.1 < eRow k (r + 4) :=
    ⟨confBlock_nodup (hvu c (by omega)) (hur c (by omega)) (hvr c (by omega)), fun p hp => by
      have ⟨h1, h2, _⟩ := mem_confBlock_row hp; unfold eRow at *; omega⟩
  have hsk (r w : ℕ) : ((sk3 (eRow k r) (vCol w 0)).1).Nodup ∧
      ∀ p ∈ (sk3 (eRow k r) (vCol w 0)).1, eRow k r ≤ p.1 ∧ p.1 < eRow k (r + 1) :=
    ⟨by simp [sk3], fun p hp => by
      simp only [sk3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> unfold eRow <;> omega⟩
  let bs : List (List (ℕ × ℕ) × ℕ × ℕ) :=
    [((pairBlock (eRow k 0) (vCol u 0) (vCol v 0)).flatMap (·.1), eRow k 0, eRow k 3),
     ((pairBlock (eRow k 4) (vCol u 1) (vCol v 1)).flatMap (·.1), eRow k 4, eRow k 7),
     ((pairBlock (eRow k 8) (vCol u 2) (vCol v 2)).flatMap (·.1), eRow k 8, eRow k 11),
     ((sk3 (eRow k 11) (vCol u 0)).1, eRow k 11, eRow k 12),
     ((sk3 (eRow k 15) (vCol v 0)).1, eRow k 15, eRow k 16),
     ((confBlock (eRow k 16) (vCol u 0) (vCol v 0) (rCol n k 0)).flatMap (·.1),
       eRow k 16, eRow k 20),
     ((confBlock (eRow k 20) (vCol u 1) (vCol v 1) (rCol n k 1)).flatMap (·.1),
       eRow k 20, eRow k 24),
     ((confBlock (eRow k 24) (vCol u 2) (vCol v 2) (rCol n k 2)).flatMap (·.1),
       eRow k 24, eRow k 28)]
  have heq : (edgeSkewers n k u v).flatMap (·.1) = bs.flatMap (·.1) := by
    simp [edgeSkewers, bs, List.flatMap_append, List.append_assoc]
  rw [heq]
  refine nodup_bands bs ?_ ?_
  · intro b hb
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpb 0 0 (by decide)
    · exact hpb 4 1 (by decide)
    · exact hpb 8 2 (by decide)
    · exact hsk 11 u
    · exact hsk 15 v
    · exact hcb 16 0 (by decide)
    · exact hcb 20 1 (by decide)
    · exact hcb 24 2 (by decide)
  · simp [bs, eRow]

private theorem wellFormed_oredangoOfGraph {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hL : n + es.length ≤ L) :
    WellFormed (oredangoOfGraph n L es) := by
  have hm : 0 < 32 * ones L := by have := ones_pos L; omega
  have hn : 0 < 4 * ones L := by have := ones_pos L; omega
  refine ⟨hm, hn, ?_, ?_, ?_⟩
  · intro s hs
    simp only [oredangoOfGraph, List.mem_flatMap] at hs
    obtain ⟨⟨⟨u, v⟩, k⟩, -, hs'⟩ := hs
    simp only [edgeSkewers, pairBlock, confBlock, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs'
    rcases hs' with (((((h | h) | h) | h) | h) | h) | h <;> first
      | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [sk1], by simp [sk1]⟩)
      | (rcases h with rfl | rfl <;> exact ⟨by simp [sk3], by simp [sk3, SideAdjacent]⟩)
      | (rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact ⟨by simp [sk1], by simp [sk1]⟩)
  · intro c hc
    obtain ⟨⟨⟨u, v⟩, k⟩, hmem, hc'⟩ := mem_circles_oredangoOfGraph.1 hc
    dsimp only at hc'
    obtain ⟨hk, hget⟩ := mem_zipIdx_get hmem
    obtain ⟨hu, hv, -⟩ := hb (u, v) (hget ▸ List.getElem_mem hk)
    have hkL : ones k < ones L := ones_strictMono (by omega)
    have huL : ones u < ones L := ones_strictMono (by omega)
    have hvL : ones v < ones L := ones_strictMono (by omega)
    have hnkL : ones (n + k) < ones L := ones_strictMono (by omega)
    have hrow : c.1 < 32 * ones L := by
      have := (edgeCircles_row_bounds hc').2; unfold eRow at this; omega
    change c.1 < 32 * ones L ∧ c.2 < 4 * ones L
    refine ⟨hrow, ?_⟩
    simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, sk3, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with (((((h | h) | h) | h) | h) | h) | h <;> first
      | (rcases (mem_pairBlock_row h).2.2 with h | h <;> rw [h] <;> dsimp only [vCol] <;> omega)
      | (rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only [vCol] <;> omega)
      | (rcases (mem_confBlock_row h).2.2 with h | h | h <;> rw [h] <;>
          dsimp only [vCol, rCol] <;> omega)
  · have hflatEq : circles (oredangoOfGraph n L es) =
        es.zipIdx.flatMap fun p => (edgeSkewers n p.2 p.1.1 p.1.2).flatMap (·.1) := by
      simp only [circles, oredangoOfGraph]
      induction es.zipIdx with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [hflatEq, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨⟨u, v⟩, k⟩ := p
      obtain ⟨hk, hget⟩ := mem_zipIdx_get hp
      have he : (u, v) ∈ es := hget ▸ List.getElem_mem hk
      obtain ⟨hu, hv, huv⟩ := hb (u, v) he
      exact edgeCircles_nodup hu hv huv
    · have hpw : es.zipIdx.Pairwise fun a b => a.2 < b.2 := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [List.getElem_zipIdx, hij]
      exact hpw.imp fun {a b} hab => List.disjoint_left.2 fun c hca hcb => by
        have := ones_injective ((edgeCircles_row_div hca).symm.trans (edgeCircles_row_div hcb))
        omega

/-! ### Column list, soundness, and completeness -/

private def colBlock (k : ℕ) (c : Fin 3) (isFirst : Bool) : List ℕ :=
  let R := eRow k
  [R (4 * c.val), R (4 * c.val + 1), R (4 * c.val + 2), R (if isFirst then 11 else 15),
    R (16 + 4 * c.val), R (16 + 4 * c.val + 1), R (16 + 4 * c.val + 2), R (16 + 4 * c.val + 3)]

private def colRows (es : List (ℕ × ℕ)) (w : ℕ) (c : Fin 3) : List ℕ :=
  es.zipIdx.flatMap fun ⟨(u, v), k⟩ =>
    if w = u then colBlock k c true else if w = v then colBlock k c false else []

private theorem mem_pairBlock_col_iff {r₀ c₁ c₂ C r : ℕ} :
    (r, C) ∈ (pairBlock r₀ c₁ c₂).flatMap (·.1) ↔
      (C = c₁ ∨ C = c₂) ∧ (r = r₀ ∨ r = r₀ + 1 ∨ r = r₀ + 2) := by
  rw [pairBlock_circles]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  tauto

private theorem mem_confBlock_col_iff {r₀ c₁ c₂ rC C r : ℕ} :
    (r, C) ∈ (confBlock r₀ c₁ c₂ rC).flatMap (·.1) ↔
      ((C = c₁ ∨ C = c₂) ∧ (r = r₀ ∨ r = r₀ + 1 ∨ r = r₀ + 2 ∨ r = r₀ + 3)) ∨
        (C = rC ∧ r = r₀ + 3) := by
  rw [confBlock_circles]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  tauto

private theorem mem_edgeCircles_vCol_iff {n k u v w : ℕ} {c : Fin 3} (hu : u < n) (hv : v < n)
    (huv : u ≠ v) (hw : w < n) (r : ℕ) :
    (r, vCol w c.val) ∈ (edgeSkewers n k u v).flatMap (·.1) ↔
      r ∈ (if w = u then colBlock k c true else if w = v then colBlock k c false else []) := by
  have hneqR (d : ℕ) : vCol w c.val ≠ rCol n k d := Nat.ne_of_lt (vCol_lt_rCol hw (by omega))
  have hveq (a d : ℕ) (hd : d < 4) : vCol w c.val = vCol a d ↔ w = a ∧ c.val = d :=
    ⟨fun h => vCol_inj (by omega) hd h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hsk3_u : (r, vCol w c.val) ∈ (sk3 (eRow k 11) (vCol u 0)).1 ↔ r = eRow k 11 ∧ w = u := by
    simp only [sk3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      show vCol u 0 + 1 = vCol u 1 by simp [vCol], show vCol u 0 + 2 = vCol u 2 by simp [vCol],
      hveq u 0 (by decide), hveq u 1 (by decide), hveq u 2 (by decide)]
    omega
  have hsk3_v : (r, vCol w c.val) ∈ (sk3 (eRow k 15) (vCol v 0)).1 ↔ r = eRow k 15 ∧ w = v := by
    simp only [sk3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      show vCol v 0 + 1 = vCol v 1 by simp [vCol], show vCol v 0 + 2 = vCol v 2 by simp [vCol],
      hveq v 0 (by decide), hveq v 1 (by decide), hveq v 2 (by decide)]
    omega
  simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, mem_pairBlock_col_iff, mem_confBlock_col_iff,
    hsk3_u, hsk3_v, hneqR, false_and, or_false,
    hveq u 0 (by decide), hveq u 1 (by decide), hveq u 2 (by decide),
    hveq v 0 (by decide), hveq v 1 (by decide), hveq v 2 (by decide)]
  by_cases hwu : w = u
  · subst hwu
    fin_cases c <;> simp [huv, colBlock, eRow] <;> omega
  · by_cases hwv : w = v
    · subst hwv
      fin_cases c <;> simp [hwu, colBlock, eRow] <;> omega
    · fin_cases c <;> simp [hwu, hwv]

private theorem mem_circles_vCol_iff {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {w : ℕ} (hw : w < n) (c : Fin 3) (r : ℕ) :
    (r, vCol w c.val) ∈ circles (oredangoOfGraph n L es) ↔ r ∈ colRows es w c := by
  rw [mem_circles_oredangoOfGraph, colRows, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨u, v⟩, k⟩, hmem, hr⟩
    obtain ⟨hk, hget⟩ := mem_zipIdx_get hmem
    obtain ⟨hu, hv, huv⟩ := hb (u, v) (hget ▸ List.getElem_mem hk)
    exact ⟨⟨(u, v), k⟩, hmem, (mem_edgeCircles_vCol_iff hu hv huv hw r).1 hr⟩
  · rintro ⟨⟨⟨u, v⟩, k⟩, hmem, hr⟩
    obtain ⟨hk, hget⟩ := mem_zipIdx_get hmem
    obtain ⟨hu, hv, huv⟩ := hb (u, v) (hget ▸ List.getElem_mem hk)
    exact ⟨⟨(u, v), k⟩, hmem, (mem_edgeCircles_vCol_iff hu hv huv hw r).2 hr⟩

private theorem colBlock_pairwise (k : ℕ) (c : Fin 3) (b : Bool) :
    (colBlock k c b).Pairwise (· < ·) := by
  fin_cases c <;> cases b <;> simp [colBlock, eRow]

private theorem colRows_pairwise (es : List (ℕ × ℕ)) (w : ℕ) (c : Fin 3) :
    (colRows es w c).Pairwise (· < ·) := by
  unfold colRows
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact colBlock_pairwise p.2 c true
    · exact colBlock_pairwise p.2 c false
    · exact List.Pairwise.nil
  · have hpw : es.zipIdx.Pairwise fun a b => a.2 < b.2 := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [List.getElem_zipIdx, hij]
    exact hpw.imp fun {a b} hab x hx y hy => by
      have hxb (k : ℕ) (f : Bool) {z : ℕ} (hz : z ∈ colBlock k c f) :
          32 * ones k ≤ z ∧ z < 32 * ones k + 32 := by
        fin_cases c <;> cases f <;>
          simp only [colBlock, eRow, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hz <;>
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      dsimp only at hx hy
      have hxlt : x < 32 * ones a.2 + 32 := by
        split_ifs at hx
        · exact (hxb a.2 true hx).2
        · exact (hxb a.2 false hx).2
        · simp at hx
      have hylt : 32 * ones b.2 ≤ y := by
        split_ifs at hy
        · exact (hxb b.2 true hy).1
        · exact (hxb b.2 false hy).1
        · simp at hy
      have : ones a.2 < ones b.2 := ones_strictMono hab
      omega

private theorem colBlock_mod4 (k : ℕ) (c : Fin 3) (b : Bool) (t : ℕ)
    (ht : t < (colBlock k c b).length) : (colBlock k c b)[t] % 4 = t % 4 := by
  have ht8 : t < 8 := by simpa [colBlock] using ht
  fin_cases c <;> cases b <;> interval_cases t <;> simp [colBlock, eRow] <;> omega

private theorem colRows_mod4 (es : List (ℕ × ℕ)) (w : ℕ) (c : Fin 3)
    (j : ℕ) (hj : j < (colRows es w c).length) :
    (colRows es w c)[j] % 4 = j % 4 := by
  suffices ∀ (zs : List ((ℕ × ℕ) × ℕ)),
      let L := zs.flatMap fun ⟨(u, v), k⟩ =>
        if w = u then colBlock k c true else if w = v then colBlock k c false else []
      L.length % 4 = 0 ∧ ∀ j (hj : j < L.length), L[j] % 4 = j % 4 from (this es.zipIdx).2 j hj
  intro zs
  induction zs with
  | nil => simp
  | cons p zs ih =>
    obtain ⟨⟨u, v⟩, k⟩ := p
    dsimp only at ih ⊢
    rw [List.flatMap_cons]
    have hstep (b : Bool) :
        (colBlock k c b ++ zs.flatMap fun ⟨(u, v), k⟩ =>
          if w = u then colBlock k c true
          else if w = v then colBlock k c false else []).length % 4 = 0 ∧
        ∀ j (hj : j < (colBlock k c b ++ zs.flatMap fun ⟨(u, v), k⟩ =>
          if w = u then colBlock k c true
          else if w = v then colBlock k c false else []).length),
          (colBlock k c b ++ zs.flatMap fun ⟨(u, v), k⟩ =>
            if w = u then colBlock k c true
            else if w = v then colBlock k c false else [])[j] % 4 = j % 4 := by
      have hlen : (colBlock k c b).length = 8 := by simp [colBlock]
      have hih1 : (zs.flatMap fun ⟨(u, v), k⟩ =>
          if w = u then colBlock k c true
          else if w = v then colBlock k c false else []).length % 4 = 0 := ih.1
      refine ⟨by rw [List.length_append, hlen]; omega, fun j hj => ?_⟩
      by_cases hj8 : j < (colBlock k c b).length
      · rw [List.getElem_append_left hj8]
        exact colBlock_mod4 k c b j hj8
      · rw [List.getElem_append_right (Nat.le_of_not_lt hj8)]
        have hjge : 8 ≤ j := by rw [← hlen]; exact Nat.le_of_not_lt hj8
        have hjlt : j - (colBlock k c b).length < (zs.flatMap fun ⟨(u, v), k⟩ =>
            if w = u then colBlock k c true
            else if w = v then colBlock k c false else []).length := by
          rw [List.length_append] at hj; omega
        rw [ih.2 (j - (colBlock k c b).length) hjlt, hlen]
        omega
    split_ifs
    · exact hstep true
    · exact hstep false
    · simpa using ih

private theorem sorted_consec_lt_iff {l : List ℕ} (hp : l.Pairwise (· < ·))
    {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a < b) (hbc : b < c)
    (hmid : ∀ d ∈ l, ¬ (a < d ∧ d < b) ∧ ¬ (b < d ∧ d < c)) :
    ∃ j, ∃ hj : j + 2 < l.length, l[j] = a ∧ l[j + 1] = b ∧ l[j + 2] = c := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
  have hlt := List.pairwise_iff_getElem.1 hp
  have hiab : ia < ib := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hgt
    · exact lt_irrefl _ hab
    · exact lt_asymm hab (hlt ib ia hib hia hgt)
  have hibc : ib < ic := by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hgt
    · exact lt_irrefl _ hbc
    · exact lt_asymm hbc (hlt ic ib hic hib hgt)
  have hibEq : ib = ia + 1 := by
    by_contra h
    have hm := (hmid l[ia + 1] (List.getElem_mem (by omega))).1
    exact hm ⟨hlt ia (ia + 1) hia (by omega) (by omega), hlt (ia + 1) ib (by omega) hib (by omega)⟩
  have hicEq : ic = ib + 1 := by
    by_contra h
    have hm := (hmid l[ib + 1] (List.getElem_mem (by omega))).2
    exact hm ⟨hlt ib (ib + 1) hib (by omega) (by omega), hlt (ib + 1) ic (by omega) hic (by omega)⟩
  exact ⟨ia, by omega, rfl, by congr 1; omega, by congr 1; omega⟩

private theorem colConsec_of_adj {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {w : ℕ} (hw : w < n) (c : Fin 3)
    {j : ℕ} (hj : j + 2 < (colRows es w c).length) :
    ColumnConsecutive (oredangoOfGraph n L es)
      ((colRows es w c)[j], vCol w c.val)
      ((colRows es w c)[j + 1], vCol w c.val)
      ((colRows es w c)[j + 2], vCol w c.val) := by
  have hp := List.pairwise_iff_getElem.1 (colRows_pairwise es w c)
  refine ⟨(mem_circles_vCol_iff hb hw c _).2 (List.getElem_mem _),
    (mem_circles_vCol_iff hb hw c _).2 (List.getElem_mem _),
    (mem_circles_vCol_iff hb hw c _).2 (List.getElem_mem _), rfl, rfl,
    hp j (j + 1) (by omega) (by omega) (by omega),
    hp (j + 1) (j + 2) (by omega) hj (by omega), ?_⟩
  intro d hd hcol
  have hd' : d.1 ∈ colRows es w c := by
    have : (d.1, vCol w c.val) = d := Prod.ext rfl hcol.symm
    exact (mem_circles_vCol_iff hb hw c _).1 (this ▸ hd)
  obtain ⟨id, hid, hdeq⟩ := List.getElem_of_mem hd'
  rw [← hdeq]
  have hord (p q : ℕ) (hp' : p < (colRows es w c).length) (hq' : q < (colRows es w c).length)
      (h : (colRows es w c)[p] < (colRows es w c)[q]) : p < q := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ h
    · exact lt_asymm h (hp q p hq' hp' hgt)
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have := hord _ _ (by omega) hid h1
    have := hord _ _ hid (by omega) h2
    omega
  · have := hord _ _ (by omega) hid h1
    have := hord _ _ hid hj h2
    omega

private theorem black_forced_mod {n L : ℕ} {es : List (ℕ × ℕ)} {black : ℕ × ℕ → Bool}
    (ha : ∀ s ∈ (oredangoOfGraph n L es).2.2, s.2.1 = true → (s.1.filter black).length = s.2.2)
    (w : ℕ) (c : Fin 3) {r : ℕ} (hr : r ∈ colRows es w c) :
    (r % 4 = 0 → black (r, vCol w c.val) = true) ∧
    (r % 4 = 2 → black (r, vCol w c.val) = false) := by
  simp only [colRows, List.mem_flatMap] at hr
  obtain ⟨⟨⟨u, v⟩, k⟩, hmem, hr'⟩ := hr
  have hsk : ∀ s ∈ edgeSkewers n k u v, s ∈ (oredangoOfGraph n L es).2.2 := fun s hs =>
    List.mem_flatMap.2 ⟨⟨(u, v), k⟩, hmem, hs⟩
  have h1 (row col : ℕ) (h : sk1 row col true 1 ∈ edgeSkewers n k u v) :
      black (row, col) = true := by
    have := ha _ (hsk _ h) rfl
    cases hb' : black (row, col) <;> simp [sk1, hb'] at this ⊢
  have h0 (row col : ℕ) (h : sk1 row col true 0 ∈ edgeSkewers n k u v) :
      black (row, col) = false := by
    have := ha _ (hsk _ h) rfl
    cases hb' : black (row, col) <;> simp [sk1, hb'] at this ⊢
  split_ifs at hr' with hwu hwv
  · subst hwu
    fin_cases c <;>
      simp only [colBlock, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr' <;>
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun hm => ?_, fun hm => ?_⟩
    all_goals first
      | (exfalso; unfold eRow at hm; omega)
      | (apply h1; simp [edgeSkewers, pairBlock, confBlock, eRow, Nat.add_assoc])
      | (apply h0; simp [edgeSkewers, pairBlock, confBlock, eRow, Nat.add_assoc])
  · subst hwv
    fin_cases c <;>
      simp only [colBlock, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hr' <;>
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun hm => ?_, fun hm => ?_⟩
    all_goals first
      | (exfalso; unfold eRow at hm; omega)
      | (apply h1; simp [edgeSkewers, pairBlock, confBlock, eRow, Nat.add_assoc])
      | (apply h0; simp [edgeSkewers, pairBlock, confBlock, eRow, Nat.add_assoc])
  · simp at hr'

private theorem black_propagates {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {black : ℕ × ℕ → Bool}
    (ha : ∀ s ∈ (oredangoOfGraph n L es).2.2, s.2.1 = true → (s.1.filter black).length = s.2.2)
    (hd : ∀ a b c, ColumnConsecutive (oredangoOfGraph n L es) a b c →
      ¬ (black a = black b ∧ black b = black c))
    {w : ℕ} (hw : w < n) (c : Fin 3)
    {t : ℕ} (ht : 4 * t + 3 < (colRows es w c).length)
    (hstart : black ((colRows es w c)[4 * t + 3], vCol w c.val) = true) :
    ∀ m, t ≤ m → (hm : 4 * m + 3 < (colRows es w c).length) →
      black ((colRows es w c)[4 * m + 3], vCol w c.val) = true := by
  intro m htm
  induction m with
  | zero =>
    have : t = 0 := by omega
    subst this; intro _; exact hstart
  | succ m ih =>
    intro hm
    by_cases heq : t = m + 1
    · subst heq; exact hstart
    · have hprev := ih (by omega) (by omega)
      have hc1 := hd _ _ _ (colConsec_of_adj hb hw c (j := 4 * m + 3) (by omega))
      have hc2 := hd _ _ _ (colConsec_of_adj hb hw c (j := 4 * m + 5) (by omega))
      have h0 : black ((colRows es w c)[4 * m + 4]'(by omega), vCol w c.val) = true :=
        (black_forced_mod ha w c (List.getElem_mem _)).1 (by rw [colRows_mod4]; omega)
      have h2 : black ((colRows es w c)[4 * m + 6]'(by omega), vCol w c.val) = false :=
        (black_forced_mod ha w c (List.getElem_mem _)).2 (by rw [colRows_mod4]; omega)
      have h1 : black ((colRows es w c)[4 * m + 5]'(by omega), vCol w c.val) = false := by
        cases h : black ((colRows es w c)[4 * m + 5]'(by omega), vCol w c.val)
        · rfl
        · exact absurd ⟨hprev.trans h0.symm, h0.trans h.symm⟩ hc1
      cases h3 : black ((colRows es w c)[4 * (m + 1) + 3], vCol w c.val)
      · exact absurd ⟨h1.trans h2.symm, h2.trans h3.symm⟩ hc2
      · rfl

private theorem edgeRow_cols {n k u v : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (edgeSkewers n k u v).flatMap (·.1)) :
    (p.1 = eRow k 11 → p.2 = vCol u 0 ∨ p.2 = vCol u 1 ∨ p.2 = vCol u 2) ∧
    (p.1 = eRow k 15 → p.2 = vCol v 0 ∨ p.2 = vCol v 1 ∨ p.2 = vCol v 2) ∧
    (p.1 = eRow k 19 → p.2 = vCol u 0 ∨ p.2 = vCol v 0 ∨ p.2 = rCol n k 0) ∧
    (p.1 = eRow k 23 → p.2 = vCol u 1 ∨ p.2 = vCol v 1 ∨ p.2 = rCol n k 1) ∧
    (p.1 = eRow k 27 → p.2 = vCol u 2 ∨ p.2 = vCol v 2 ∨ p.2 = rCol n k 2) ∧
    (p.1 ≠ eRow k 11 → p.1 ≠ eRow k 15 → p.1 ≠ eRow k 19 → p.1 ≠ eRow k 23 → p.1 ≠ eRow k 27 →
      p.2 = vCol u ((p.1 % 32 % 16) / 4) ∨ p.2 = vCol v ((p.1 % 32 % 16) / 4)) := by
  let P : Prop :=
    (p.1 = eRow k 11 → p.2 = vCol u 0 ∨ p.2 = vCol u 1 ∨ p.2 = vCol u 2) ∧
    (p.1 = eRow k 15 → p.2 = vCol v 0 ∨ p.2 = vCol v 1 ∨ p.2 = vCol v 2) ∧
    (p.1 = eRow k 19 → p.2 = vCol u 0 ∨ p.2 = vCol v 0 ∨ p.2 = rCol n k 0) ∧
    (p.1 = eRow k 23 → p.2 = vCol u 1 ∨ p.2 = vCol v 1 ∨ p.2 = rCol n k 1) ∧
    (p.1 = eRow k 27 → p.2 = vCol u 2 ∨ p.2 = vCol v 2 ∨ p.2 = rCol n k 2) ∧
    (p.1 ≠ eRow k 11 → p.1 ≠ eRow k 15 → p.1 ≠ eRow k 19 → p.1 ≠ eRow k 23 → p.1 ≠ eRow k 27 →
      p.2 = vCol u ((p.1 % 32 % 16) / 4) ∨ p.2 = vCol v ((p.1 % 32 % 16) / 4))
  change P
  have hpb (c : ℕ) (hc : c < 3)
      (h : p ∈ (pairBlock (eRow k (4 * c)) (vCol u c) (vCol v c)).flatMap (·.1)) : P := by
    have ⟨h1, h2, hcol⟩ := mem_pairBlock_row h
    refine ⟨fun hr => by unfold eRow at *; omega, fun hr => by unfold eRow at *; omega,
      fun hr => by unfold eRow at *; omega, fun hr => by unfold eRow at *; omega,
      fun hr => by unfold eRow at *; omega, fun _ _ _ _ _ => ?_⟩
    have : (p.1 % 32 % 16) / 4 = c := by unfold eRow at h1 h2; omega
    rwa [this]
  have hcb (c : ℕ) (hc : c < 3)
      (h : p ∈ (confBlock (eRow k (16 + 4 * c)) (vCol u c) (vCol v c)
        (rCol n k c)).flatMap (·.1)) : P := by
    have ⟨h1, h2, _⟩ := mem_confBlock_row h
    rw [mem_confBlock_col_iff] at h
    rcases h with ⟨hcol, _⟩ | ⟨hcol, hr3⟩
    · refine ⟨fun hr => by unfold eRow at *; omega, fun hr => by unfold eRow at *; omega,
        fun hr => by have hc0 : c = 0 := by unfold eRow at *; omega
                     rw [hc0] at hcol; exact hcol.imp id Or.inl,
        fun hr => by have hc1 : c = 1 := by unfold eRow at *; omega
                     rw [hc1] at hcol; exact hcol.imp id Or.inl,
        fun hr => by have hc2 : c = 2 := by unfold eRow at *; omega
                     rw [hc2] at hcol; exact hcol.imp id Or.inl,
        fun _ _ h19 h23 h27 => ?_⟩
      have : (p.1 % 32 % 16) / 4 = c := by unfold eRow at *; omega
      rwa [this]
    · refine ⟨fun hr => by unfold eRow at *; omega, fun hr => by unfold eRow at *; omega,
        fun hr => by have hc0 : c = 0 := by unfold eRow at *; omega
                     rw [hc0] at hcol; exact Or.inr (Or.inr hcol),
        fun hr => by have hc1 : c = 1 := by unfold eRow at *; omega
                     rw [hc1] at hcol; exact Or.inr (Or.inr hcol),
        fun hr => by have hc2 : c = 2 := by unfold eRow at *; omega
                     rw [hc2] at hcol; exact Or.inr (Or.inr hcol),
        fun _ _ h19 h23 h27 => by exfalso; unfold eRow at *; omega⟩
  simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, sk3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((h | h) | h) | h) | h) | h) | h
  · exact hpb 0 (by decide) h
  · exact hpb 1 (by decide) h
  · exact hpb 2 (by decide) h
  · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro hr; unfold eRow at hr; omega)
      | (intro _; simp [vCol])
  · exact hcb 0 (by decide) h
  · exact hcb 1 (by decide) h
  · exact hcb 2 (by decide) h

private theorem colProper_of_feasible {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfeas : OredangoFeasible (oredangoOfGraph n L es)) :
    ∃ col : ℕ → Fin 3, ColProper col es := by
  classical
  obtain ⟨black, ha, -, hc, hd⟩ := hfeas
  have hfirst_choice : ∀ w < n, (∃ e ∈ es, w = e.1 ∨ w = e.2) →
      ∃ c : Fin 3, ∃ h3 : 3 < (colRows es w c).length,
        black ((colRows es w c)[3], vCol w c.val) = true := by
    intro w hw ⟨e, he, hwe⟩
    have hne : ∃ k, ∃ hk : k < es.length, w = es[k].1 ∨ w = es[k].2 := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact ⟨k, hk, hwe⟩
    set k₀ := Nat.find hne with hk₀Def
    have hspec : ∃ hk : k₀ < es.length, w = es[k₀].1 ∨ w = es[k₀].2 := Nat.find_spec hne
    obtain ⟨hk₀, hwk₀⟩ := hspec
    have hmin : ∀ j (hj : j < k₀),
        w ≠ (es[j]'(Nat.lt_trans hj hk₀)).1 ∧ w ≠ (es[j]'(Nat.lt_trans hj hk₀)).2 := by
      intro j hj
      have hnot := Nat.find_min hne (show j < Nat.find hne from hj)
      push Not at hnot
      exact hnot (Nat.lt_trans hj hk₀)
    have hrow3 (c : Fin 3) : ∃ h3 : 3 < (colRows es w c).length,
        (colRows es w c)[3] = eRow k₀ (if w = es[k₀].1 then 11 else 15) := by
      have hsplit : es.zipIdx = (es.take k₀).zipIdx ++
          (es[k₀], k₀) :: (es.drop (k₀ + 1)).zipIdx (k₀ + 1) := by
        have h1 : es = es.take k₀ ++ es[k₀] :: es.drop (k₀ + 1) := by
          calc es = es.take k₀ ++ es.drop k₀ := (List.take_append_drop k₀ es).symm
            _ = es.take k₀ ++ es[k₀] :: es.drop (k₀ + 1) := by rw [List.cons_getElem_drop_succ]
        have h2 := congrArg List.zipIdx h1
        rw [List.zipIdx_append, List.zipIdx_cons, List.length_take_of_le (by omega)] at h2
        simpa using h2
      have hpre : ((es.take k₀).zipIdx.flatMap fun ⟨(u, v), k⟩ =>
          if w = u then colBlock k c true else if w = v then colBlock k c false else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        rintro ⟨⟨u, v⟩, k⟩ hmem
        obtain ⟨hklt', huv'⟩ := mem_zipIdx_get hmem
        have hklt : k < k₀ := by have := List.length_take_le k₀ es; omega
        have huv : es[k]'(Nat.lt_trans hklt hk₀) = (u, v) := by
          simp only [List.getElem_take] at huv'; exact huv'
        have hnm := hmin k hklt
        rw [huv] at hnm
        simp [hnm.1, hnm.2]
      have hcolEq : colRows es w c =
          (if w = es[k₀].1 then colBlock k₀ c true else colBlock k₀ c false) ++
          ((es.drop (k₀ + 1)).zipIdx (k₀ + 1)).flatMap (fun ⟨(u, v), k⟩ =>
            if w = u then colBlock k c true else if w = v then colBlock k c false else []) := by
        unfold colRows
        rw [hsplit, List.flatMap_append, hpre, List.nil_append, List.flatMap_cons]
        rcases hwk₀ with h1 | h2
        · simp [h1]
        · by_cases h1 : w = es[k₀].1 <;> simp [h1, h2]
      have hlen3 : 3 < (colRows es w c).length := by
        rw [hcolEq, List.length_append]
        split_ifs <;> simp [colBlock] <;> omega
      refine ⟨hlen3, ?_⟩
      have hget' (b : Bool) (h : (if w = es[k₀].1 then true else false) = b) :
          (colRows es w c)[3] = (colBlock k₀ c b)[3]'(by simp [colBlock]) := by
        have hcolEq' : colRows es w c = colBlock k₀ c b ++
            ((es.drop (k₀ + 1)).zipIdx (k₀ + 1)).flatMap (fun ⟨(u, v), k⟩ =>
              if w = u then colBlock k c true else if w = v then colBlock k c false else []) := by
          by_cases h1 : w = es[k₀].1
          · rw [ite_eq_left h1] at h; subst h; simpa [h1] using hcolEq
          · rw [ite_eq_right h1] at h; subst h; simpa [h1] using hcolEq
        simp only [hcolEq',
          List.getElem_append_left (by simp [colBlock] : 3 < (colBlock k₀ c b).length)]
      by_cases h1 : w = es[k₀].1
      · rw [hget' true (by simp [h1]), ite_eq_left h1]; rfl
      · rw [hget' false (by simp [h1]), ite_eq_right h1]; rfl
    let r₀ := eRow k₀ (if w = es[k₀].1 then 11 else 15)
    have hsk3 : sk3 r₀ (vCol w 0) ∈ (oredangoOfGraph n L es).2.2 := by
      refine List.mem_flatMap.2 ⟨(es[k₀], k₀),
        List.mem_iff_getElem.2 ⟨k₀, by simp [hk₀], by simp⟩, ?_⟩
      by_cases h1 : w = es[k₀].1
      · simp only [r₀, ite_eq_left h1]; rw [h1]; simp [edgeSkewers]
      · have h2 : w = es[k₀].2 := hwk₀.resolve_left h1
        simp only [r₀, ite_eq_right h1]; rw [h2]; simp [edgeSkewers]
    have hcnt := ha _ hsk3 rfl
    simp only [sk3, List.filter_cons, List.filter_nil] at hcnt
    have hex : ∃ c : Fin 3, black (r₀, vCol w c.val) = true := by
      cases h0 : black (r₀, vCol w 0)
      · cases h1 : black (r₀, vCol w 0 + 1)
        · cases h2 : black (r₀, vCol w 0 + 2)
          · simp [h0, h1, h2] at hcnt
          · exact ⟨2, by simpa [vCol] using h2⟩
        · exact ⟨1, by simpa [vCol] using h1⟩
      · exact ⟨0, h0⟩
    obtain ⟨c, hbc⟩ := hex
    obtain ⟨h3, hr3⟩ := hrow3 c
    exact ⟨c, h3, by rw [hr3]; exact hbc⟩
  let col : ℕ → Fin 3 := fun w =>
    if h : w < n ∧ ∃ e ∈ es, w = e.1 ∨ w = e.2 then (hfirst_choice w h.1 h.2).choose else 0
  refine ⟨col, fun e he heq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  rcases hkuv : es[k] with ⟨u, v⟩
  rw [hkuv] at heq
  have heUV : (u, v) ∈ es := hkuv ▸ List.getElem_mem hk
  obtain ⟨hu, hv, huv⟩ := hb (u, v) heUV
  obtain ⟨c, hcu⟩ : ∃ c : Fin 3, col u = c := ⟨col u, rfl⟩
  have hcv : col v = c := heq.symm.trans hcu
  have hbw3 (w : ℕ) (hw : w < n) (hex : ∃ e ∈ es, w = e.1 ∨ w = e.2) (hcw : col w = c) :
      ∃ h3 : 3 < (colRows es w c).length, black ((colRows es w c)[3], vCol w c.val) = true := by
    have hs := (hfirst_choice w hw hex).choose_spec
    have hce : (hfirst_choice w hw hex).choose = c := by
      rw [← hcw]; dsimp [col]; rw [dite_eq_left ⟨hw, hex⟩]
    rwa [hce] at hs
  let rC := eRow k (16 + 4 * c.val + 3)
  have hzipMem : ((u, v), k) ∈ es.zipIdx :=
    List.mem_iff_getElem.2 ⟨k, by simp [hk], by simp [hkuv]⟩
  have hmemU : rC ∈ colRows es u c :=
    List.mem_flatMap.2 ⟨((u, v), k), hzipMem, by simp [colBlock, rC]⟩
  have hmemV : rC ∈ colRows es v c :=
    List.mem_flatMap.2 ⟨((u, v), k), hzipMem, by simp [huv.symm, colBlock, rC]⟩
  have hblack_at (w : ℕ) (hw : w < n)
      (h3 : ∃ h : 3 < (colRows es w c).length, black ((colRows es w c)[3], vCol w c.val) = true)
      (hmem : rC ∈ colRows es w c) : black (rC, vCol w c.val) = true := by
    obtain ⟨h3', hb3⟩ := h3
    obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem hmem
    have hmod : idx % 4 = 3 := by
      have hm := colRows_mod4 es w c idx hidx
      rw [hidxEq] at hm
      have : rC % 4 = 3 := by unfold rC eRow; omega
      omega
    have hidxForm : 4 * (idx / 4) + 3 = idx := by omega
    rw [← hidxEq]
    simpa [hidxForm] using
      black_propagates hb ha hd hw c (t := 0) h3' hb3 (idx / 4) (Nat.zero_le _) (by omega)
  have hbuC : black (rC, vCol u c.val) = true :=
    hblack_at u hu (hbw3 u hu ⟨(u, v), heUV, Or.inl rfl⟩ hcu) hmemU
  have hbvC : black (rC, vCol v c.val) = true :=
    hblack_at v hv (hbw3 v hv ⟨(u, v), heUV, Or.inr rfl⟩ hcv) hmemV
  have hbrC : black (rC, rCol n k c.val) = true := by
    have hsk : sk1 rC (rCol n k c.val) true 1 ∈ (oredangoOfGraph n L es).2.2 :=
      List.mem_flatMap.2 ⟨((u, v), k), hzipMem, by
        fin_cases c <;> simp [rC, edgeSkewers, confBlock, eRow, Nat.add_assoc]⟩
    have hcnt := ha _ hsk rfl
    cases hb' : black (rC, rCol n k c.val) <;> simp [sk1, hb'] at hcnt ⊢
  have hrow_only : ∀ d ∈ circles (oredangoOfGraph n L es), d.1 = rC →
      d.2 = vCol u c.val ∨ d.2 = vCol v c.val ∨ d.2 = rCol n k c.val := by
    intro d hd hdr
    obtain ⟨⟨⟨u', v'⟩, k'⟩, hmem', hd'⟩ := mem_circles_oredangoOfGraph.1 hd
    have hdiv := edgeCircles_row_div hd'
    rw [hdr, eRow_div32 (by omega)] at hdiv
    have hk' : k' = k := ones_injective hdiv.symm
    subst hk'
    have huv' : (u', v') = (u, v) := by
      obtain ⟨_, hget⟩ := mem_zipIdx_get hmem'
      exact hget.symm.trans hkuv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv'
    have hdCols := edgeRow_cols hd'
    fin_cases c
    · exact hdCols.2.2.1 hdr
    · exact hdCols.2.2.2.1 hdr
    · exact hdCols.2.2.2.2.1 hdr
  have hmemR : (rC, rCol n k c.val) ∈ circles (oredangoOfGraph n L es) := by
    refine mem_circles_oredangoOfGraph.2 ⟨((u, v), k), hzipMem, ?_⟩
    fin_cases c <;> simp [rC, edgeSkewers, confBlock, sk1, eRow]
  have hmemUC : (rC, vCol u c.val) ∈ circles (oredangoOfGraph n L es) :=
    (mem_circles_vCol_iff hb hu c rC).2 hmemU
  have hmemVC : (rC, vCol v c.val) ∈ circles (oredangoOfGraph n L es) :=
    (mem_circles_vCol_iff hb hv c rC).2 hmemV
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have hvu : vCol u c.val < vCol v c.val :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (ones_strictMono hlt) (by decide)) _
    have hvr : vCol v c.val < rCol n k c.val := vCol_lt_rCol hv (by omega)
    exact hc _ _ _ ⟨hmemUC, hmemVC, hmemR, rfl, rfl, hvu, hvr, fun d hd hdr => by
      dsimp only
      rcases hrow_only d hd hdr with h | h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩⟩
      ⟨hbuC.trans hbvC.symm, hbvC.trans hbrC.symm⟩
  · have hvu : vCol v c.val < vCol u c.val :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (ones_strictMono hgt) (by decide)) _
    have hur : vCol u c.val < rCol n k c.val := vCol_lt_rCol hu (by omega)
    exact hc _ _ _ ⟨hmemVC, hmemUC, hmemR, rfl, rfl, hvu, hur, fun d hd hdr => by
      dsimp only
      rcases hrow_only d hd hdr with h | h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩⟩
      ⟨hbvC.trans hbuC.symm, hbuC.trans hbrC.symm⟩

private def varBit (n : ℕ) (col : ℕ → Fin 3) (C : ℕ) : Bool :=
  if C < 4 * ones n then decide ((col (C / 4).log2).val = C % 4) else true

private def coloring (n : ℕ) (col : ℕ → Fin 3) (cell : ℕ × ℕ) : Bool :=
  match cell.1 % 4 with
  | 0 => true
  | 1 => !varBit n col cell.2
  | 2 => false
  | _ => varBit n col cell.2

private theorem varBit_vCol {n v c : ℕ} (hv : v < n) (hc : c < 3) (col : ℕ → Fin 3) :
    varBit n col (vCol v c) = decide ((col v).val = c) := by
  have hlt : vCol v c < 4 * ones n := by unfold vCol; have := ones_strictMono hv; omega
  have hdiv : vCol v c / 4 = ones v := by unfold vCol; omega
  have hmod : vCol v c % 4 = c := by unfold vCol; omega
  simp [varBit, hlt, hdiv, hmod, log2_ones]

private theorem varBit_rCol {n k c : ℕ} (col : ℕ → Fin 3) :
    varBit n col (rCol n k c) = true := by
  have hge : ¬ rCol n k c < 4 * ones n := by
    unfold rCol; have : ones n ≤ ones (n + k) := ones_strictMono.monotone (by omega); omega
  simp [varBit, hge]

private theorem feasible_of_colProper {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hcol : ∃ col : ℕ → Fin 3, ColProper col es) :
    OredangoFeasible (oredangoOfGraph n L es) := by
  obtain ⟨col, hprop⟩ := hcol
  have hpb_a {r₀ c₁ c₂ : ℕ} (hmod : r₀ % 4 = 0) :
      ∀ s ∈ pairBlock r₀ c₁ c₂, s.2.1 = true → (s.1.filter (coloring n col)).length = s.2.2 := by
    intro s hs hf
    simp only [pairBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sk1, coloring, hmod, show (r₀ + 2) % 4 = 2 by omega] at hf ⊢
  have hcb_a {r₀ c₁ c₂ k c : ℕ} (hmod : r₀ % 4 = 0) :
      ∀ s ∈ confBlock r₀ c₁ c₂ (rCol n k c), s.2.1 = true →
        (s.1.filter (coloring n col)).length = s.2.2 := by
    intro s hs hf
    simp only [confBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | rfl | rfl | rfl
    · exact hpb_a hmod s hs hf
    · simp [sk1] at hf
    · simp [sk1] at hf
    · simp [sk1, coloring, show (r₀ + 3) % 4 = 3 by omega, varBit_rCol]
  have hsk3_a {row w : ℕ} (hw : w < n) (hmod : row % 4 = 3) :
      ((sk3 row (vCol w 0)).1.filter (coloring n col)).length = 1 := by
    simp only [sk3, List.filter_cons, List.filter_nil, coloring, hmod,
      show vCol w 0 + 1 = vCol w 1 by simp [vCol], show vCol w 0 + 2 = vCol w 2 by simp [vCol],
      varBit_vCol hw (by decide : 0 < 3), varBit_vCol hw (by decide : 1 < 3),
      varBit_vCol hw (by decide : 2 < 3)]
    generalize col w = cw
    fin_cases cw <;> simp
  refine ⟨coloring n col, ?_, ?_, ?_, ?_⟩
  · intro s hs hflag
    simp only [oredangoOfGraph, List.mem_flatMap] at hs
    obtain ⟨⟨⟨u, v⟩, k⟩, hmem, hs'⟩ := hs
    obtain ⟨hk, hget⟩ := mem_zipIdx_get hmem
    obtain ⟨hu, hv, -⟩ := hb (u, v) (hget ▸ List.getElem_mem hk)
    simp only [edgeSkewers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with (((((h | h) | h) | h) | h) | h) | h <;> first
      | exact hpb_a (by unfold eRow; omega) s h hflag
      | exact hcb_a (by unfold eRow; omega) s h hflag
      | (rcases h with rfl | rfl
         · exact hsk3_a hu (by unfold eRow; omega)
         · exact hsk3_a hv (by unfold eRow; omega))
  · intro s hs k hk
    simp only [oredangoOfGraph, List.mem_flatMap] at hs
    obtain ⟨⟨⟨u, v⟩, k'⟩, hmem, hs'⟩ := hs
    obtain ⟨hk', hget⟩ := mem_zipIdx_get hmem
    obtain ⟨hu, hv, -⟩ := hb (u, v) (hget ▸ List.getElem_mem hk')
    have hsk3_b {row w : ℕ} (hw : w < n) (hmod : row % 4 = 3)
        (hk' : k + 2 < (sk3 row (vCol w 0)).1.length) :
        ¬ (coloring n col (sk3 row (vCol w 0)).1[k] = coloring n col (sk3 row (vCol w 0)).1[k + 1] ∧
          coloring n col (sk3 row (vCol w 0)).1[k + 1] =
            coloring n col (sk3 row (vCol w 0)).1[k + 2]) := by
      have hk0 : k = 0 := by simp [sk3] at hk'; omega
      subst hk0
      simp only [sk3, List.getElem_cons_zero, List.getElem_cons_succ, coloring, hmod,
        show vCol w 0 + 1 = vCol w 1 by simp [vCol], show vCol w 0 + 2 = vCol w 2 by simp [vCol],
        varBit_vCol hw (by decide : 0 < 3), varBit_vCol hw (by decide : 1 < 3),
        varBit_vCol hw (by decide : 2 < 3)]
      generalize col w = cw
      fin_cases cw <;> decide
    simp only [edgeSkewers, pairBlock, confBlock, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs'
    rcases hs' with (((((h | h) | h) | h) | h) | h) | h <;> first
      | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sk1] at hk)
      | (rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [sk1] at hk)
      | (rcases h with rfl | rfl
         · exact hsk3_b hu (by unfold eRow; omega) hk
         · exact hsk3_b hv (by unfold eRow; omega) hk)
  · intro a b d hrc hsame
    obtain ⟨ha, hb', hd', hab1, hbd1, hab2, hbd2, -⟩ := hrc
    obtain ⟨⟨⟨u, v⟩, k⟩, hmem, ha'⟩ := mem_circles_oredangoOfGraph.1 ha
    obtain ⟨⟨⟨u2, v2⟩, k2⟩, hmem2, hb''⟩ := mem_circles_oredangoOfGraph.1 hb'
    obtain ⟨⟨⟨u3, v3⟩, k3⟩, hmem3, hd''⟩ := mem_circles_oredangoOfGraph.1 hd'
    have hk2 : k2 = k := ones_injective <| by
      rw [← edgeCircles_row_div hb'', ← hab1, edgeCircles_row_div ha']
    have hk3 : k3 = k := ones_injective <| by
      rw [← edgeCircles_row_div hd'', ← hbd1, ← hab1, edgeCircles_row_div ha']
    subst k2 k3
    obtain ⟨hk, hget1⟩ := mem_zipIdx_get hmem
    obtain ⟨_, hget2⟩ := mem_zipIdx_get hmem2
    obtain ⟨_, hget3⟩ := mem_zipIdx_get hmem3
    have he : (u, v) ∈ es := hget1 ▸ List.getElem_mem hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hget1.symm.trans hget2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hget1.symm.trans hget3)
    obtain ⟨hu, hv, -⟩ := hb (u, v) he
    have hneCol : col u ≠ col v := hprop (u, v) he
    have htriple (w : ℕ) (hw : w < n) (row : ℕ) (hmod : row % 4 = 3) (haR : a.1 = row)
        (ha1 : a.2 = vCol w 0 ∨ a.2 = vCol w 1 ∨ a.2 = vCol w 2)
        (hb1 : b.2 = vCol w 0 ∨ b.2 = vCol w 1 ∨ b.2 = vCol w 2)
        (hd1 : d.2 = vCol w 0 ∨ d.2 = vCol w 1 ∨ d.2 = vCol w 2) : False := by
      have hord : a.2 = vCol w 0 ∧ b.2 = vCol w 1 ∧ d.2 = vCol w 2 := by
        rcases ha1 with h1 | h1 | h1 <;> rcases hb1 with h2 | h2 | h2 <;>
          rcases hd1 with h3 | h3 | h3 <;> unfold vCol at * <;> omega
      simp only [coloring, ← hbd1, ← hab1, haR, hmod, hord.1, hord.2.1, hord.2.2,
        varBit_vCol hw (by decide : 0 < 3), varBit_vCol hw (by decide : 1 < 3),
        varBit_vCol hw (by decide : 2 < 3)] at hsame
      generalize col w = cw at hsame
      fin_cases cw <;> simp at hsame
    have hconf (c : ℕ) (hcLt : c < 3) (row : ℕ) (hmod : row % 4 = 3) (haR : a.1 = row)
        (ha1 : a.2 = vCol u c ∨ a.2 = vCol v c ∨ a.2 = rCol n k c)
        (hb1 : b.2 = vCol u c ∨ b.2 = vCol v c ∨ b.2 = rCol n k c)
        (hd1 : d.2 = vCol u c ∨ d.2 = vCol v c ∨ d.2 = rCol n k c) : False := by
      have hur : vCol u c < rCol n k c := vCol_lt_rCol (k := k) (c₂ := c) hu (by omega : c < 4)
      have hvr : vCol v c < rCol n k c := vCol_lt_rCol (k := k) (c₂ := c) hv (by omega : c < 4)
      have hord : (a.2 = vCol u c ∧ b.2 = vCol v c ∧ d.2 = rCol n k c) ∨
          (a.2 = vCol v c ∧ b.2 = vCol u c ∧ d.2 = rCol n k c) := by
        rcases ha1 with h1 | h1 | h1 <;> rcases hb1 with h2 | h2 | h2 <;>
          rcases hd1 with h3 | h3 | h3 <;>
          first | exact Or.inl ⟨h1, h2, h3⟩ | exact Or.inr ⟨h1, h2, h3⟩ | (exfalso; omega)
      rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        simp only [coloring, ← hbd1, ← hab1, haR, hmod, h1, h2, h3,
          varBit_vCol hu hcLt, varBit_vCol hv hcLt, varBit_rCol] at hsame
      · exact hneCol (Fin.ext ((by simpa using hsame.1.trans hsame.2 : (col u).val = c).trans
          (by simpa using hsame.2 : (col v).val = c).symm))
      · exact hneCol (Fin.ext ((by simpa using hsame.2 : (col u).val = c).trans
          (by simpa using hsame.1.trans hsame.2 : (col v).val = c).symm))
    have haC := edgeRow_cols ha'
    have hbC := edgeRow_cols hb''
    have hdC := edgeRow_cols hd''
    by_cases h11 : a.1 = eRow k 11
    · exact htriple u hu _ (by unfold eRow; omega) h11 (haC.1 h11)
        (hbC.1 (hab1.symm.trans h11)) (hdC.1 ((hab1.trans hbd1).symm.trans h11))
    · by_cases h15 : a.1 = eRow k 15
      · exact htriple v hv _ (by unfold eRow; omega) h15 (haC.2.1 h15)
          (hbC.2.1 (hab1.symm.trans h15)) (hdC.2.1 ((hab1.trans hbd1).symm.trans h15))
      · by_cases h19 : a.1 = eRow k 19
        · exact hconf 0 (by decide) _ (by unfold eRow; omega) h19 (haC.2.2.1 h19)
            (hbC.2.2.1 (hab1.symm.trans h19)) (hdC.2.2.1 ((hab1.trans hbd1).symm.trans h19))
        · by_cases h23 : a.1 = eRow k 23
          · exact hconf 1 (by decide) _ (by unfold eRow; omega) h23 (haC.2.2.2.1 h23)
              (hbC.2.2.2.1 (hab1.symm.trans h23)) (hdC.2.2.2.1 ((hab1.trans hbd1).symm.trans h23))
          · by_cases h27 : a.1 = eRow k 27
            · exact hconf 2 (by decide) _ (by unfold eRow; omega) h27 (haC.2.2.2.2.1 h27)
                (hbC.2.2.2.2.1 (hab1.symm.trans h27))
                (hdC.2.2.2.2.1 ((hab1.trans hbd1).symm.trans h27))
            · have ha2 := haC.2.2.2.2.2 h11 h15 h19 h23 h27
              have hb2 := hbC.2.2.2.2.2 (hab1 ▸ h11) (hab1 ▸ h15) (hab1 ▸ h19) (hab1 ▸ h23)
                (hab1 ▸ h27)
              have hd2 := hdC.2.2.2.2.2 ((hab1.trans hbd1) ▸ h11) ((hab1.trans hbd1) ▸ h15)
                ((hab1.trans hbd1) ▸ h19) ((hab1.trans hbd1) ▸ h23) ((hab1.trans hbd1) ▸ h27)
              rw [← hab1] at hb2
              rw [← hab1.trans hbd1] at hd2
              rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
                rcases hd2 with h3 | h3 <;> omega
  · intro a b d hcc hsame
    obtain ⟨ha, hb', hd', hab2, hbd2, hab1, hbd1, hmid⟩ := hcc
    have hcolKind : (∃ w < n, ∃ c : Fin 3, a.2 = vCol w c.val) ∨
        (∃ k < es.length, ∃ c : Fin 3, a.2 = rCol n k c.val) := by
      obtain ⟨⟨⟨u, v⟩, k⟩, hmem, ha'⟩ := mem_circles_oredangoOfGraph.1 ha
      obtain ⟨hk, hget⟩ := mem_zipIdx_get hmem
      obtain ⟨hu, hv, -⟩ := hb (u, v) (hget ▸ List.getElem_mem hk)
      have hpb (c : Fin 3) (h : a.2 = vCol u c.val ∨ a.2 = vCol v c.val) :
          (∃ w < n, ∃ c : Fin 3, a.2 = vCol w c.val) ∨
            (∃ k < es.length, ∃ c : Fin 3, a.2 = rCol n k c.val) :=
        h.elim (fun h => Or.inl ⟨u, hu, c, h⟩) (fun h => Or.inl ⟨v, hv, c, h⟩)
      have hcb (c : Fin 3) (h : a.2 = vCol u c.val ∨ a.2 = vCol v c.val ∨ a.2 = rCol n k c.val) :
          (∃ w < n, ∃ c : Fin 3, a.2 = vCol w c.val) ∨
            (∃ k < es.length, ∃ c : Fin 3, a.2 = rCol n k c.val) :=
        h.elim (fun h => Or.inl ⟨u, hu, c, h⟩)
          (fun h => h.elim (fun h => Or.inl ⟨v, hv, c, h⟩) (fun h => Or.inr ⟨k, hk, c, h⟩))
      simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, sk3, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with (((((h | h) | h) | h) | h) | h) | h
      · exact hpb 0 (mem_pairBlock_row h).2.2
      · exact hpb 1 (mem_pairBlock_row h).2.2
      · exact hpb 2 (mem_pairBlock_row h).2.2
      · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inl ⟨u, hu, 0, rfl⟩
        · exact Or.inl ⟨u, hu, 1, by simp [vCol]⟩
        · exact Or.inl ⟨u, hu, 2, by simp [vCol]⟩
        · exact Or.inl ⟨v, hv, 0, rfl⟩
        · exact Or.inl ⟨v, hv, 1, by simp [vCol]⟩
        · exact Or.inl ⟨v, hv, 2, by simp [vCol]⟩
      · exact hcb 0 (mem_confBlock_row h).2.2
      · exact hcb 1 (mem_confBlock_row h).2.2
      · exact hcb 2 (mem_confBlock_row h).2.2
    rcases hcolKind with ⟨w, hw, c, hwa⟩ | ⟨k, -, c, hka⟩
    · have haR : a.1 ∈ colRows es w c := (mem_circles_vCol_iff hb hw c _).1 (by rwa [← hwa])
      have hbR : b.1 ∈ colRows es w c := (mem_circles_vCol_iff hb hw c _).1 (by rwa [← hwa, hab2])
      have hdR : d.1 ∈ colRows es w c :=
        (mem_circles_vCol_iff hb hw c _).1 (by rwa [← hwa, hab2, hbd2])
      have hmidR : ∀ r ∈ colRows es w c, ¬ (a.1 < r ∧ r < b.1) ∧ ¬ (b.1 < r ∧ r < d.1) :=
        fun r hr => hmid (r, a.2) (by rw [hwa]; exact (mem_circles_vCol_iff hb hw c r).2 hr) rfl
      obtain ⟨j, hj, hja, hjb, hjd⟩ :=
        sorted_consec_lt_iff (colRows_pairwise es w c) haR hbR hdR hab1 hbd1 hmidR
      have hma : a.1 % 4 = j % 4 := by rw [← hja, colRows_mod4]
      have hmb : b.1 % 4 = (j + 1) % 4 := by rw [← hjb, colRows_mod4]
      have hmd : d.1 % 4 = (j + 2) % 4 := by rw [← hjd, colRows_mod4]
      simp only [coloring, ← hbd2, ← hab2, hma, hmb, hmd] at hsame
      have hmod4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmod4 with hm | hm | hm | hm <;> cases hvb : varBit n col a.2 <;>
        simp [hm, hvb, Nat.add_mod] at hsame
    · have hrUniq : ∀ p ∈ circles (oredangoOfGraph n L es), p.2 = rCol n k c.val →
          p.1 = eRow k (16 + 4 * c.val + 3) := by
        intro p hp hpc
        obtain ⟨⟨⟨u', v'⟩, k'⟩, hmem', hp'⟩ := mem_circles_oredangoOfGraph.1 hp
        obtain ⟨hk', hget⟩ := mem_zipIdx_get hmem'
        obtain ⟨hu', hv', -⟩ := hb (u', v') (hget ▸ List.getElem_mem hk')
        have hnoV (w : ℕ) (hw' : w < n) (d : ℕ) (hd : d < 4) : vCol w d ≠ rCol n k c.val :=
          Nat.ne_of_lt (vCol_lt_rCol hw' hd)
        have hpb (d : ℕ) (hd : d < 3)
            (h : p ∈ (pairBlock (eRow k' (4 * d)) (vCol u' d) (vCol v' d)).flatMap (·.1)) :
            p.1 = eRow k (16 + 4 * c.val + 3) := by
          rcases (mem_pairBlock_row h).2.2 with h1 | h1 <;> rw [h1] at hpc
          · exact absurd hpc (hnoV u' hu' d (by omega))
          · exact absurd hpc (hnoV v' hv' d (by omega))
        have hcb (d : ℕ) (hd : d < 3)
            (h : p ∈ (confBlock (eRow k' (16 + 4 * d)) (vCol u' d) (vCol v' d)
              (rCol n k' d)).flatMap (·.1)) : p.1 = eRow k (16 + 4 * c.val + 3) := by
          rw [mem_confBlock_col_iff] at h
          rcases h with ⟨h1 | h1, _⟩ | ⟨h1, h2⟩
          · rw [hpc] at h1; exact absurd h1.symm (hnoV u' hu' d (by omega))
          · rw [hpc] at h1; exact absurd h1.symm (hnoV v' hv' d (by omega))
          · rw [hpc] at h1; obtain ⟨rfl, hcEq⟩ := rCol_inj (by omega) (by omega) h1
            rw [h2, hcEq]; rfl
        simp only [edgeSkewers, List.flatMap_append, List.mem_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, sk3, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with (((((h | h) | h) | h) | h) | h) | h
        · exact hpb 0 (by decide) h
        · exact hpb 1 (by decide) h
        · exact hpb 2 (by decide) h
        · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> first
            | exact absurd hpc (hnoV u' hu' 0 (by decide))
            | exact absurd hpc (by simpa [vCol] using hnoV u' hu' 1 (by decide))
            | exact absurd hpc (by simpa [vCol] using hnoV u' hu' 2 (by decide))
            | exact absurd hpc (hnoV v' hv' 0 (by decide))
            | exact absurd hpc (by simpa [vCol] using hnoV v' hv' 1 (by decide))
            | exact absurd hpc (by simpa [vCol] using hnoV v' hv' 2 (by decide))
        · exact hcb 0 (by decide) h
        · exact hcb 1 (by decide) h
        · exact hcb 2 (by decide) h
      have ha1 := hrUniq a ha hka
      have hb1 := hrUniq b hb' (by rw [← hab2, hka])
      omega

private theorem oredangoOfGraph_feasible_iff {n L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    OredangoFeasible (oredangoOfGraph n L es) ↔ ∃ col : ℕ → Fin 3, ColProper col es :=
  ⟨colProper_of_feasible hb, feasible_of_colProper hb⟩

/-! ### Quadratic padding machine (`sqPad`) -/

private def sqPad (x : List Bool) : List Bool :=
  List.replicate (x.length * x.length) false

private theorem isPolyTime_sqPad : IsPolyTime sqPad := by
  let prog : Fin 5 → Turing.TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 5) Bool
    | 0 => Cslib.Complexity.PolynomialEncoding.splitB (0 : Fin 5) 1 2 some id id 0 1
    | 1 => .pop 1 (fun _ o => o.isSome) (.branch id (.goto fun _ => 2) (.goto fun _ => 4))
    | 2 => .pop 2 (fun _ o => o.isSome) (.branch id
        (.push 4 (fun _ => false) (.push 3 (fun _ => true) (.goto fun _ => 2)))
        (.goto fun _ => 3))
    | 3 => MetaMathlibExt.TM2Program.moveB 3 2 some id 3 1
    | 4 => .halt
  let comp : Cslib.Complexity.Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := Fin 5, prog := prog,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  let st (s0 s1 s2 s3 s4 : List Bool) : Fin 5 → List Bool
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
  have hinner (s1 s2 s3 s4 : List Bool) (v : Bool) :
      MetaMathlibExt.TM2Program.Run prog (s2.length + 1) ⟨some 2, v, st [] s1 s2 s3 s4⟩
        ⟨some 3, false, st [] s1 [] (List.replicate s2.length true ++ s3)
          (List.replicate s2.length false ++ s4)⟩ := by
    induction s2 generalizing s3 s4 v with
    | nil =>
      apply MetaMathlibExt.TM2Program.Run.single
      simp [prog, Turing.TM2.stepAux, st]
    | cons b s2 ih =>
      have h1 : MetaMathlibExt.TM2Program.Run prog 1 ⟨some 2, v, st [] s1 (b :: s2) s3 s4⟩
          ⟨some 2, true, st [] s1 s2 (true :: s3) (false :: s4)⟩ := by
        apply MetaMathlibExt.TM2Program.Run.single
        simp only [prog, Turing.TM2.stepAux, st, List.head?_cons, List.tail_cons,
          Option.isSome_some, id_eq, Bool.cond_true, Turing.TM2.Cfg.mk.injEq, true_and]
        funext k; fin_cases k <;> rfl
      have h2 := ih (true :: s3) (false :: s4) true
      have hr1 : List.replicate s2.length true ++ true :: s3 =
          List.replicate (s2.length + 1) true ++ s3 := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have hr2 : List.replicate s2.length false ++ false :: s4 =
          List.replicate (s2.length + 1) false ++ s4 := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hr1, hr2] at h2
      exact (h1.trans h2).of_eq (show 1 + (s2.length + 1) = (b :: s2).length + 1 by simp; omega)
  have houter (s1 s2 s4 : List Bool) (v : Bool) :
      ∃ v' S', MetaMathlibExt.TM2Program.Run prog (s1.length * (2 * s2.length + 3) + 1)
          ⟨some 1, v, st [] s1 s2 [] s4⟩ ⟨some 4, v', S'⟩ ∧
        S' 4 = List.replicate (s1.length * s2.length) false ++ s4 := by
    induction s1 generalizing s2 s4 v with
    | nil =>
      refine ⟨false, st [] [] s2 [] s4, (MetaMathlibExt.TM2Program.Run.single ?_).of_eq (by simp),
        by simp [st]⟩
      simp [prog, Turing.TM2.stepAux, st]
    | cons b s1 ih =>
      have h1 : MetaMathlibExt.TM2Program.Run prog 1 ⟨some 1, v, st [] (b :: s1) s2 [] s4⟩
          ⟨some 2, true, st [] s1 s2 [] s4⟩ := by
        apply MetaMathlibExt.TM2Program.Run.single
        simp only [prog, Turing.TM2.stepAux, st, List.head?_cons, List.tail_cons,
          Option.isSome_some, id_eq, Bool.cond_true, Turing.TM2.Cfg.mk.injEq, true_and]
        funext k; fin_cases k <;> rfl
      have h2 := hinner s1 s2 [] s4 true
      simp only [List.append_nil] at h2
      obtain ⟨v3, S3, h3, hs3a, hs3b, hs3k⟩ := MetaMathlibExt.TM2Program.moveB_run (M := prog)
        (self := (3 : Fin 5)) (next := 1) (a := 3) (b := 2) (d := some) (g := id)
        rfl (by decide) (List.replicate s2.length true) (List.replicate s2.length true) [] false
        (st [] s1 [] (List.replicate s2.length true) (List.replicate s2.length false ++ s4))
        (by simp [st]) rfl rfl
      have hS3eq : S3 = st [] s1 (List.replicate s2.length true) []
          (List.replicate s2.length false ++ s4) := by
        funext k
        fin_cases k
        · simpa [st] using hs3k 0 (by decide) (by decide)
        · simpa [st] using hs3k 1 (by decide) (by decide)
        · simpa [st] using hs3b
        · simpa [st] using hs3a
        · simpa [st] using hs3k 4 (by decide) (by decide)
      rw [hS3eq] at h3
      obtain ⟨v', S', h4, ho4⟩ := ih (List.replicate s2.length true)
        (List.replicate s2.length false ++ s4) v3
      refine ⟨v', S', ((h1.trans h2).trans (h3.trans h4)).of_eq ?_, ?_⟩
      · simp only [List.length_replicate, List.length_cons]
        ring
      · rw [ho4, List.length_replicate, List.length_cons, Nat.succ_mul,
          ← List.append_assoc, ← List.replicate_add]
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 4)
    (gX := id) (start := 0) (done := 4) (Equiv.refl Bool) sqPad
    (Polynomial.C 3 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hinit : Function.update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) =
      st x [] [] [] [] := by
    funext k; fin_cases k <;> simp [st]
  obtain ⟨S1, r1, h0, h1, h2, hk⟩ := Cslib.Complexity.PolynomialEncoding.splitB_run (M := prog)
    (a := (0 : Fin 5)) (b := 1) (c := 2) (d := some) (gb := id) (gc := id) (self := 0) (next := 1)
    rfl (by decide) (by decide) (by decide) id (fun _ => rfl) x [] false (st x [] [] [] []) rfl
    (by simp [st])
  have hS1eq : S1 = st [] x.reverse x.reverse [] [] := by
    funext k
    fin_cases k
    · simpa [st] using h0
    · simpa [st] using h1
    · simpa [st] using h2
    · simpa [st] using hk 3 (by decide) (by decide) (by decide)
    · simpa [st] using hk 4 (by decide) (by decide) (by decide)
  rw [hS1eq] at r1
  obtain ⟨v', S', r2, ho⟩ := houter x.reverse x.reverse [] false
  refine ⟨v', S', ?_, ?_⟩
  · rw [hinit]
    refine ⟨_, ?_, r1.trans r2⟩
    simp only [List.length_reverse, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  · simpa [sqPad, comp] using ho

/-! ### Polynomial-time drop and framed flatMap via bounded iteration -/

private def dropStep (s : List Bool) : List Bool :=
  if (afterFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem length_dropStep_le (s : List Bool) : (dropStep s).length ≤ s.length := by
  unfold dropStep
  split_ifs with he
  · exact le_rfl
  · have hfr := length_frames s
    have hne : (afterFrame s).length ≥ 1 := by
      cases h : afterFrame s with
      | nil => simp [h] at he
      | cons _ _ => simp
    have ht1 : (firstFrame s).tail.length ≤ (firstFrame s).length := by
      cases firstFrame s <;> simp
    have ht2 : (afterFrame s).tail.length = (afterFrame s).length - 1 := by
      cases afterFrame s <;> simp
    simp only [List.length_append, length_delimit]
    omega

private def dropBits (b c : List Bool) : List Bool :=
  firstFrame (dropStep^[3 * (delimit b ++ c).length + 1] (delimit b ++ c))

private theorem dropBits_eq (b c : List Bool) : dropBits b c = b.drop c.length := by
  have hiter : ∀ k, c.length ≤ k →
      dropStep^[k] (delimit b ++ c) = delimit (b.drop c.length) ++ [] := by
    intro k hk
    induction k generalizing b c with
    | zero =>
      have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hc; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases c with
      | nil =>
        have ha : afterFrame (delimit b) = [] := by simpa using afterFrame_delimit b []
        have hfix : dropStep (delimit b ++ []) = delimit b ++ [] := by
          simp [dropStep, ha]
        rw [hfix]
        exact ih b [] (Nat.zero_le _)
      | cons x c' =>
        have hstep : dropStep (delimit b ++ (x :: c')) = delimit b.tail ++ c' := by
          simp [dropStep, firstFrame_delimit, afterFrame_delimit]
        rw [hstep, ih b.tail c' (by simp at hk; omega)]
        cases b <;> simp
  unfold dropBits
  rw [hiter _ (by simp [List.length_append, length_delimit]; omega), firstFrame_delimit]

private theorem polyDropBits {b c : List Bool → List Bool} (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun x => (b x).drop (c x).length := by
  have hId : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime dropStep :=
    polyIte (hA.comp polyIsEmpty) hId (polyPack (hF.comp polyTail) (hA.comp polyTail))
  have hit := hstep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_dropStep_le s
    omega)
  have h := ((polyPack hb hc).comp hit).comp hF
  convert h using 1
  funext x
  change (b x).drop (c x).length =
    firstFrame (dropStep^[(bitEncode (delimit (b x) ++ c x)).length + 1] (delimit (b x) ++ c x))
  rw [length_bitEncode_bits]
  exact (dropBits_eq (b x) (c x)).symm

private theorem polyLenLe {c b : List Bool → List Bool} (hc : IsPolyTime c) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide ((c x).length ≤ (b x).length) := by
  have h := polyNotB ((polyDropBits (polyAppend hb (polyConst [true])) hc).comp polyIsEmpty)
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  by_cases hle : (c x).length ≤ (b x).length
  · simp [hle]
  · simp [hle]; omega

private def fmStep (emit : List Bool → List Bool) (s : List Bool) : List Bool :=
  let b := firstFrame s
  let r := afterFrame s
  let rem := firstFrame r
  let out := afterFrame r
  if rem.isEmpty then s
  else
    let chunk := emit (firstFrame rem)
    if decide (chunk.length ≤ b.length) then
      delimit (b.drop chunk.length) ++ (delimit (afterFrame rem) ++ (out ++ chunk))
    else s

private theorem length_fmStep_le (emit : List Bool → List Bool) (s : List Bool) :
    (fmStep emit s).length ≤ s.length + 2 := by
  unfold fmStep
  dsimp only
  split_ifs with he hle
  · omega
  · simp only [decide_eq_true_eq] at hle
    have h1 := length_frames s
    have h2 := length_frames (afterFrame s)
    have h3 := length_afterFrame_le (firstFrame (afterFrame s))
    simp only [List.length_append, length_delimit, List.length_drop]
    omega
  · omega

private theorem polyFlatMapFrames {emit : List Bool → List Bool} (hemit : IsPolyTime emit)
    (C : ℕ) (hC : ∀ a, (emit a).length ≤ C * (a.length + 1)) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ as : List (List Bool), F (as.map delimit).flatten = (as.map emit).flatten := by
  have hId : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  let pad : List Bool → List Bool :=
    scan (fun (_ : Unit) (_ : Bool) => ((), List.replicate (C + 1) false)) (fun _ => []) ()
  have hpad : IsPolyTime pad := polyScan _ _ _
  have hpadLen (xs : List Bool) : (pad xs).length = xs.length * (C + 1) := by
    induction xs with
    | nil => simp [pad, scan]
    | cons _ xs ih =>
      simp only [pad, scan, List.length_append, List.length_replicate, List.length_cons,
        Nat.succ_mul] at ih ⊢
      omega
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime (fmStep emit) := by
    have hb := hF
    have hrem := hA.comp hF
    have hout := hA.comp hA
    have hchunk := (hrem.comp hF).comp hemit
    exact polyIte (hrem.comp polyIsEmpty) hId
      (polyIte (polyLenLe hchunk hb)
        (polyPack (polyDropBits hb hchunk) (polyPack (hrem.comp hA) (polyAppend hout hchunk))) hId)
  let init (xs : List Bool) : List Bool := delimit (pad xs) ++ (delimit xs ++ [])
  have hinit : IsPolyTime init := polyPack hpad (polyPack hId (polyConst []))
  have hit := hstep.iterate 6 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_fmStep_le emit s
    omega)
  refine ⟨fun xs => afterFrame (afterFrame ((fmStep emit)^[3 * (init xs).length + 1] (init xs))),
    ?_, ?_⟩
  · have h := (hinit.comp hit).comp (hA.comp hA)
    simpa [Function.comp_def, length_bitEncode_bits] using h
  · intro as
    have hsum : ∀ (bs : List (List Bool)),
        (bs.map emit).flatten.length ≤ ((bs.map delimit).flatten).length * (C + 1) := by
      intro bs
      induction bs with
      | nil => simp
      | cons a bs ih =>
        have ha := hC a
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
          Nat.add_mul] at ih ⊢
        nlinarith
    have hrun : ∀ (bs : List (List Bool)) (b out : List Bool) (k : ℕ),
        bs.length ≤ k → (bs.map emit).flatten.length ≤ b.length →
        ∃ b', (fmStep emit)^[k] (delimit b ++ (delimit (bs.map delimit).flatten ++ out)) =
          delimit b' ++ (delimit [] ++ (out ++ (bs.map emit).flatten)) := by
      intro bs
      induction bs with
      | nil =>
        intro b out k _ _
        have hfix : fmStep emit (delimit b ++ (delimit [] ++ out)) =
            delimit b ++ (delimit [] ++ out) := by
          simp [fmStep, firstFrame_delimit, afterFrame_delimit]
        have hiter : ∀ m, (fmStep emit)^[m] (delimit b ++ (delimit [] ++ out)) =
            delimit b ++ (delimit [] ++ out) := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply, hfix, ihm]
        exact ⟨b, by simpa using hiter k⟩
      | cons a bs ih =>
        intro b out k hk hb'
        cases k with
        | zero => simp at hk
        | succ k =>
          rw [Function.iterate_succ_apply]
          have hne : (delimit a ++ (bs.map delimit).flatten).isEmpty = false := by
            cases a <;> rfl
          have hle : (emit a).length ≤ b.length := by
            simp only [List.map_cons, List.flatten_cons, List.length_append] at hb'
            omega
          have h1 : fmStep emit
              (delimit b ++ (delimit (delimit a ++ (bs.map delimit).flatten) ++ out)) =
              delimit (b.drop (emit a).length) ++
                (delimit (bs.map delimit).flatten ++ (out ++ emit a)) := by
            simp [fmStep, firstFrame_delimit, afterFrame_delimit, hne, hle]
          simp only [List.map_cons, List.flatten_cons] at hb' ⊢
          rw [h1]
          obtain ⟨b', hrec⟩ := ih (b.drop (emit a).length) (out ++ emit a) k
            (by simp at hk; omega)
            (by simp only [List.length_drop, List.length_append] at hb' ⊢; omega)
          exact ⟨b', by simpa [List.append_assoc] using hrec⟩
    obtain ⟨b', hres⟩ := hrun as (pad (as.map delimit).flatten) []
      (3 * (init (as.map delimit).flatten).length + 1)
      (by
        have hlen := length_le_length_flatten_delimit as
        simp only [init, List.length_append, length_delimit]
        omega)
      (by rw [hpadLen]; exact hsum as)
    change afterFrame (afterFrame ((fmStep emit)^[_]
      (delimit (pad (as.map delimit).flatten) ++ (delimit (as.map delimit).flatten ++ [])))) = _
    rw [hres, afterFrame_delimit, afterFrame_delimit, List.nil_append]

/-! ### Parsing `encodeE` and tagging each edge with its index -/

private def parseEdgeStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [true, true])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, true])
  | 2, false => (1, [false])

private def parseEdgesRaw : List Bool → List Bool :=
  scan parseEdgeStep (fun _ => []) 0

private theorem polyParseEdgesRaw : IsPolyTime parseEdgesRaw := polyScan _ _ _

private theorem parseEdgesRaw_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parseEdgesRaw (encodeE n es) =
      delimit (List.replicate n true) ++
        (es.map fun e =>
          delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)).flatten := by
  have h2 (v : ℕ) (r : List Bool) :
      scan parseEdgeStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        delimit (List.replicate v true) ++ scan parseEdgeStep (fun _ => []) 1 r := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, parseEdgeStep, delimit, ih]
  have h1 (u v : ℕ) (r : List Bool) :
      scan parseEdgeStep (fun _ => []) 1
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (delimit (List.replicate u true) ++ List.replicate v true) ++
          scan parseEdgeStep (fun _ => []) 1 r := by
    induction u with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, scan, parseEdgeStep, h2, delimit,
        List.cons_append]
    | succ u ih =>
      simp only [List.replicate_succ, List.cons_append, scan, parseEdgeStep]
      rw [ih]
      rfl
  have hes (es' : List (ℕ × ℕ)) :
      scan parseEdgeStep (fun _ => []) 1
        (es'.flatMap fun e =>
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        (es'.map fun e =>
          delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)).flatten := by
    induction es' with
    | nil => rfl
    | cons e es' ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, h1, ih,
        List.map_cons, List.flatten_cons]
  have h0 (n' : ℕ) (r : List Bool) :
      scan parseEdgeStep (fun _ => []) 0 (List.replicate n' true ++ false :: r) =
        delimit (List.replicate n' true) ++ scan parseEdgeStep (fun _ => []) 1 r := by
    induction n' with
    | zero => rfl
    | succ n' ih => simp [List.replicate_succ, scan, parseEdgeStep, delimit, ih]
  change scan parseEdgeStep (fun _ => []) 0 (encodeE n es) = _
  rw [encodeE, h0, hes]

private def tagItem (nBits kBits e : List Bool) : List Bool :=
  delimit (delimit (firstFrame e) ++
    (delimit (afterFrame e) ++ (delimit kBits ++ (nBits ++ kBits))))

private def tagStep (s : List Bool) : List Bool :=
  let b := firstFrame s
  let s1 := afterFrame s
  let nBits := firstFrame s1
  let s2 := afterFrame s1
  let kBits := firstFrame s2
  let s3 := afterFrame s2
  let rem := firstFrame s3
  let out := afterFrame s3
  if rem.isEmpty then s
  else
    let item := tagItem nBits kBits (firstFrame rem)
    let need := item ++ [false, false]
    if decide (need.length ≤ b.length) then
      delimit (b.drop need.length) ++
        (delimit nBits ++ (delimit (true :: kBits) ++ (delimit (afterFrame rem) ++ (out ++ item))))
    else s

private theorem length_tagStep_le (s : List Bool) : (tagStep s).length ≤ s.length + 6 := by
  unfold tagStep
  dsimp only
  split_ifs with he hle
  · omega
  · simp only [decide_eq_true_eq, List.length_append, List.length_cons, List.length_nil] at hle ⊢
    have h1 := length_frames s
    have h2 := length_frames (afterFrame s)
    have h3 := length_frames (afterFrame (afterFrame s))
    have h4 := length_frames (afterFrame (afterFrame (afterFrame s)))
    have h5 := length_afterFrame_le (firstFrame (afterFrame (afterFrame (afterFrame s))))
    simp only [length_delimit, List.length_drop, List.length_cons]
    omega
  · omega

private def taggedList (n : ℕ) (es : List (ℕ × ℕ)) : List (List Bool) :=
  es.zipIdx.map fun ⟨(u, v), k⟩ =>
    delimit (List.replicate u true) ++
      (delimit (List.replicate v true) ++
        (delimit (List.replicate (k + 1) true) ++ List.replicate (n + k + 1) true))

private theorem polyTagEdges :
    ∃ T : List Bool → List Bool, IsPolyTime T ∧
      ∀ n es, T (encodeE n es) = ((taggedList n es).map delimit).flatten := by
  have hId : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTagStep : IsPolyTime tagStep := by
    have hb := hF
    have hs1 := hA
    have hn := hs1.comp hF
    have hs2 := hs1.comp hA
    have hk := hs2.comp hF
    have hs3 := hs2.comp hA
    have hrem := hs3.comp hF
    have hout := hs3.comp hA
    have he := hrem.comp hF
    have hitem : IsPolyTime fun s =>
        tagItem (firstFrame (afterFrame s)) (firstFrame (afterFrame (afterFrame s)))
          (firstFrame (firstFrame (afterFrame (afterFrame (afterFrame s))))) :=
      (polyPack (he.comp hF) (polyPack (he.comp hA) (polyPack hk (polyAppend hn hk)))).comp
        polyDelimit
    have hneed := polyAppend hitem (polyConst [false, false])
    exact polyIte (hrem.comp polyIsEmpty) hId
      (polyIte (polyLenLe hneed hb)
        (polyPack (polyDropBits hb hneed)
          (polyPack hn
            (polyPack (polyAppend (polyConst [true]) hk)
              (polyPack (hrem.comp hA) (polyAppend hout hitem)))))
        hId)
  let stretch20 : List Bool → List Bool :=
    scan (fun (_ : Unit) (_ : Bool) => ((), List.replicate 20 false)) (fun _ => []) ()
  have hst20 : IsPolyTime stretch20 := polyScan _ _ _
  have hst20Len (l : List Bool) : (stretch20 l).length = 20 * l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih =>
      simp only [stretch20, scan, List.length_append, List.length_replicate, List.length_cons,
        Nat.mul_succ] at ih ⊢
      omega
  let mkBudget (x : List Bool) : List Bool :=
    stretch20 (sqPad x) ++ (stretch20 x ++ List.replicate 40 false)
  have hBud : IsPolyTime mkBudget :=
    polyAppend (isPolyTime_sqPad.comp hst20)
      (polyAppend hst20 (polyConst (List.replicate 40 false)))
  let init (x : List Bool) : List Bool :=
    let p := parseEdgesRaw x
    delimit (mkBudget x) ++
      (delimit (firstFrame p) ++ (delimit [true] ++ (delimit (afterFrame p) ++ [])))
  have hInit : IsPolyTime init :=
    polyPack hBud
      (polyPack (polyParseEdgesRaw.comp hF)
        (polyPack (polyConst [true]) (polyPack (polyParseEdgesRaw.comp hA) (polyConst []))))
  have hit := hTagStep.iterate 18 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_tagStep_le s
    omega)
  refine ⟨fun x => afterFrame (afterFrame (afterFrame (afterFrame
      (tagStep^[3 * (init x).length + 1] (init x))))), ?_, ?_⟩
  · have h := (hInit.comp hit).comp (((hA.comp hA).comp hA).comp hA)
    simpa [Function.comp_def, length_bitEncode_bits] using h
  · intro n es
    let rE (e : ℕ × ℕ) : List Bool :=
      delimit (delimit (List.replicate e.1 true) ++ List.replicate e.2 true)
    let rT (p : (ℕ × ℕ) × ℕ) : List Bool :=
      delimit (delimit (List.replicate p.1.1 true) ++ (delimit (List.replicate p.1.2 true) ++
        (delimit (List.replicate (p.2 + 1) true) ++ List.replicate (n + p.2 + 1) true)))
    let tCost (p : (ℕ × ℕ) × ℕ) : ℕ := 8 * p.1.1 + 8 * p.1.2 + 8 * n + 16 * p.2 + 40
    let st (b out : List Bool) (k0 : ℕ) (es' : List (ℕ × ℕ)) : List Bool :=
      delimit b ++ (delimit (List.replicate n true) ++
        (delimit (List.replicate (k0 + 1) true) ++ (delimit (es'.map rE).flatten ++ out)))
    have hrun : ∀ (k0 : ℕ) (es' : List (ℕ × ℕ)) (b out : List Bool) (steps : ℕ),
        es'.length ≤ steps → ((es'.zipIdx k0).map tCost).sum ≤ b.length →
        ∃ b' k', tagStep^[steps] (st b out k0 es') =
          delimit b' ++ (delimit (List.replicate n true) ++
            (delimit k' ++ (delimit [] ++ (out ++ ((es'.zipIdx k0).map rT).flatten)))) := by
      intro k0 es'
      induction es' generalizing k0 with
      | nil =>
        intro b out steps _ _
        have hfix : tagStep (st b out k0 []) = st b out k0 [] := by
          simp [st, tagStep, firstFrame_delimit, afterFrame_delimit]
        have hiter : ∀ m, tagStep^[m] (st b out k0 []) = st b out k0 [] := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply, hfix, ihm]
        exact ⟨b, List.replicate (k0 + 1) true, by simpa [st] using hiter steps⟩
      | cons e es' ih =>
        obtain ⟨u, v⟩ := e
        intro b out steps hst hbd
        cases steps with
        | zero => simp at hst
        | succ steps =>
          rw [Function.iterate_succ_apply]
          have hne : (rE (u, v) ++ (es'.map rE).flatten).isEmpty = false := by
            dsimp only [rE]
            cases (delimit (List.replicate u true) ++ List.replicate v true) <;> rfl
          let item := tagItem (List.replicate n true) (List.replicate (k0 + 1) true)
            (delimit (List.replicate u true) ++ List.replicate v true)
          have hitemEq : item = rT ((u, v), k0) := by
            simp [item, rT, tagItem, firstFrame_delimit, afterFrame_delimit, Nat.add_assoc]
          have hitemLen : (item ++ [false, false]).length ≤ tCost ((u, v), k0) := by
            rw [hitemEq]
            simp only [rT, tCost, length_delimit, List.length_append, List.length_replicate,
              List.length_cons, List.length_nil]
            omega
          simp only [List.zipIdx_cons, List.map_cons, List.sum_cons] at hbd
          have hle : (item ++ [false, false]).length ≤ b.length := by omega
          have h1 : tagStep (st b out k0 ((u, v) :: es')) =
              st (b.drop (item ++ [false, false]).length) (out ++ item) (k0 + 1) es' := by
            simp only [st, List.map_cons, List.flatten_cons]
            unfold tagStep
            simp only [firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
            dsimp only [rE]
            simp only [firstFrame_delimit, afterFrame_delimit]
            change (if decide ((item ++ [false, false]).length ≤ b.length) = true then _ else _) = _
            simp only [hle, decide_true, ↓reduceIte]
            rw [← List.replicate_succ (n := k0 + 1)]
          rw [h1]
          obtain ⟨b', k', hrec⟩ := ih (k0 + 1) (b.drop (item ++ [false, false]).length)
            (out ++ item) steps (by simp at hst; omega) (by simp only [List.length_drop]; omega)
          exact ⟨b', k', by simpa [hitemEq, List.append_assoc] using hrec⟩
    have hbudget : ((es.zipIdx 0).map tCost).sum ≤ (mkBudget (encodeE n es)).length := by
      have hflat : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ [false])).length = (l.map fun e => e.1 + e.2 + 2).sum := by
        intro l; induction l with
        | nil => simp
        | cons e es' ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
            List.length_replicate, List.map_cons, List.sum_cons, ih]; omega
      have h2 : ∀ l : List (ℕ × ℕ), 2 * l.length ≤ (l.map fun e => e.1 + e.2 + 2).sum := by
        intro l; induction l with
        | nil => simp
        | cons e es' ih => simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢; omega
      have hlenE : n + 1 + 2 * es.length ≤ (encodeE n es).length ∧
          (es.map fun e => e.1 + e.2 + 2).sum ≤ (encodeE n es).length := by
        have := hflat es; have := h2 es
        simp only [encodeE, List.length_append, List.length_cons, List.length_replicate,
          hflat es]; omega
      have hsum : ∀ (k0 : ℕ) (es' : List (ℕ × ℕ)), ((es'.zipIdx k0).map tCost).sum ≤
          8 * (es'.map fun e => e.1 + e.2 + 2).sum +
            es'.length * (8 * n + 16 * (k0 + es'.length) + 40) := by
        intro k0 es'; induction es' generalizing k0 with
        | nil => simp
        | cons e es' ih =>
          simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons, tCost]
          have h := ih (k0 + 1)
          have : es'.length * (8 * n + 16 * (k0 + 1 + es'.length) + 40) =
              es'.length * (8 * n + 16 * (k0 + (es'.length + 1)) + 40) := by congr 1; omega
          rw [this] at h; nlinarith
      have hb1 := hsum 0 es
      have hmk : (mkBudget (encodeE n es)).length =
          20 * ((encodeE n es).length * (encodeE n es).length) +
            20 * (encodeE n es).length + 40 := by simp [mkBudget, hst20Len, sqPad, Nat.add_assoc]
      rw [hmk]
      set X := (encodeE n es).length
      have : es.length ≤ X := by omega
      have : n ≤ X := by omega
      have : (es.map fun e => e.1 + e.2 + 2).sum ≤ X := hlenE.2
      nlinarith
    have hinitEq : init (encodeE n es) = st (mkBudget (encodeE n es)) [] 0 es := by
      simp [init, st, rE, parseEdgesRaw_encodeE, firstFrame_delimit, afterFrame_delimit]
    have hsteps : es.length ≤ 3 * (init (encodeE n es)).length + 1 := by
      rw [hinitEq]
      have hlen := length_le_length_flatten_delimit
        (es.map fun e => delimit (List.replicate e.1 true) ++ List.replicate e.2 true)
      simp only [List.length_map, List.map_map, Function.comp_def] at hlen
      simp only [st, rE, List.length_append, length_delimit]; omega
    obtain ⟨b', k', hres⟩ := hrun 0 es (mkBudget (encodeE n es)) [] _ hsteps hbudget
    rw [← hinitEq] at hres
    change afterFrame (afterFrame (afterFrame (afterFrame
      (tagStep^[3 * (init (encodeE n es)).length + 1] (init (encodeE n es)))))) = _
    rw [hres]
    simp [rT, afterFrame_delimit, taggedList, List.map_map, Function.comp_def]

/-! ### Emitting the skewer blocks of one tagged edge -/

private def encSingRaw (r col : List Bool) (flag : Bool) (clue : ℕ) : List Bool :=
  delimit (delimit (delimit (delimit r ++ col)) ++ bitEncode (flag, clue))

private def encTripRaw (r c0 c1 c2 : List Bool) : List Bool :=
  delimit (delimit (delimit (delimit r ++ c0) ++
    (delimit (delimit r ++ c1) ++ delimit (delimit r ++ c2))) ++ bitEncode (true, (1 : ℕ)))

private def emitPairRaw (r0 r1 r2 c1 c2 : List Bool) : List Bool :=
  encSingRaw r0 c1 true 1 ++ encSingRaw r0 c2 true 1 ++
  encSingRaw r1 c1 false 0 ++ encSingRaw r1 c2 false 0 ++
  encSingRaw r2 c1 true 0 ++ encSingRaw r2 c2 true 0

private def emitConfRaw (r0 r1 r2 r3 c1 c2 rC : List Bool) : List Bool :=
  emitPairRaw r0 r1 r2 c1 c2 ++
  encSingRaw r3 c1 false 0 ++ encSingRaw r3 c2 false 0 ++ encSingRaw r3 rC true 1

private def emitEdgeRaw (a : List Bool) : List Bool :=
  let U := firstFrame a
  let a1 := afterFrame a
  let V := firstFrame a1
  let a2 := afterFrame a1
  let K := firstFrame a2
  let NK := afterFrame a2
  let R (j : ℕ) := bits5 j ++ K
  let uC (c : ℕ) := bits2 c ++ (true :: U)
  let vC (c : ℕ) := bits2 c ++ (true :: V)
  let rC (c : ℕ) := bits2 c ++ NK
  emitPairRaw (R 0) (R 1) (R 2) (uC 0) (vC 0) ++
  emitPairRaw (R 4) (R 5) (R 6) (uC 1) (vC 1) ++
  emitPairRaw (R 8) (R 9) (R 10) (uC 2) (vC 2) ++
  encTripRaw (R 11) (uC 0) (uC 1) (uC 2) ++ encTripRaw (R 15) (vC 0) (vC 1) (vC 2) ++
  emitConfRaw (R 16) (R 17) (R 18) (R 19) (uC 0) (vC 0) (rC 0) ++
  emitConfRaw (R 20) (R 21) (R 22) (R 23) (uC 1) (vC 1) (rC 1) ++
  emitConfRaw (R 24) (R 25) (R 26) (R 27) (uC 2) (vC 2) (rC 2)

private theorem encSingRaw_eq (r c : ℕ) (f : Bool) (cl : ℕ) :
    encSingRaw (bitEncode r) (bitEncode c) f cl = delimit (bitEncode (sk1 r c f cl)) := by
  simp [encSingRaw, sk1, bitEncode, toEncoding]

private theorem encTripRaw_eq (r c0 : ℕ) :
    encTripRaw (bitEncode r) (bitEncode c0) (bitEncode (c0 + 1)) (bitEncode (c0 + 2)) =
      delimit (bitEncode (sk3 r c0)) := by
  simp [encTripRaw, sk3, bitEncode, toEncoding]

private theorem emitPairRaw_eq (r₀ c₁ c₂ : ℕ) :
    emitPairRaw (bitEncode r₀) (bitEncode (r₀ + 1)) (bitEncode (r₀ + 2))
      (bitEncode c₁) (bitEncode c₂) = bitEncode (pairBlock r₀ c₁ c₂) := by
  have hcons (s : List (ℕ × ℕ) × Bool × ℕ) (ss : List (List (ℕ × ℕ) × Bool × ℕ)) :
      bitEncode (s :: ss) = delimit (bitEncode s) ++ bitEncode ss := rfl
  simp only [emitPairRaw, pairBlock, encSingRaw_eq, hcons,
    show bitEncode ([] : List (List (ℕ × ℕ) × Bool × ℕ)) = [] from rfl,
    List.append_nil, List.append_assoc]

private theorem emitConfRaw_eq (r₀ c₁ c₂ rC : ℕ) :
    emitConfRaw (bitEncode r₀) (bitEncode (r₀ + 1)) (bitEncode (r₀ + 2)) (bitEncode (r₀ + 3))
      (bitEncode c₁) (bitEncode c₂) (bitEncode rC) = bitEncode (confBlock r₀ c₁ c₂ rC) := by
  have hcons (s : List (ℕ × ℕ) × Bool × ℕ) (ss : List (List (ℕ × ℕ) × Bool × ℕ)) :
      bitEncode (s :: ss) = delimit (bitEncode s) ++ bitEncode ss := rfl
  simp only [emitConfRaw, confBlock, pairBlock, emitPairRaw, List.cons_append, List.nil_append,
    encSingRaw_eq, hcons,
    show bitEncode ([] : List (List (ℕ × ℕ) × Bool × ℕ)) = [] from rfl,
    List.append_nil, List.append_assoc]

private theorem emitEdgeRaw_eq (n k u v : ℕ) :
    emitEdgeRaw (delimit (List.replicate u true) ++
      (delimit (List.replicate v true) ++
        (delimit (List.replicate (k + 1) true) ++ List.replicate (n + k + 1) true))) =
      bitEncode (edgeSkewers n k u v) := by
  have hR (j : ℕ) (hj : j < 32) : bits5 j ++ List.replicate (k + 1) true = bitEncode (eRow k j) :=
    (bitEncode_mul32_add hj).symm
  have hVC (w c : ℕ) (hc : c < 4) :
      bits2 c ++ (true :: List.replicate w true) = bitEncode (vCol w c) := by
    rw [← List.replicate_succ]; exact (bitEncode_mul4_add hc).symm
  have hrC (c : ℕ) (hc : c < 4) :
      bits2 c ++ List.replicate (n + k + 1) true = bitEncode (rCol n k c) :=
    (bitEncode_mul4_add hc).symm
  have hRA (a b : ℕ) : eRow k (a + b) = eRow k a + b := by unfold eRow; omega
  have hVA (w c : ℕ) : vCol w c = vCol w 0 + c := by unfold vCol; omega
  simp only [emitEdgeRaw, firstFrame_delimit, afterFrame_delimit]
  simp only [hR 0 (by decide), hR 1 (by decide), hR 2 (by decide), hR 4 (by decide),
    hR 5 (by decide), hR 6 (by decide), hR 8 (by decide), hR 9 (by decide), hR 10 (by decide),
    hR 11 (by decide), hR 15 (by decide), hR 16 (by decide), hR 17 (by decide), hR 18 (by decide),
    hR 19 (by decide), hR 20 (by decide), hR 21 (by decide), hR 22 (by decide), hR 23 (by decide),
    hR 24 (by decide), hR 25 (by decide), hR 26 (by decide), hR 27 (by decide),
    hVC u 0 (by decide), hVC u 1 (by decide), hVC u 2 (by decide),
    hVC v 0 (by decide), hVC v 1 (by decide), hVC v 2 (by decide),
    hrC 0 (by decide), hrC 1 (by decide), hrC 2 (by decide)]
  simp only [hRA 0 1, hRA 0 2, hRA 4 1, hRA 4 2, hRA 8 1, hRA 8 2, hRA 16 1, hRA 16 2, hRA 16 3,
    hRA 20 1, hRA 20 2, hRA 20 3, hRA 24 1, hRA 24 2, hRA 24 3, hVA _ 1, hVA _ 2,
    emitPairRaw_eq, emitConfRaw_eq, encTripRaw_eq, edgeSkewers]
  change _ =
    ((((pairBlock (eRow k 0) (vCol u 0) (vCol v 0) ++
        pairBlock (eRow k 4) (vCol u 1) (vCol v 1) ++
        pairBlock (eRow k 8) (vCol u 2) (vCol v 2) ++
        [sk3 (eRow k 11) (vCol u 0), sk3 (eRow k 15) (vCol v 0)] ++
        confBlock (eRow k 16) (vCol u 0) (vCol v 0) (rCol n k 0) ++
        confBlock (eRow k 20) (vCol u 1) (vCol v 1) (rCol n k 1) ++
        confBlock (eRow k 24) (vCol u 2) (vCol v 2) (rCol n k 2)).map bitEncode).map
      delimit).flatten)
  simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

private theorem polyEmitEdgeRaw : IsPolyTime emitEdgeRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hR (j : ℕ) : IsPolyTime fun a => bits5 j ++ firstFrame (afterFrame (afterFrame a)) :=
    polyAppend (polyConst (bits5 j)) ((hA.comp hA).comp hF)
  have huC (c : ℕ) : IsPolyTime fun a => bits2 c ++ (true :: firstFrame a) :=
    polyAppend (polyConst (bits2 c ++ [true])) hF |> fun h => by
      simpa [List.append_assoc] using h
  have hvC (c : ℕ) : IsPolyTime fun a => bits2 c ++ (true :: firstFrame (afterFrame a)) :=
    polyAppend (polyConst (bits2 c ++ [true])) (hA.comp hF) |> fun h => by
      simpa [List.append_assoc] using h
  have hrC (c : ℕ) : IsPolyTime fun a => bits2 c ++ afterFrame (afterFrame (afterFrame a)) :=
    polyAppend (polyConst (bits2 c)) ((hA.comp hA).comp hA)
  have hS {r col : List Bool → List Bool} (hr : IsPolyTime r) (hc : IsPolyTime col)
      (fl : Bool) (cl : ℕ) : IsPolyTime fun a => encSingRaw (r a) (col a) fl cl :=
    (polyPack ((polyPack hr hc).comp polyDelimit) (polyConst (bitEncode (fl, cl)))).comp
      polyDelimit
  have hP {r0 r1 r2 c1 c2 : List Bool → List Bool} (h0 : IsPolyTime r0) (h1 : IsPolyTime r1)
      (h2 : IsPolyTime r2) (hc1 : IsPolyTime c1) (hc2 : IsPolyTime c2) :
      IsPolyTime fun a => emitPairRaw (r0 a) (r1 a) (r2 a) (c1 a) (c2 a) :=
    polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      (hS h0 hc1 true 1) (hS h0 hc2 true 1)) (hS h1 hc1 false 0)) (hS h1 hc2 false 0))
      (hS h2 hc1 true 0)) (hS h2 hc2 true 0)
  have hC {r0 r1 r2 r3 c1 c2 rC : List Bool → List Bool} (h0 : IsPolyTime r0) (h1 : IsPolyTime r1)
      (h2 : IsPolyTime r2) (h3 : IsPolyTime r3) (hc1 : IsPolyTime c1) (hc2 : IsPolyTime c2)
      (hrC' : IsPolyTime rC) :
      IsPolyTime fun a => emitConfRaw (r0 a) (r1 a) (r2 a) (r3 a) (c1 a) (c2 a) (rC a) :=
    polyAppend (polyAppend (polyAppend (hP h0 h1 h2 hc1 hc2) (hS h3 hc1 false 0))
      (hS h3 hc2 false 0)) (hS h3 hrC' true 1)
  have hT {r c0 c1 c2 : List Bool → List Bool} (hr : IsPolyTime r) (h0 : IsPolyTime c0)
      (h1 : IsPolyTime c1) (h2 : IsPolyTime c2) :
      IsPolyTime fun a => encTripRaw (r a) (c0 a) (c1 a) (c2 a) :=
    (polyPack
      (polyAppend ((polyPack hr h0).comp polyDelimit)
        (polyAppend ((polyPack hr h1).comp polyDelimit) ((polyPack hr h2).comp polyDelimit)))
      (polyConst (bitEncode (true, (1 : ℕ))))).comp polyDelimit
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (hP (hR 0) (hR 1) (hR 2) (huC 0) (hvC 0))
    (hP (hR 4) (hR 5) (hR 6) (huC 1) (hvC 1)))
    (hP (hR 8) (hR 9) (hR 10) (huC 2) (hvC 2)))
    (hT (hR 11) (huC 0) (huC 1) (huC 2)))
    (hT (hR 15) (hvC 0) (hvC 1) (hvC 2)))
    (hC (hR 16) (hR 17) (hR 18) (hR 19) (huC 0) (hvC 0) (hrC 0)))
    (hC (hR 20) (hR 21) (hR 22) (hR 23) (huC 1) (hvC 1) (hrC 1)))
    (hC (hR 24) (hR 25) (hR 26) (hR 27) (huC 2) (hvC 2) (hrC 2))

private theorem length_emitEdgeRaw_le (a : List Bool) :
    (emitEdgeRaw a).length ≤ 7000 * (a.length + 1) := by
  have h1 := length_frames a
  have h2 := length_frames (afterFrame a)
  have h3 := length_frames (afterFrame (afterFrame a))
  have hS (r c : List Bool) (fl : Bool) (cl : ℕ) (hr : r.length ≤ a.length + 5)
      (hc : c.length ≤ a.length + 3) (hcl : (bitEncode (fl, cl)).length ≤ 5) :
      (encSingRaw r c fl cl).length ≤ 24 * a.length + 130 := by
    simp only [encSingRaw, List.length_append, length_delimit]; omega
  have hP (r0 r1 r2 c1 c2 : List Bool)
      (h0 : r0.length ≤ a.length + 5) (h1' : r1.length ≤ a.length + 5)
      (h2' : r2.length ≤ a.length + 5) (hc1 : c1.length ≤ a.length + 3)
      (hc2 : c2.length ≤ a.length + 3) :
      (emitPairRaw r0 r1 r2 c1 c2).length ≤ 150 * a.length + 800 := by
    have := hS r0 c1 true 1 h0 hc1 (by decide)
    have := hS r0 c2 true 1 h0 hc2 (by decide)
    have := hS r1 c1 false 0 h1' hc1 (by decide)
    have := hS r1 c2 false 0 h1' hc2 (by decide)
    have := hS r2 c1 true 0 h2' hc1 (by decide)
    have := hS r2 c2 true 0 h2' hc2 (by decide)
    simp only [emitPairRaw, List.length_append]; omega
  have hC (r0 r1 r2 r3 c1 c2 rC : List Bool)
      (h0 : r0.length ≤ a.length + 5) (h1' : r1.length ≤ a.length + 5)
      (h2' : r2.length ≤ a.length + 5) (h3' : r3.length ≤ a.length + 5)
      (hc1 : c1.length ≤ a.length + 3) (hc2 : c2.length ≤ a.length + 3)
      (hrC : rC.length ≤ a.length + 3) :
      (emitConfRaw r0 r1 r2 r3 c1 c2 rC).length ≤ 225 * a.length + 1200 := by
    have := hP r0 r1 r2 c1 c2 h0 h1' h2' hc1 hc2
    have := hS r3 c1 false 0 h3' hc1 (by decide)
    have := hS r3 c2 false 0 h3' hc2 (by decide)
    have := hS r3 rC true 1 h3' hrC (by decide)
    simp only [emitConfRaw, List.length_append]; omega
  have hT (r c0 c1 c2 : List Bool) (hr : r.length ≤ a.length + 5)
      (h0 : c0.length ≤ a.length + 3) (h1' : c1.length ≤ a.length + 3)
      (h2' : c2.length ≤ a.length + 3) :
      (encTripRaw r c0 c1 c2).length ≤ 80 * a.length + 400 := by
    have hcl : (bitEncode (true, (1 : ℕ))).length ≤ 5 := by decide
    simp only [encTripRaw, List.length_append, length_delimit]; omega
  have hR (j : ℕ) : (bits5 j ++ firstFrame (afterFrame (afterFrame a))).length ≤ a.length + 5 := by
    simp [bits5]; omega
  have huC (c : ℕ) : (bits2 c ++ (true :: firstFrame a)).length ≤ a.length + 3 := by
    simp [bits2]; omega
  have hvC (c : ℕ) : (bits2 c ++ (true :: firstFrame (afterFrame a))).length ≤ a.length + 3 := by
    simp [bits2]; omega
  have hrC (c : ℕ) : (bits2 c ++ afterFrame (afterFrame (afterFrame a))).length ≤ a.length + 3 := by
    simp [bits2]; omega
  unfold emitEdgeRaw
  simp only [List.length_append]
  have := hP _ _ _ _ _ (hR 0) (hR 1) (hR 2) (huC 0) (hvC 0)
  have := hP _ _ _ _ _ (hR 4) (hR 5) (hR 6) (huC 1) (hvC 1)
  have := hP _ _ _ _ _ (hR 8) (hR 9) (hR 10) (huC 2) (hvC 2)
  have := hT _ _ _ _ (hR 11) (huC 0) (huC 1) (huC 2)
  have := hT _ _ _ _ (hR 15) (hvC 0) (hvC 1) (hvC 2)
  have := hC _ _ _ _ _ _ _ (hR 16) (hR 17) (hR 18) (hR 19) (huC 0) (hvC 0) (hrC 0)
  have := hC _ _ _ _ _ _ _ (hR 20) (hR 21) (hR 22) (hR 23) (huC 1) (hvC 1) (hrC 1)
  have := hC _ _ _ _ _ _ _ (hR 24) (hR 25) (hR 26) (hR 27) (huC 2) (hvC 2) (hrC 2)
  omega

/-! ### Full reduction assembly -/

private theorem polyReduceFromGraph :
    ∃ G : List Bool → List Bool, IsPolyTime G ∧
      ∀ n es, G (encodeE n es) = bitEncode (oredangoOfGraph n (encodeE n es).length es) := by
  obtain ⟨T, hTpoly, hTeq⟩ := polyTagEdges
  obtain ⟨F, hFpoly, hFeq⟩ := polyFlatMapFrames polyEmitEdgeRaw 7000 length_emitEdgeRaw_le
  let onesLen : List Bool → List Bool :=
    scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ()
  have hOnesLen : IsPolyTime onesLen := polyScan _ _ _
  have hOnesLenEq (x : List Bool) : onesLen x = List.replicate (x.length + 1) true := by
    induction x with
    | nil => rfl
    | cons _ x ih => simp [onesLen, scan, List.replicate_succ, ih]
  let mBits (x : List Bool) : List Bool := bits5 0 ++ onesLen x
  let nBits (x : List Bool) : List Bool := bits2 0 ++ onesLen x
  have hmPoly : IsPolyTime mBits := polyAppend (polyConst (bits5 0)) hOnesLen
  have hnPoly : IsPolyTime nBits := polyAppend (polyConst (bits2 0)) hOnesLen
  refine ⟨fun x => delimit (mBits x) ++ (delimit (nBits x) ++ F (T x)),
    polyPack hmPoly (polyPack hnPoly (hTpoly.comp hFpoly)), fun n es => ?_⟩
  have hM : mBits (encodeE n es) = bitEncode (32 * ones (encodeE n es).length) := by
    rw [show mBits (encodeE n es) = bits5 0 ++ List.replicate ((encodeE n es).length + 1) true by
      simp [mBits, hOnesLenEq]]
    exact (bitEncode_mul32_add (j := 0) (by decide)).symm
  have hN : nBits (encodeE n es) = bitEncode (4 * ones (encodeE n es).length) := by
    rw [show nBits (encodeE n es) = bits2 0 ++ List.replicate ((encodeE n es).length + 1) true by
      simp [nBits, hOnesLenEq]]
    exact (bitEncode_mul4_add (c := 0) (by decide)).symm
  have hSk : F (T (encodeE n es)) =
      bitEncode (es.zipIdx.flatMap fun p => edgeSkewers n p.2 p.1.1 p.1.2) := by
    rw [hTeq, hFeq]
    have hflat : ∀ (l : List (List (List (ℕ × ℕ) × Bool × ℕ))),
        (l.map bitEncode).flatten = bitEncode l.flatten := by
      intro l
      change (l.map fun s => ((s.map bitEncode).map delimit).flatten).flatten =
        ((l.flatten.map bitEncode).map delimit).flatten
      simp only [List.map_flatten, List.flatten_flatten, List.map_map, Function.comp_def]
    have hfm : ∀ (l : List ((ℕ × ℕ) × ℕ)) (f : (ℕ × ℕ) × ℕ → List (List (ℕ × ℕ) × Bool × ℕ)),
        l.flatMap f = (l.map f).flatten := fun l f => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih]
    rw [hfm, ← hflat, List.map_map]
    unfold taggedList
    rw [List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    rintro ⟨⟨u, v⟩, k⟩ _
    exact emitEdgeRaw_eq n k u v
  have hEnc (m' n' : ℕ) (S' : List (List (ℕ × ℕ) × Bool × ℕ)) :
      bitEncode ((m', n', S') : OredangoInstance) =
        delimit (bitEncode m') ++ (delimit (bitEncode n') ++ bitEncode S') := rfl
  dsimp only
  rw [oredangoOfGraph, hEnc, hM, hN, hSk]

private theorem encodeE_bounds (n : ℕ) (es : List (ℕ × ℕ)) :
    n < (encodeE n es).length ∧ n + es.length ≤ (encodeE n es).length := by
  have hflat : 2 * es.length ≤ (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate] at ih ⊢
      omega
  simp only [encodeE, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem satDec_polyManyOneRed_oredangoDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec oredangoDec := by
  classical
  obtain ⟨G, hGpoly, hGeq⟩ := polyReduceFromGraph
  refine ⟨G ∘ reduceCol, isPolyTime_reduceCol.comp hGpoly, fun x => ?_⟩
  apply (satDec_eq_col3Dec_reduceCol x).trans
  have hstep (n : ℕ) (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = oredangoDec (G (encodeE n es)) := by
    have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
    obtain ⟨_, hL⟩ := encodeE_bounds n es
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, hGeq, oredangoDec, bitDecode_bitEncode,
      decide_eq_true_eq, and_iff_right hr,
      and_iff_right (wellFormed_oredangoOfGraph hb hL),
      oredangoOfGraph_feasible_iff hb, colorable_iff_exists_colProper hb]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    exact hstep _ _ fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    exact hstep _ _ (by decide)

/-- **Side-adjacent OREDANGO is NP-hard.** Every decision problem in NP has a polynomial-time
many-one reduction to the orthogonal-only variant of OREDANGO encoded by `oredangoDec`
(`SideAdjacent`).

Source: [T. Takahata, N. Minamikawa and T. Okuno, *Computational Complexity and Integer Programming
Formulation of the Oredango Puzzle* (Section 1, Theorem 1.1, p. 3; Section 2,
pp. 3-9)][takahata2025oredango]. The source's skewers may also join diagonally adjacent circles
(Section 1, Figure 1, p. 2), and its reduction produces such skewers (Section 2.2, Figure 6,
p. 5), so Theorem 1.1 does not cover this side-adjacent form (`SideAdjacent`). Its NP-hardness is
derived here by a reduction from 3-COLOR. -/
public theorem oredangoDec_npHard :
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L oredangoDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_oredangoDec

end MetaMathlibExt.Complexity.NPComplete.Oredango
