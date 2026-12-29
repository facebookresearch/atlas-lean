/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **A finite binary erasure code cannot recover more messages than visible patterns.**
Send one of $M>0$ equiprobable messages in $n$ binary coordinates, erased independently
with probability $d\in[0,1]$. Given a visible set $s$, allow arbitrary randomized encoding
into the visible word and arbitrary randomized decoding from that word. Conditional error is
at least $\max(0,1-2^{|s|}/M)$. Thus average error is at least the binomial average of
these bounds with the visible count distributed as $\mathrm{Bin}(n,1-d)$. This even allows
the encoding law to depend on the visible set. In Boolean-word indexing the number erased
is $\max\{n-j,0\}$ for a visible count $j$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.4(a–b), (IV.1), p. 460, for $M=2^k$ messages,
erasure probability $d\in[0,1)$ and conditioning on the number of erasures. The parenthetical in
§19.3, p. 380 (not read; unverified), observing that rates above $1-\delta$ stay out of reach when
the transmitter is told the erased positions beforehand, is the source for letting the encoding
depend on the visible set. The bound for each visible set, any positive message count and the
endpoint $d=1$ are derived here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_mask_decoding_converse (m n : ℕ) (hm : 0 < m) (d : ℝ)
    (hd : d ∈ Set.Icc 0 1)
    (E : (s : Finset (Fin n)) → Fin m → (s → Bool) → ℝ)
    (D : (s : Finset (Fin n)) → (s → Bool) → Fin m → ℝ)
    (e0 : ∀ s i y, 0 ≤ E s i y) (en : ∀ s i, ∑ y, E s i y = 1)
    (d0 : ∀ s y i, 0 ≤ D s y i) (dn : ∀ s y, ∑ i, D s y i = 1) :
    let err := fun s => 1 - (∑ i, ∑ y, E s i y * D s y i) / m
    let prob := fun j : ℕ => (1 - d) ^ j * d ^ (n - j)
    let lb := fun j : ℕ => max 0 (1 - (2 : ℝ) ^ j / m)
    (∀ s, lb s.card ≤ err s) ∧
      (∑ j ∈ range (n + 1), (n.choose j : ℝ) * prob j * lb j) ≤ ∑ s, prob s.card * err s := by
  classical
  intro err prob lb
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have part s : lb s.card ≤ err s := by
    have ep i y : E s i y≤1 := (en s i) ▸
      single_le_sum (s := univ) (fun y _ => e0 _ _ y) (mem_univ y)
    have dp y i : D s y i≤1 := (dn s y) ▸
      single_le_sum (s := univ) (fun i _ => d0 _ _ i) (mem_univ i)
    have one : (∑ i, ∑ y, E s i y*D s y i) ≤ m := calc
      _ ≤ ∑ i, ∑ y, E s i y := sum_le_sum fun i _ => sum_le_sum fun y _ =>
        mul_le_of_le_one_right (e0 _ _ _) (dp _ _)
      _ = _ := by simp [en]
    have card : (∑ i, ∑ y, E s i y*D s y i) ≤ (2:ℝ)^s.card := calc
      _ = ∑ y, ∑ i, E s i y*D s y i := sum_comm
      _ ≤ ∑ y, ∑ i, D s y i := sum_le_sum fun y _ => sum_le_sum fun i _ =>
        mul_le_of_le_one_left (d0 _ _ _) (ep _ _)
      _ = _ := by simp [dn]
    exact max_le (sub_nonneg.mpr ((div_le_one mp).mpr one))
      (sub_le_sub_left (div_le_div_of_nonneg_right card mp.le) _)
  refine ⟨part,?_⟩
  have regroup := sum_powerset (univ : Finset (Fin n)) (fun s => prob s.card * lb s.card)
  simp only [powerset_univ,card_univ,Fintype.card_fin] at regroup
  calc _ = ∑ s : Finset (Fin n), prob s.card*lb s.card := by
          rw [regroup]; apply sum_congr rfl; intro j _
          rw [sum_powersetCard j univ (fun j => prob j*lb j), nsmul_eq_mul,card_univ,
            Fintype.card_fin]; ring
       _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (part s)
         (mul_nonneg (pow_nonneg (sub_nonneg.mpr hd.2) _) (pow_nonneg hd.1 _))

end InformationTheory
