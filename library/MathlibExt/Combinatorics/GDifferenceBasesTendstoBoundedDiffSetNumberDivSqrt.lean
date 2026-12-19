/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GDifferenceBasesExistsBoundedDiffSetCardDivSqrtTendsto
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.Energy

/-!
# Asymptotics for sets with bounded difference counts

We prove that the largest subset of `[1, n]` in which every nonzero difference has at most `g`
representations has size asymptotic to `√(gn)`. The lower bound uses the existing Ruzsa-graph
construction. For the upper bound, we apply the additive-energy inequality to the set and a
short interval, then let the interval length be a small fixed proportion of `n`.
-/

namespace MetaMathlibExt

open Filter Topology
open scoped Combinatorics.Additive Pointwise

@[expose] public section

private theorem addEnergy_eq_sum_subRepCount (A B : Finset ℤ) :
    A.addEnergy B = ∑ p ∈ B ×ˢ B, subRepCount A (p.2 - p.1) := by
  let S := ((B ×ˢ B) ×ˢ (A ×ˢ A)).filter fun x =>
    x.2.1 + x.1.1 = x.2.2 + x.1.2
  have hfiber (p : ℤ × ℤ) (hp : p ∈ B ×ˢ B) :
      subRepCount A (p.2 - p.1) = (S.filter fun x => x.1 = p).card := by
    let e : (ℤ × ℤ) ↪ ((ℤ × ℤ) × (ℤ × ℤ)) :=
      ⟨fun q => (p, q), fun _ _ h => congrArg Prod.snd h⟩
    rw [subRepCount, ← Finset.card_map e]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hp, hq.1⟩, ?_⟩
      change q.1 + p.1 = q.2 + p.2
      omega
    · rintro ⟨hxS, hxp⟩
      have hx := Finset.mem_filter.mp hxS
      refine ⟨x.2, ⟨(Finset.mem_product.mp hx.1).2, ?_⟩, ?_⟩
      · rw [← hxp]
        omega
      · exact Prod.ext hxp.symm rfl
  calc
    A.addEnergy B = S.card := by
      rw [Finset.addEnergy]
      exact Finset.card_equiv (Equiv.prodComm (ℤ × ℤ) (ℤ × ℤ)) (fun x => by
        simp only [Finset.mem_filter, Finset.mem_product, S]
        constructor
        · rintro ⟨⟨haa, hbb⟩, heq⟩
          exact ⟨⟨hbb, haa⟩, by simpa [add_comm] using heq⟩
        · rintro ⟨⟨hbb, haa⟩, heq⟩
          exact ⟨⟨haa, hbb⟩, by simpa [add_comm] using heq⟩)
    _ = ∑ p ∈ B ×ˢ B, subRepCount A (p.2 - p.1) := by
      symm
      calc
        _ = ∑ p ∈ B ×ˢ B, (S.filter fun x => x.1 = p).card := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hfiber p hp
        _ = (S.filter fun x => x.1 ∈ B ×ˢ B).card :=
          Finset.sum_card_fiberwise_eq_card_filter S (B ×ˢ B) Prod.fst
        _ = S.card := by
          congr 1
          exact Finset.filter_eq_self.mpr fun x hx =>
            (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1

private theorem addEnergy_le_of_subRepCount_le (A B : Finset ℤ) (g : ℕ)
    (hA : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    A.addEnergy B ≤ B.card ^ 2 * g + B.card * A.card := by
  rw [addEnergy_eq_sum_subRepCount]
  calc
    _ ≤ ∑ p ∈ B ×ˢ B, (g + if p.1 = p.2 then A.card else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p.1 = p.2
      · rw [← h, sub_self, subRepCount_zero]
        simp
      · simpa [h] using hA (p.2 - p.1) (sub_ne_zero.mpr (Ne.symm h))
    _ = B.card ^ 2 * g + B.card * A.card := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_product]
      simp [pow_two, mul_assoc]

private theorem card_add_self_le {A : Finset ℤ} {n : ℕ}
    (hA : A ⊆ Finset.Icc 1 (n : ℤ)) : (A + A).card ≤ 2 * n := by
  calc
    (A + A).card ≤ (Finset.Icc (2 : ℤ) (2 * n : ℤ)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp (hA hb)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ ≤ 2 * n := by simp

private theorem card_sq_le {A : Finset ℤ} {g n : ℕ}
    (hsub : A ⊆ Finset.Icc 1 (n : ℤ))
    (hA : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    A.card ^ 2 ≤ 2 * n * (g + 1) := by
  by_cases hzero : A = ∅
  · simp [hzero]
  have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzero)
  have henergy := Finset.le_card_add_mul_addEnergy A A
  have hupper := addEnergy_le_of_subRepCount_le A A g hA
  have hsum := card_add_self_le hsub
  have hmain : A.card ^ 2 * A.card ^ 2 ≤
      (2 * n) * (A.card ^ 2 * g + A.card * A.card) :=
    henergy.trans (Nat.mul_le_mul hsum hupper)
  nlinarith

private theorem boundedDiffSetNumber_spec (g n : ℕ) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) ∧
      A.card = boundedDiffSetNumber g n ∧
      ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g := by
  let S := {k | ∃ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) ∧ A.card = k ∧
    ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g}
  have hne : S.Nonempty := ⟨0, ∅, by simp [subRepCount]⟩
  have hbdd : BddAbove S := by
    refine ⟨n, ?_⟩
    rintro k ⟨A, hA, rfl, -⟩
    simpa using Finset.card_le_card hA
  simpa only [Set.mem_ofPred_eq, boundedDiffSetNumber, S] using Nat.sSup_mem hne hbdd

private theorem boundedDiffSetNumber_sq_le (g n : ℕ) :
    boundedDiffSetNumber g n ^ 2 ≤ 2 * n * (g + 1) := by
  obtain ⟨A, hsub, hcard, hA⟩ := boundedDiffSetNumber_spec g n
  rw [← hcard]
  exact card_sq_le hsub hA

private theorem card_add_Icc_le {A : Finset ℤ} {n : ℕ}
    (hA : A ⊆ Finset.Icc 1 (n : ℤ)) (m : ℕ) :
    (A + Finset.Icc 0 (m : ℤ)).card ≤ n + m := by
  calc
    (A + Finset.Icc 0 (m : ℤ)).card ≤
        (Finset.Icc (1 : ℤ) (n + m : ℕ)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp hb
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ = n + m := by
      rw [Int.card_Icc]
      norm_num
      rw [Int.toNat_add (by positivity) (by positivity)]
      simp

private theorem boundedDiffSetNumber_energy_bound (g n m : ℕ) :
    boundedDiffSetNumber g n ^ 2 * (m + 1) ^ 2 ≤
      (n + m) * ((m + 1) ^ 2 * g + (m + 1) * boundedDiffSetNumber g n) := by
  obtain ⟨A, hsub, hcard, hA⟩ := boundedDiffSetNumber_spec g n
  let B := Finset.Icc (0 : ℤ) (m : ℤ)
  have hBcard : B.card = m + 1 := by simp [B]
  have henergy := Finset.le_card_add_mul_addEnergy A B
  have hupper := addEnergy_le_of_subRepCount_le A B g hA
  have hsum := card_add_Icc_le hsub m
  rw [hcard, hBcard] at henergy hupper
  exact henergy.trans (Nat.mul_le_mul hsum hupper)

private theorem tendsto_boundedDiffSetNumber_div_nat (g : ℕ) :
    Tendsto (fun n : ℕ => (boundedDiffSetNumber g n : ℝ) / n) atTop (𝓝 0) := by
  let C : ℕ := 2 * (g + 1)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (boundedDiffSetNumber g n : ℝ) / n ≤ Real.sqrt ((C : ℝ) / n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    have hs := boundedDiffSetNumber_sq_le g n
    have hsR : (boundedDiffSetNumber g n : ℝ) ^ 2 ≤ (C : ℝ) * n := by
      exact_mod_cast (show boundedDiffSetNumber g n ^ 2 ≤ C * n by
        simpa [C, mul_assoc, mul_left_comm, mul_comm] using hs)
    field_simp
    nlinarith
  have hdiv : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((C : ℝ) / n)) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ => Real.sqrt x) ∘ fun n : ℕ => (C : ℝ) / n)
      atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  exact squeeze_zero' (Eventually.of_forall fun n => by positivity) hupper hsqrt

private theorem normalized_boundedDiffSetNumber_sq_le (g n L : ℕ) (hg : 0 < g)
    (hn : 0 < n) (hL : 0 < L) :
    (boundedDiffSetNumber g n : ℝ) ^ 2 / ((g : ℝ) * n) ≤
      (1 + 1 / (L : ℝ)) *
        (1 + (L : ℝ) / g * ((boundedDiffSetNumber g n : ℝ) / n)) := by
  let k := boundedDiffSetNumber g n
  let m := n / L
  let b := m + 1
  have hE := boundedDiffSetNumber_energy_bound g n m
  have hER : (k : ℝ) ^ 2 * (b : ℝ) ^ 2 ≤
      ((n : ℝ) + m) * ((b : ℝ) ^ 2 * g + b * k) := by
    exact_mod_cast hE
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hbR : (0 : ℝ) < b := by positivity
  have hmNat : L * m ≤ n := Nat.mul_div_le n L
  have hmR : (L : ℝ) * m ≤ n := by exact_mod_cast hmNat
  have hfactor : ((n : ℝ) + m) / n ≤ 1 + 1 / (L : ℝ) := by
    rw [div_le_iff₀ hnR, div_eq_mul_inv]
    field_simp
    nlinarith
  have hnbNat : n ≤ L * b := (Nat.lt_mul_div_succ n hL).le
  have hnbR : (n : ℝ) ≤ L * b := by exact_mod_cast hnbNat
  have hknb : (k : ℝ) * n ≤ (k : ℝ) * (L * b) :=
    mul_le_mul_of_nonneg_left hnbR (by positivity)
  have hkfactor : (k : ℝ) / ((g : ℝ) * b) ≤
      (L : ℝ) / g * ((k : ℝ) / n) := by
    field_simp
    nlinarith
  calc
    (k : ℝ) ^ 2 / ((g : ℝ) * n) =
        ((k : ℝ) ^ 2 * (b : ℝ) ^ 2) / ((b : ℝ) ^ 2 * g * n) := by field_simp
    _ ≤ (((n : ℝ) + m) * ((b : ℝ) ^ 2 * g + b * k)) /
        ((b : ℝ) ^ 2 * g * n) :=
      div_le_div_of_nonneg_right hER (by positivity)
    _ = (((n : ℝ) + m) / n) * (1 + (k : ℝ) / ((g : ℝ) * b)) := by
      field_simp
    _ ≤ (1 + 1 / (L : ℝ)) *
        (1 + (L : ℝ) / g * ((k : ℝ) / n)) := by
      gcongr

private theorem card_le_boundedDiffSetNumber {A : Finset ℤ} {g n : ℕ}
    (hsub : A ⊆ Finset.Icc 1 (n : ℤ))
    (hA : ∀ x : ℤ, x ≠ 0 → subRepCount A x ≤ g) :
    A.card ≤ boundedDiffSetNumber g n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro k ⟨B, hB, rfl, -⟩
    simpa using Finset.card_le_card hB
  · exact ⟨A, hsub, rfl, hA⟩

/-- **Asymptotics of the largest sets with bounded difference counts.** For a finite set $A$ of
integers and an integer $x$, write $r_{A-A}(x)$ for the number of ordered pairs
$(a, a') \in A \times A$ with $a - a' = x$. For every integer $g \ge 1$, let $\alpha_g(n)$ be the
largest size of a set $A$ of integers in the interval $[1, n]$ with $r_{A-A}(x) \le g$ for every
nonzero integer $x$. Then $\alpha_g(n) / \sqrt{gn} \to 1$ as $n \to \infty$, that is,
$\alpha_g(n) = (1 + o_g(1)) \sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Theorem 3 (`integers-2025-A77-thm-3`). -/
public theorem tendsto_boundedDiffSetNumber_div_sqrt (g : ℕ) (hg : 0 < g) :
    Tendsto (fun n : ℕ => (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n))
      atTop (𝓝 1) := by
  obtain ⟨A, hA, hAtend⟩ := exists_boundedDiffSet_card_div_sqrt_tendsto g hg
  rw [tendsto_order]
  constructor
  · intro c hc
    filter_upwards [hAtend.eventually_const_lt hc, eventually_gt_atTop 0] with n hcn hn
    have hcard := card_le_boundedDiffSetNumber (hA n).1 (hA n).2
    have hspos : (0 : ℝ) < Real.sqrt (g * n) := by positivity
    exact hcn.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hspos.le)
  · intro c hc
    let η := c ^ 2 - 1
    let s := min (1 / 2 : ℝ) (η / 4)
    have hη : 0 < η := by dsimp [η]; nlinarith
    have hs : 0 < s := lt_min (by norm_num) (div_pos hη (by norm_num))
    have hs_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_eta : s ≤ η / 4 := min_le_right _ _
    have hsc : (1 + s) ^ 2 < c ^ 2 := by
      dsimp [η] at hs_eta
      nlinarith [sq_nonneg s]
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / s)
    have hLpos : 0 < L := by
      have : (0 : ℝ) < L := (one_div_pos.mpr hs).trans hL
      exact_mod_cast this
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
    have hLinv : 1 / (L : ℝ) < s := (one_div_lt hLR hs).2 hL
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    have hdiagT : Tendsto
        (fun n : ℕ => (L : ℝ) / g * ((boundedDiffSetNumber g n : ℝ) / n))
        atTop (𝓝 0) := by
      convert tendsto_const_nhds.mul (tendsto_boundedDiffSetNumber_div_nat g) using 1
      simp
    have hdiag : ∀ᶠ n : ℕ in atTop,
        (L : ℝ) / g * ((boundedDiffSetNumber g n : ℝ) / n) < s :=
      hdiagT.eventually (gt_mem_nhds hs)
    filter_upwards [hdiag, eventually_gt_atTop 0] with n hdn hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt : (0 : ℝ) < Real.sqrt (g * n) := by positivity
    have hnorm := normalized_boundedDiffSetNumber_sq_le g n L hg hn hLpos
    have heq : ((boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n)) ^ 2 =
        (boundedDiffSetNumber g n : ℝ) ^ 2 / ((g : ℝ) * n) := by
      rw [div_pow, Real.sq_sqrt]
      positivity
    rw [← heq] at hnorm
    have hrhs :
        (1 + 1 / (L : ℝ)) *
            (1 + (L : ℝ) / g * ((boundedDiffSetNumber g n : ℝ) / n)) <
          (1 + s) ^ 2 := by
      rw [pow_two]
      gcongr
    have hsq : ((boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n)) ^ 2 < c ^ 2 :=
      hnorm.trans_lt (hrhs.trans hsc)
    have hratio : 0 ≤ (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n) := by positivity
    nlinarith [sq_nonneg (c - (boundedDiffSetNumber g n : ℝ) / Real.sqrt (g * n))]

/-- **Upper bound for sets with bounded difference multiplicities.** For natural numbers $g$ and
$n$, let $\alpha_g(n)$ be the largest size of a set $A \subseteq \{1, \dots, n\}$ such that every
nonzero integer $x$ is the difference $a - a'$ of at most $g$ ordered pairs
$(a, a') \in A \times A$. If $g \ge 1$, then for every real $\varepsilon > 0$ we have
$\alpha_g(n) \le (1 + \varepsilon)\sqrt{gn}$ for all sufficiently large $n$; that is,
$\alpha_g(n) \le (1 + o(1))\sqrt{gn}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Proposition 1 (`integers-2025-A77-prop-1`). -/
public theorem boundedDiffSetNumber_le_one_add_mul_sqrt (g : ℕ) (hg : 0 < g) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (boundedDiffSetNumber g n : ℝ) ≤ (1 + ε) * Real.sqrt (g * n) := by
  filter_upwards [(tendsto_boundedDiffSetNumber_div_sqrt g hg).eventually
    (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)), eventually_gt_atTop 0] with n hn hn0
  have hsqrt : (0 : ℝ) < Real.sqrt (g * n) := by positivity
  exact ((div_lt_iff₀ hsqrt).mp hn).le

end

end MetaMathlibExt
