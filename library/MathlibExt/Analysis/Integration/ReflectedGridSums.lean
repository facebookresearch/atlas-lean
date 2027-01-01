/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.UnitPartition

/-!
# Reflection and cancellation on uniform Riemann grids

Uniform subdivisions of lattice boxes allow arbitrary closed-cell tags. When the box is
symmetric about zero in each selected coordinate, reflecting those coordinates pairs the
cells and replaces a sampling offset by its complement on those axes.
In particular the midpoint sum of an antisymmetric function vanishes at *each* resolution,
without any regularity assumption. For a Riemann integrable function the tagged-sum limit
then vanishes as well.
-/

public section

open Set Metric Filter BoxIntegral BoxIntegral.unitPartition
open scoped Topology

namespace ReflectedGridSums

variable {ι : Type*} [Fintype ι] {B : Box ι}
local notation "RI" => IntegrationParams.Riemann
local notation "V" => BoxAdditiveMap.volume

private noncomputable def retag (n : ℕ) [NeZero n] (B : Box ι) (q : (ι → ℤ) → ι → ℝ)
    (hq : ∀ ν ∈ admissibleIndex n B, q ν ∈ Box.Icc (box n ν)) : TaggedPrepartition B := by
  let grid : ↥(admissibleIndex n B) → Box ι := fun ν => box n ν.val
  let t : ↥(admissibleIndex n B) → Box.Icc B := fun ν =>
    ⟨q ν.val, Box.le_iff_Icc.mp (mem_admissibleIndex_iff.mp ν.property) (hq ν.val ν.property)⟩
  let ext := Function.extend grid t (fun _ => ⟨B.upper, B.upper_mem_Icc⟩)
  exact ⟨(prepartition n B).toPrepartition, fun J => (ext J).val, fun J => (ext J).property⟩

private theorem tag_on_grid (n : ℕ) [NeZero n] {q : (ι → ℤ) → ι → ℝ} (hq)
    {ν : ι → ℤ} (hν : ν ∈ admissibleIndex n B) : (retag n B q hq).tag (box n ν) = q ν := by
  let grid : ↥(admissibleIndex n B) → Box ι := fun k => box n k.val
  have hi : Function.Injective grid := (box_injective n).comp Subtype.val_injective
  exact congrArg Subtype.val (hi.extend_apply _ _ ⟨ν, hν⟩)

private theorem sum_eq (n : ℕ) [NeZero n] (f : (ι → ℝ) → ℝ) {q : (ι → ℤ) → ι → ℝ} (hq) :
    integralSum f V (retag n B q hq) =
      (∑ ν ∈ admissibleIndex n B, f (q ν)) / n ^ Fintype.card ι := by
  classical
  unfold integralSum
  change ∑ J ∈ (admissibleIndex n B).image (box n), _ = _
  rw [Finset.sum_image (box_injective n).injOn, Finset.sum_div]
  apply Finset.sum_congr rfl; intro ν hν
  simp only [BoxAdditiveMap.volume_apply, box.upper_sub_lower, Finset.prod_const, Finset.card_univ,
    tag_on_grid n hq hν, smul_eq_mul, div_eq_inv_mul, mul_one, inv_pow]

/-- **Uniform-grid sums converge with independently chosen tags.**
Let $B$ be a box with integral vertices in a finite real coordinate space of dimension $d$,
and let $f$ have tagged Riemann integral $v$ there. At level $n\ge0$, put $m=n+1$ and choose
one point $q_{n,k}$ in each closed grid cell $[k/m,(k+1)/m]$ of $B$. Then
$m^{-d}\sum_k f(q_{n,k})\to v$. The tags may vary with both the level and the cell.

Source: proved here. -/
theorem tendsto_tagged_grid (hB : hasIntegralVertices B) {f : (ι → ℝ) → ℝ} {v : ℝ}
    (hf : HasIntegral B RI f V v) (q : ℕ → (ι → ℤ) → ι → ℝ)
    (hq : ∀ n ν, ν ∈ admissibleIndex (n + 1) B → q n ν ∈ Box.Icc (box (n + 1) ν)) :
    Tendsto (fun n : ℕ => (∑ ν ∈ admissibleIndex (n + 1) B, f (q n ν)) /
      ((n : ℝ) + 1) ^ Fintype.card ι) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr; intro ε he
  obtain ⟨r, hr, hsum⟩ := hasIntegral_iff.mp hf (ε / 2) (half_pos he)
  filter_upwards [(tendsto_order.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2
    (r 0 0) (r 0 0).prop] with n hn
  let π := retag (n + 1) B (q n) (hq n)
  have hp : π.IsPartition := prepartition_isPartition (n + 1) hB
  have hb : IntegrationParams.Riemann.MemBaseSet B 0 (r 0) π := by
    refine ⟨?_, ?_, fun h => by simp [IntegrationParams.Riemann] at h,
      fun h => by simp [IntegrationParams.Riemann] at h⟩
    · intro J hJ x hx
      obtain ⟨ν, hν, rfl⟩ := mem_prepartition_iff.mp (show J ∈ prepartition (n+1) B from hJ)
      have ht : π.tag (box (n + 1) ν) ∈ Box.Icc (box (n + 1) ν) := by
        rw [show π.tag _ = q n ν from tag_on_grid _ _ hν]; exact hq n ν hν
      have hd := dist_le_diam_of_mem (Box.isBounded_Icc _) hx ht
      rw [show r 0 = fun _ => r 0 0 from funext_iff.mpr (hr 0 rfl)]
      exact hd.trans ((diam_boxIcc _ ν).trans (by simpa using hn.le))
    · intro _ J hJ
      obtain ⟨ν, hν, rfl⟩ := mem_prepartition_iff.mp (show J ∈ prepartition (n+1) B from hJ)
      rw [show π.tag _ = q n ν from tag_on_grid _ _ hν]; exact hq n ν hν
  have H := (hsum 0 π hb hp).trans_lt (half_lt_self he)
  simpa only [π, sum_eq, Nat.cast_succ] using H

private def flip (S : Finset ι) [DecidableEq ι] (ν : ι → ℤ) (i : ι) :=
  if i ∈ S then -ν i - 1 else ν i

private theorem flip_mem [DecidableEq ι] {S : Finset ι} (hs : ∀ i ∈ S, B.lower i = -B.upper i)
    (m : ℕ) [NeZero m] {ν : ι → ℤ} (hν : ν ∈ admissibleIndex m B) :
    flip S ν ∈ admissibleIndex m B := by
  rw [mem_admissibleIndex_iff, Box.le_iff_bounds] at hν ⊢
  have lo := hν.1; have up := hν.2
  have bounds (i : ι) : B.lower i ≤ (flip S ν i : ℝ) / m ∧
      ((flip S ν i : ℝ) + 1) / m ≤ B.upper i := by
    have a := lo i; have b := up i
    change B.lower i ≤ (ν i : ℝ) / m at a; change ((ν i : ℝ) + 1) / m ≤ B.upper i at b
    by_cases hi : i ∈ S
    · simp only [flip, ite_eq_left hi, Int.cast_sub, Int.cast_neg, Int.cast_one, hs i hi]
      rw [hs i hi] at a
      simp only [add_div, sub_div, neg_div] at a b ⊢
      constructor <;> linarith only [a, b]
    · simpa only [flip, ite_eq_right hi] using And.intro a b
  exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩

/-- **Reflecting a grid sum complements its sampling offsets.**
Let $B$ be a box in a finite real coordinate space, symmetric about zero on a specified set
$S$ of axes. At a positive integer resolution $m$, sum over the grid cells of side $1/m$
contained in $B$. For any real function $f$ and offset vector $a$, the sum of $f$ at the
reflections of the points $(k+a)/m$ equals its sum at $(k+a')/m$, where $a'_i=1-a_i$ on
$S$ and $a'_i=a_i$ elsewhere. No integrability or restriction on the offsets is needed.

Source: proved here. -/
theorem reflected_sum [DecidableEq ι] (S : Finset ι) (hs : ∀ i ∈ S, B.lower i = -B.upper i)
    (m : ℕ) [NeZero m] (a : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∑ ν ∈ admissibleIndex m B, f (fun i => if i ∈ S then -((ν i + a i) / m) else
      (ν i + a i) / m)) = ∑ ν ∈ admissibleIndex m B, f (fun i =>
        (ν i + (if i ∈ S then 1 - a i else a i)) / m) := by
  have hinv : Function.Involutive (flip S) := by
    intro ν; ext i; by_cases h : i ∈ S <;> simp [flip, h]
  apply Finset.sum_equiv hinv.toPerm
  · intro ν; exact ⟨flip_mem hs m, fun h => hinv ν ▸ flip_mem hs m h⟩
  · intro ν _; congr 1; funext i; change _ = ((flip S ν i : ℝ) + _) / m
    by_cases h : i ∈ S <;> simp [flip, h]; ring

/-- **An antisymmetric Riemann integrand on a lattice box has integral zero.**
Let $B$ be a box with integral vertices in a finite real coordinate space, symmetric about
zero in the coordinates in $S$. Suppose a real function $f$ is tagged Riemann integrable on
$B$ and negating those coordinates negates $f$ at each point of the closed box. Then the
tagged Riemann integral of $f$ there is zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.13, p. 102, asks for cancellation under joint negation on $[-1,1]^2$ from the definition.
Here the midpoint sums cancel before taking the tagged-sum limit. -/
theorem hasIntegral_zero [DecidableEq ι] (S : Finset ι) (hB : hasIntegralVertices B)
    (hs : ∀ i ∈ S, B.lower i = -B.upper i) {f : (ι → ℝ) → ℝ} (hf : Integrable B RI f V)
    (ho : ∀ x ∈ Box.Icc B, f (fun i => if i ∈ S then -x i else x i) = -f x) :
    HasIntegral B RI f V 0 := by
  let q (n : ℕ) (ν : ι → ℤ) (i : ι) : ℝ := (ν i + 1 / 2) / (n + 1)
  have hq (n : ℕ) (ν : ι → ℤ) : q n ν ∈ Box.Icc (box (n + 1) ν) := by
    constructor <;> intro i <;> simp only [q, box_lower, box_upper, Nat.cast_succ]
    · gcongr; linarith
    · gcongr; linarith
  have hc := tendsto_tagged_grid hB hf.hasIntegral q (fun n ν _ => hq n ν)
  have hz (n : ℕ) : ∑ ν ∈ admissibleIndex (n + 1) B, f (q n ν) = 0 := by
    have h := reflected_sum S hs (n + 1) (fun _ => 1 / 2) f
    have hodd (ν : ι → ℤ) (hν : ν ∈ admissibleIndex (n + 1) B) := ho (q n ν)
      (Box.le_iff_Icc.mp (mem_admissibleIndex_iff.mp hν) (hq n ν))
    have eq : (∑ ν ∈ admissibleIndex (n + 1) B, f (fun i => if i ∈ S then -(q n ν i) else
      q n ν i)) = -(∑ ν ∈ admissibleIndex (n + 1) B, f (q n ν)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hodd
    norm_num [q, Nat.cast_succ] at h eq ⊢; linarith
  simp only [hz, zero_div] at hc
  convert hf.hasIntegral using 1; exact tendsto_nhds_unique tendsto_const_nhds hc

end ReflectedGridSums
