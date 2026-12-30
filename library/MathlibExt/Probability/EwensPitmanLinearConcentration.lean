/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import MathlibExt.Probability.ChineseRestaurant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ewens–Pitman block counts when concentration grows linearly

Within a row of length `n`, the concentration stays at `lam * n`. We pass from labeled
partitions to the count by summing over all legal placements of the last label. Bounded
one-step errors in the mean and variance recursions give the two linear asymptotics.
For the CLT, compare centered characteristic functions with Gaussian ones, transporting
the test frequency backwards through the affine seating recursion. All estimates are
within individual rows; the probability spaces need not be coupled.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace WantedExt.Biology.EwensPitmanLinearConcentrationWanted

/-- **Labeled sample partitions.** A partition of all `m` customer labels in `Fin m`, not just
a list of block sizes. For `m = 0` there is one partition, with no blocks.

Source: Contardi, Dolera and Favaro, [Theorem 1.2, p. 3](https://arxiv.org/pdf/2412.11493v1#page=3). -/
abbrev SamplePartition (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))

/-- Each row uses the full discrete sigma-algebra on its finite set of partitions. -/
local instance (m : ℕ) : MeasurableSpace (SamplePartition m) := ⊤

/-- **Number of occupied blocks.** Count the blocks of a given labeled partition and cast the
result to a real number. Its distribution depends on the supplied partition law.

Source: Contardi, Dolera and Favaro, [Theorem 1.2, p. 3](https://arxiv.org/pdf/2412.11493v1#page=3). -/
noncomputable def blockCount {m : ℕ} (π : SamplePartition m) : ℝ := π.parts.card

/-- **Mean coefficient at linear concentration.** For `0 ≤ α < 1` and `lam > 0`, the mean
of the final block count in a row with concentration `lam * n` differs from `n` times this
coefficient by a bounded amount. At zero discount the coefficient is `lam * log (1 + 1/lam)`.

Source: Contardi, Dolera and Favaro, [Theorem 1.2, p. 3](https://arxiv.org/pdf/2412.11493v1#page=3). -/
noncomputable def meanCoeff (α lam : ℝ) : ℝ :=
  if α = 0 then lam * Real.log (1 + 1 / lam)
  else lam / α * (Real.rpow (1 + 1 / lam) α - 1)

/-- **Variance coefficient at linear concentration.** For `0 ≤ α < 1` and `lam > 0`, the
block-count variance differs from `n` times this positive coefficient by a bounded amount.
The value at zero discount is the right limit. Outside the model's parameter range the
formula is still defined but need not be nonnegative.

Source: Contardi, Dolera and Favaro, [Theorem 1.2, p. 3](https://arxiv.org/pdf/2412.11493v1#page=3). -/
noncomputable def varianceCoeff (α lam : ℝ) : ℝ :=
  if α = 0 then lam * Real.log (1 + 1 / lam) - lam / (lam + 1)
  else lam / α * (Real.rpow (1 + 1 / lam) (2 * α) * (1 - α / (1 + lam)) -
    Real.rpow (1 + 1 / lam) α)


open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant Finset
open scoped BigOperators

noncomputable section

private abbrev Row := (n m : ℕ) → ProbabilityMeasure (SamplePartition m)
private abbrev Rule (α lam : ℝ) (P : Row) :=
  ∀ n m : ℕ, 0 < n → m < n → ∀ (π : SamplePartition m) (π' : SamplePartition (m + 1)),
    (∀ i j : Fin m, i ∈ π.part j ↔ i.castSucc ∈ π'.part j.castSucc) →
      (P n (m + 1) : Measure _) {π'} = (P n m : Measure _) {π} * ENNReal.ofReal
        (if (π'.part (Fin.last m)).card = 1 then (lam * n + α * blockCount π) / (lam * n + m)
         else (((π'.part (Fin.last m)).card : ℝ) - 1 - α) / (lam * n + m))

private def prob (a l : ℝ) (n k : ℕ) (x : ℝ) := (l * n + a * x) / (l * n + k)

private def slope (a l : ℝ) (n k : ℕ) := a / (l * n + k)
private abbrev mass {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (π : SamplePartition k) :=
    (ν : Measure _).real {π}

private def avg {E : Type*} [AddCommMonoid E] [Module ℝ E] {k : ℕ} (ν :
    ProbabilityMeasure (SamplePartition k)) (f : ℝ → E) :=
  ∑ π, mass ν π • f (blockCount π)
private instance instDiscreteMeasurableSpaceSamplePartition (k : ℕ) :
    DiscreteMeasurableSpace (SamplePartition k) := ⟨fun _ ↦ trivial⟩

private lemma avg_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ}
    (ν : ProbabilityMeasure (SamplePartition k)) (f : ℝ → E) :
    avg ν f = ∫ π, f (blockCount π) ∂(ν : Measure (SamplePartition k)) :=
      (integral_fintype Integrable.of_finite).symm

private lemma mass_one {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) : ∑ π,
    mass ν π = 1 := by
  have h := avg_integral ν (fun _ ↦ (1 : ℝ)); simpa [avg] using h

private lemma avg_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {k : ℕ} (ν :
    ProbabilityMeasure (SamplePartition k)) (b : E) : avg ν (fun _ ↦ b) = b := by
  unfold avg; rw [← sum_smul, mass_one, one_smul]

private lemma bc_bounds {k : ℕ} (π : SamplePartition k) : 0 ≤ blockCount π ∧ blockCount π ≤ k := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  unfold blockCount
  exact_mod_cast (show π.parts.card ≤ k by simpa using π.card_parts_le_card)

private lemma p_bounds {a l : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) {n k : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ k) :
    0 ≤ prob a l n k x ∧ prob a l n k x ≤ 1 := by
  have den : 0 < l * n + k := by positivity
  refine ⟨div_nonneg (by positivity) den.le, (div_le_one den).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right ha'.le hx]

private lemma pull_part {k : ℕ} (π : SamplePartition k) (c : Option π.parts) (i j : Fin k) :
    i ∈ π.part j ↔ i.castSucc ∈ (seat π c).part j.castSucc := by
  let σ := seat π c
  let B := σ.part j.castSucc
  let A := univ.filter fun x : Fin k ↦ x.castSucc ∈ B
  have hj : j ∈ A := by simp [A, B, Finpartition.mem_part_self]
  have hA : A ∈ π.parts := by
    rw [← comap_castSucc_seat π c]
    exact Finpartition.mem_comap_parts.mpr ⟨⟨_, hj⟩, B, σ.part_mem.mpr (mem_univ _), rfl⟩
  rw [π.part_eq_of_mem hA hj]; simp [A, B, σ]

private def choices (k : ℕ) : (Σ π : SamplePartition k,
    Option π.parts) ≃ SamplePartition (k + 1) := by
  classical
  apply Equiv.ofBijective (fun z ↦ seat z.1 z.2); constructor
  · rintro ⟨π, c⟩ ⟨σ, d⟩ eq
    have ps : π = σ := (comap_castSucc_seat π c).symm.trans ((congrArg
      (Finpartition.comap Fin.castSucc) eq).trans (comap_castSucc_seat σ d))
    subst σ; exact congrArg (Sigma.mk π) (seat_injective π eq)
  · intro σ; obtain ⟨c, h⟩ := exists_seat_eq σ; exact ⟨⟨_, c⟩, h⟩

private lemma last_new {k : ℕ} (π : SamplePartition k) : (newTable π).part (Fin.last k) =
    {Fin.last k} :=
  (newTable π).part_eq_of_mem (by simp) (by simp)

private lemma last_join {k : ℕ} (π : SamplePartition k) (B : π.parts) : (joinTable π B.1 B.2).part
    (Fin.last k) = insert (Fin.last k) (B.1.map Fin.castSuccEmb) :=
  (joinTable π B.1 B.2).part_eq_of_mem (by simp) (by simp)

private lemma counts {k : ℕ} (π : SamplePartition k) : blockCount (newTable π) = blockCount π + 1 ∧
    ∀ B : π.parts, blockCount (joinTable π B.1 B.2) = blockCount π := by
  classical
  have absent (F : Finset (Finset (Fin k))) (S : Finset (Fin (k + 1))) (hx : Fin.last k ∈ S) :
    S ∉ F.map (mapEmbedding Fin.castSuccEmb).toEmbedding := by
    rintro h; obtain ⟨C, _, rfl⟩ := mem_map.mp h; simp [Fin.castSucc_ne_last] at hx
  constructor
  · simp [blockCount, card_insert_of_notMem (absent _ _ (mem_singleton_self _))]
  · intro B
    unfold blockCount
    rw [parts_joinTable, card_insert_of_notMem (absent _ _ (mem_insert_self _ _)), card_map,
      card_erase_of_mem B.2]
    have := π.parts.card_pos.mpr ⟨_, B.2⟩
    congr 1
    omega

private lemma average_step {E : Type*} [AddCommMonoid E] [Module ℝ E] {a l : ℝ} {P : Row}
    (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs : Rule a l P) {n k : ℕ} (hn : 0 < n) (hk :
      k < n) (f : ℝ → E) :
    avg (P n (k + 1)) f = avg (P n k) (fun x ↦
      prob a l n k x • f (x + 1) + (1 - prob a l n k x) • f x) := by
  classical
  let ν := P n k; let ν' := P n (k + 1)
  have eq (π : SamplePartition k) (c : Option π.parts) := hs n k hn hk π (seat π c) (pull_part π c)
  let den := l * n + k; have hd : 0 < den := by dsimp [den]; positivity
  have nw (π : SamplePartition k) : mass ν' (seat π none) =
    mass ν π * prob a l n k (blockCount π) := by
    have e := congrArg ENNReal.toReal (eq π none)
    have np := (p_bounds ha ha' hl hn (bc_bounds π).1 (bc_bounds π).2).1
    unfold prob at np
    simpa only [ν, ν', mass, Measure.real, seat, last_new, card_singleton, ite_true,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal np, prob] using e
  have old (π : SamplePartition k) (B : π.parts) : mass ν' (seat π (some B)) =
    mass ν π * ((B.val.card : ℝ) - a) / den := by
    have e := congrArg ENNReal.toReal (eq π (some B))
    have nb := (π.nonempty_of_mem_parts B.property).card_pos
    have cardB : (1 : ℝ) ≤ B.val.card := by exact_mod_cast nb
    have w : 0 ≤ ((B.val.card : ℝ) - a) / den := div_nonneg (by linarith) hd.le
    simp only [seat, last_join, card_insert_of_notMem
      (show Fin.last k ∉ B.val.map Fin.castSuccEmb by simp [Fin.castSucc_ne_last]), card_map,
      show B.val.card + 1 ≠ 1 by omega, ite_false, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, ENNReal.toReal_mul] at e
    change _ = ((P n k : Measure _) {π}).toReal * (ENNReal.ofReal (((B.val.card :
      ℝ) - a) / den)).toReal at e
    rw [ENNReal.toReal_ofReal w] at e
    exact e.trans (by change mass ν π * (_ / den) = _; ring)
  unfold avg
  rw [← (choices k).sum_comp (fun σ ↦ mass ν' σ • f (blockCount σ)), Fintype.sum_sigma]
  apply sum_congr rfl
  intro π _
  change (∑ c : Option π.parts, mass ν' (seat π c) • f (blockCount (seat π c))) = _
  rw [Fintype.sum_option, nw]
  simp_rw [old]
  simp only [seat, (counts π).1, (counts π).2]
  rw [← sum_smul, smul_add, smul_smul, smul_smul]; congr 2
  have sz : ∑ B : π.parts, (B.val.card : ℝ) = k := by
    rw [sum_coe_sort π.parts (fun B ↦ (B.card : ℝ))]
    exact_mod_cast (show ∑ B ∈ π.parts, B.card = k by simpa using π.sum_card_parts)
  rw [← sum_div, ← mul_sum, sum_sub_distrib, sz]
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  change mass ν π * _ / den = mass ν π * (1 - _ / den)
  field_simp [hd.ne']
  dsimp [den, blockCount]
  ring

/-! ### Exact first and second moments in a finite row -/

private def mu {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) := avg ν id

private def varK {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) := avg ν (fun x ↦
    (x - mu ν) ^ 2)

private lemma avgR {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f : ℝ → ℝ) : avg ν f =
    ∑ π, mass ν π * f (blockCount π) := rfl

private lemma avnonneg {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) {f : ℝ → ℝ} (h :
    ∀ x ∈ Set.Icc (0 : ℝ) k, 0 ≤ f x) : 0 ≤ avg ν f :=
  sum_nonneg fun π _ ↦ mul_nonneg (measureReal_nonneg) (h _ (bc_bounds π))

private lemma avadd {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f g : ℝ → ℝ) :
    avg ν (fun x ↦ f x + g x) = avg ν f + avg ν g := by simp only [avgR, mul_add, sum_add_distrib]

private lemma avsub {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f g : ℝ → ℝ) :
    avg ν (fun x ↦ f x - g x) = avg ν f - avg ν g := by simp only [avgR, mul_sub, sum_sub_distrib]

private lemma avscale {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (c : ℝ) (f : ℝ → ℝ) :
    avg ν (fun x ↦ c * f x) = c * avg ν f := by simp only [avgR, mul_left_comm _ c, mul_sum]

private lemma mu_bounds {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) : 0 ≤ mu ν ∧ mu ν ≤
    k := by
  refine ⟨avnonneg _ (fun x hx ↦ hx.1), ?_⟩
  have h := avnonneg ν (f := fun x ↦ (k : ℝ) - id x) (fun x hx ↦ sub_nonneg.mpr hx.2)
  rw [avsub, avg_const] at h; exact sub_nonneg.mp h

private lemma var_nonneg {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) : 0 ≤ varK ν :=
    avnonneg _ (fun _ _ ↦ sq_nonneg _)

private lemma var_eq {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) :
    variance blockCount (ν : Measure (SamplePartition k)) = varK ν := by
  rw [variance_eq_integral (Measurable.of_discrete.aemeasurable), varK, avg_integral, mu,
    avg_integral]
  rfl

private lemma zeroCount (π : SamplePartition 0) : blockCount π = 0 := le_antisymm (by simpa using
    (bc_bounds π).2) (bc_bounds π).1

private lemma avg_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (ν :
    ProbabilityMeasure (SamplePartition 0)) (f : ℝ → E) : avg ν f = f 0 := by
  simp only [avg, zeroCount, ← sum_smul, mass_one, one_smul]

private lemma affine (a l : ℝ) (n k : ℕ) (x c : ℝ) :
    prob a l n k x = prob a l n k c + slope a l n k * (x - c) := by
  unfold prob slope
  ring

private lemma centered {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) : avg ν (fun x ↦
    x - mu ν) = 0 := by
  rw [avsub, avg_const]; exact sub_self _

private lemma moment_step {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs :
    Rule a l P) {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    let U := mu (P n k)
    let V := varK (P n k)
    let p := prob a l n k U
    let b := slope a l n k
    mu (P n (k + 1)) = U + p ∧ varK (P n (k + 1)) = (1 + 2 * b) * V + p * (1 - p) := by
  intro U V p b
  have step := average_step (E := ℝ) ha ha' hl hs hn hk
  have lin (x : ℝ) : prob a l n k x = p + b * (x - U) := affine ..
  have hm : mu (P n (k + 1)) = U + p := by
    unfold mu; rw [step]; change avg _ (fun x ↦ _ * (x + 1) + _ * x) = _
    calc
      _ = avg (P n k) (fun x ↦ (id x + p) + b * (x - U)) := by
        congr 1; funext x; rw [lin]; simp only [id_eq]; ring
      _ = _ := by rw [avadd, avscale, avadd, avg_const, centered]; simp [U, mu]
  refine ⟨hm, ?_⟩; rw [varK, hm, step]; simp only [smul_eq_mul]
  calc
    _ = avg (P n k) (fun x ↦ (1 + 2 * b) * (x-U) ^ 2 + b * (1-2*p) * (x-U) + p * (1-p)) := by
      congr 1; funext x; rw [lin]; ring
    _ = _ := by rw [avadd, avadd, avscale, avscale, avg_const, centered]; simp [V, varK, U]

private lemma abs_moment {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) : avg ν
    (fun x ↦ |x - mu ν|) ≤ Real.sqrt (varK ν) := by
  let d (x : ℝ) := |x - mu ν|; let z := avg ν d
  have h := avnonneg ν (f := fun x ↦ (d x - z) ^ 2) (fun _ _ ↦ sq_nonneg _)
  have eq : (fun x ↦ (d x - z) ^ 2) = fun x ↦ ((x - mu ν) ^ 2 - (2 * z) * d x) + z ^ 2 := by
    funext x
    dsimp [d]
    nlinarith [sq_abs (x - mu ν)]
  rw [eq, avadd, avsub, avscale, avg_const] at h
  have h' : z ^ 2 ≤ varK ν := by change 0 ≤ varK ν - 2*z*z + z ^ 2 at h; nlinarith
  exact le_trans (le_abs_self z) ((Real.sqrt_sq_eq_abs z) ▸ Real.sqrt_le_sqrt h')

/-! ### Smooth moment profiles on a row of length one

Write `t = k/n` and `R = (1+t/l) ^ a`. The mean profile `M` has derivative `u`, the
limiting new-table probability. The variance profile `V` satisfies
`V′ = 2a V/(l+t) + u(1-u)`. The derivative of `H = V / R²` is strictly positive in the
interior, proving positivity of the terminal variance without taking a square root first.
-/

private def base (l t : ℝ) := 1 + t / l

private def R (a l t : ℝ) := (base l t) ^ a

private def M (a l t : ℝ) := if a = 0 then l * Real.log (base l t) else l / a * (R a l t - 1)

private def u (a l t : ℝ) := l * R a l t / (l + t)
-- Divide the variance profile by the square of the mean recursion’s integrating factor.
-- Its derivative is the innovation variance divided by that same square.
private def H (a l t : ℝ) := M a l t / R a l t - l * t / (l + t)

private def V (a l t : ℝ) := R a l t ^ 2 * H a l t

private def dV (a l t : ℝ) := 2 * a / (l + t) * V a l t + u a l t * (1 - u a l t)

private lemma base_pos {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : 0 < base l t := by
  dsimp [base]
  positivity

private lemma R_pos (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : 0 < R a l t :=
    Real.rpow_pos_of_pos (base_pos hl ht) _

private lemma base_mul {l : ℝ} (hl : 0 < l) (t : ℝ) : base l t * l = l + t := by
  unfold base
  field_simp

private lemma mean_id (a l t : ℝ) : l + a * M a l t = l * R a l t := by
  by_cases e : a = 0
  · simp [e, R]
  · rw [M, ite_eq_right e]; field_simp; ring

private lemma deriv_R (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    HasDerivAt (R a l) (a * R a l t / (l + t)) t := by
  have db : HasDerivAt (base l) (1 / l) t := by exact ((hasDerivAt_id t).div_const l).const_add 1
  have bp := base_pos hl ht; have dt : l + t ≠ 0 := by positivity
  apply (db.rpow_const (p := a) (.inl bp.ne')).congr_deriv
  rw [Real.rpow_sub_one bp.ne']
  change _ = a * (base l t) ^ a / (l + t)
  rw [← base_mul hl t]
  field_simp

private lemma deriv_M (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    HasDerivAt (M a l) (u a l t) t := by
  have dt : l + t ≠ 0 := by positivity
  by_cases e : a = 0
  · subst a; have db : HasDerivAt (base l) (1 / l) t :=
      by exact ((hasDerivAt_id t).div_const l).const_add 1
    have h := (db.log (base_pos hl ht).ne').const_mul l
    convert h using 1
    · funext x; simp [M]
    · unfold u; rw [← base_mul hl t]; simp [R]; field_simp
  · have h := ((deriv_R a hl ht).sub_const 1).const_mul (l / a)
    convert h using 1
    · funext x; simp [M, e]
    · unfold u; field_simp

private lemma deriv_H (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    HasDerivAt (H a l) (u a l t * (1 - u a l t) / R a l t ^ 2) t := by
  have dt : l + t ≠ 0 := by positivity
  have dh := ((deriv_M a hl ht).div (deriv_R a hl ht) (R_pos a hl ht).ne').sub
    (((hasDerivAt_id t).const_mul l).div ((hasDerivAt_id t).const_add l) dt)
  apply dh.congr_deriv
  dsimp only [id_eq]
  unfold u
  field_simp [(R_pos a hl ht).ne']
  linear_combination -(l + t) * (mean_id a l t)

private lemma deriv_V (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    HasDerivAt (V a l) (dV a l t) t := by
  have e := ((deriv_R a hl ht).pow 2).mul (deriv_H a hl ht)
  apply e.congr_deriv
  simp only [Pi.pow_apply]
  unfold dV V
  field_simp [(R_pos a hl ht).ne', show l + t ≠ 0 by positivity]
  ring

private lemma init_profiles (a l : ℝ) : M a l 0 = 0 ∧ V a l 0 = 0 := by
  simp [M, V, R, H, base]

private lemma end_profiles (a : ℝ) {l : ℝ} (hl : 0 < l) : M a l 1 = meanCoeff a l ∧ V a l 1 =
    varianceCoeff a l := by
  constructor
  · rfl
  · by_cases e : a = 0
    · subst a; simp [V, H, M, R, base, varianceCoeff]
    · have r := R_pos a hl (show (0 : ℝ) ≤ 1 by norm_num)
      have r2 : (base l 1) ^ (2 * a) = R a l 1 ^ 2 := by
        rw [two_mul, Real.rpow_add (base_pos hl (by norm_num))]
        simp [R, pow_two]
      change R a l 1 ^ 2 * (M a l 1 / R a l 1 - l * 1 / (l + 1)) = _
      rw [varianceCoeff, ite_eq_right e, M, ite_eq_right e]
      change _ = l / a * ((base l 1) ^ (2 * a) * (1 - a / (1 + l)) - R a l 1)
      rw [r2, add_comm (1 : ℝ) l]
      field_simp [r.ne', show l + 1 ≠ 0 by positivity]
      ring

private lemma u_bounds {a l t : ℝ} (ha : a < 1) (hl : 0 < l) (ht : 0 ≤ t) : 0 < u a l t ∧ u a l t ≤
    1 := by
  have b1 : 1 ≤ base l t := by unfold base; linarith [div_nonneg ht hl.le]
  have rr : R a l t ≤ base l t := by simpa [R] using Real.rpow_le_rpow_of_exponent_le b1 ha.le
  unfold u; constructor
  · exact div_pos (mul_pos hl (R_pos a hl ht)) (by positivity)
  · apply (div_le_one (by positivity)).mpr
    rw [← base_mul hl t, mul_comm (base l t)]
    exact mul_le_mul_of_nonneg_left rr hl.le

private lemma variance_pos {a l : ℝ} (ha : a < 1) (hl : 0 < l) : 0 < varianceCoeff a l := by
  have pos (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : 0 < u a l t * (1 - u a l t) / R a l t ^ 2 := by
    have b1 : 1 < base l t := by unfold base; linarith [div_pos ht.1 hl]
    have rr : R a l t < base l t := by simpa [R] using Real.rpow_lt_rpow_of_exponent_lt b1 ha
    have p1 : u a l t < 1 := by
      apply (div_lt_one (by linarith [ht.1])).mpr
      rw [← base_mul hl t, mul_comm (base l t)]; exact mul_lt_mul_of_pos_left rr hl
    exact div_pos (mul_pos (u_bounds ha hl ht.1.le).1 (sub_pos.mpr p1)) (sq_pos_of_pos (R_pos a hl
      ht.1.le))
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (H a l) _ (show (0 : ℝ) < 1 by norm_num)
    (fun t ht ↦ (deriv_H a hl ht.1).continuousAt.continuousWithinAt) (fun t ht ↦
      deriv_H a hl ht.1.le)
  have H0 : H a l 0 = 0 := by simp [H, (init_profiles a l).1]
  have := pos c hc
  rw [h, H0] at this
  rw [← (end_profiles a hl).2]
  unfold V
  exact mul_pos (sq_pos_of_pos (R_pos a hl (by norm_num))) (by simpa using this)

private lemma endpoints {l : ℝ} (hl : 0 < l) :
    Tendsto (fun a ↦ meanCoeff a l) (𝓝[>] 0) (𝓝 (meanCoeff 0 l)) ∧
    Tendsto (fun a ↦ varianceCoeff a l) (𝓝[>] 0) (𝓝 (varianceCoeff 0 l)) := by
  let b := base l 1; have hb : 0 < b := base_pos hl (by norm_num)
  have der : HasDerivAt (fun a : ℝ ↦ b ^ a) (Real.log b) 0 := by
    simpa using HasDerivAt.const_rpow hb (hasDerivAt_id (0 : ℝ))
  have diff := der.tendsto_slope_zero_right.const_mul l
  have hm : Tendsto (fun a ↦ meanCoeff a l) (𝓝[>] 0) (𝓝 (meanCoeff 0 l)) := by
    simp only [meanCoeff, ite_true]
    apply diff.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ne : a ≠ 0 := (show 0 < a from ha).ne'
    simp [ne, b, base, div_eq_mul_inv, mul_assoc]
  have rlim : Tendsto (fun a : ℝ ↦ b ^ a) (𝓝[>] 0) (𝓝 1) := by
    simpa using der.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have vlim := (rlim.mul hm).sub ((rlim.pow 2).mul (tendsto_const_nhds (x := l / (l + 1))))
  refine ⟨hm, ?_⟩
  rw [show varianceCoeff 0 l = 1 * meanCoeff 0 l - 1 ^ 2 * (l / (l + 1)) by simp [varianceCoeff,
    meanCoeff]]
  apply vlim.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [← (end_profiles a hl).2, V, H, (end_profiles a hl).1]
  change b ^ a * _ - _ = (b ^ a) ^ 2 * (_ / (b ^ a) - _)
  field_simp [(Real.rpow_pos_of_pos hb a).ne']

private lemma smooth_rhs {a l : ℝ} (hl : 0 < l) :
    ContDiffOn ℝ 1 (u a l) (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 (dV a l) (Set.Icc 0 1) := by
  have localS (x : ℝ) (hx : 0 ≤ x) : ContDiffAt ℝ 1 (u a l) x ∧ ContDiffAt ℝ 1 (dV a l) x := by
    have db : ContDiffAt ℝ 1 (base l) x := (contDiffAt_const.add (contDiffAt_id.div_const l))
    have dr : ContDiffAt ℝ 1 (R a l) x := (Real.contDiffAt_rpow_const (n := 1) (p :=
      a) (.inl (base_pos hl hx).ne')).comp x db
    have dm : ContDiffAt ℝ 1 (M a l) x := by
      change ContDiffAt ℝ 1 (fun t ↦ M a l t) x
      by_cases e : a = 0
      · simp only [M, e, ite_true]
        exact contDiffAt_const.mul (db.log (base_pos hl hx).ne')
      · simp only [M, e, ite_false]
        exact contDiffAt_const.mul (dr.sub contDiffAt_const)
    have dd : ContDiffAt ℝ 1 (fun t : ℝ ↦ l + t) x := contDiffAt_const.add contDiffAt_id
    have hx' : l + x ≠ 0 := by positivity
    have du : ContDiffAt ℝ 1 (u a l) x := (contDiffAt_const.mul dr).div dd hx'
    have dh : ContDiffAt ℝ 1 (H a l) x :=
      (dm.div dr (R_pos a hl hx).ne').sub ((contDiffAt_const.mul contDiffAt_id).div dd hx')
    have dv : ContDiffAt ℝ 1 (V a l) x := (dr.pow 2).mul dh
    exact ⟨du, ((contDiffAt_const.div dd hx').mul dv).add (du.mul (contDiffAt_const.sub du))⟩
  exact ⟨fun x hx ↦ (localS x hx.1).1.contDiffWithinAt, fun x hx ↦
    (localS x hx.1).2.contDiffWithinAt⟩

private def grid (n k : ℕ) : ℝ := k / n

private def scaled (F : ℝ → ℝ) (n k : ℕ) := n * F (grid n k)

private lemma grid_in {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : grid n k ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), (div_le_one (by exact_mod_cast hn)).mpr
    (by exact_mod_cast hk)⟩
-- A mean-value point lies within one mesh width of the left endpoint. Lipschitz
-- continuity of the derivative gives a uniform O(1/n) defect after scaling by n.
private lemma local_error {F D : ℝ → ℝ} (df : ∀ t ∈ Set.Icc 0 1, HasDerivAt F (D t) t)
    (smooth : ContDiffOn ℝ 1 D (Set.Icc 0 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 0 < n → k < n →
    |scaled F n (k + 1) - scaled F n k - D (grid n k)| ≤ C / n := by
  obtain ⟨C, hC⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨C, C.coe_nonneg, fun n k hn hk ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let x := grid n k; let y := grid n (k + 1)
  have xy : y - x = 1 / n := by dsimp [x, y, grid]; push_cast; ring
  have pos : 0 < 1 / (n : ℝ) := by positivity
  have lt : x < y := by linarith
  have ix := grid_in hn hk.le; have iy := grid_in hn hk
  have sub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := fun _ hz ↦ ⟨ix.1.trans hz.1, hz.2.trans iy.2⟩
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope F D lt (fun t ht ↦
    (df t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ df t (sub ⟨ht.1.le, ht.2.le⟩))
  have lip := hC.dist_le_mul c (sub ⟨hc.1.le, hc.2.le⟩) x ix
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1.le)] at lip
  have eq : scaled F n (k + 1) - scaled F n k = D c := by
    change (n : ℝ) * F y - n * F x = _
    rw [e, xy]
    field_simp
  rw [eq]; calc |D c - D x| ≤ (C : ℝ) * (c - x) := lip
               _ ≤ C * (y - x) := mul_le_mul_of_nonneg_left (by linarith [hc.2]) C.coe_nonneg
               _ = _ := by rw [xy]; ring

private lemma accumulate {n : ℕ} {u : ℕ → ℝ} {A B : ℝ} (hn : 0 < n) (ha : 0 ≤ A) (hb : 0 ≤ B) (h0 :
    u 0 = 0)
    (step : ∀ k < n, u (k + 1) ≤ (1 + A / n) * u k + B / n) (k : ℕ) (hk : k ≤ n) : u k ≤
      B * Real.exp A := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let e := Real.exp (A / n); have e0 : 1 ≤ e := Real.one_le_exp (by positivity)
  have ind (j : ℕ) (hj : j ≤ n) : u j ≤ (j : ℝ) * (B / n) * e ^ j := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have prev := ih (by omega)
      have hh := mul_le_mul_of_nonneg_left prev (show 0 ≤ 1 + A / n by positivity)
      have hcoef : 1 + A / n ≤ e := by simpa [add_comm] using Real.add_one_le_exp (A / n)
      have h1 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (j : ℝ) * (B / n) * e ^ j by positivity)
      have ep : 1≤ e ^ (j + 1) := one_le_pow₀ e0
      have h2 := mul_le_mul_of_nonneg_left ep (show 0 ≤ B / n by positivity)
      push_cast; rw [pow_succ] at *; nlinarith [step j (by omega)]
  have kk : (k : ℝ) ≤ n := by exact_mod_cast hk
  have pw : e ^ k ≤ Real.exp A := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    calc
      (k : ℝ) * (A/n) ≤ n * (A/n) := by gcongr
      _ = A := by field_simp
  have part : (k : ℝ) * (B/n) ≤ B := by
    calc
      (k : ℝ) * (B/n) ≤ n * (B/n) := by gcongr
      _ = B := by field_simp
  exact (ind k hk).trans (mul_le_mul part pw (by positivity) hb)

private lemma coef_bounds {a l : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) {n : ℕ} (hn : 0 < n)
    (k : ℕ) :
    0 ≤ slope a l n k ∧ slope a l n k ≤ l⁻¹ / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg ha (by positivity), ?_⟩; unfold slope
  calc a / (l * n + k) ≤ 1 / (l * n + k) := by gcongr
       _ ≤ 1 / (l * n) := one_div_le_one_div_of_le (by positivity)
         (by linarith [Nat.cast_nonneg (α := ℝ) k])
       _ = _ := by ring

private def noise (p : ℝ) := p * (1 - p)

private lemma noise_abs {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq :
    q ∈ Set.Icc 0 1) : |noise p - noise q| ≤ |p - q| := by
  rw [show noise p - noise q = (p - q) * (1 - p - q) by unfold noise; ring, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

private lemma grid_prob (a : ℝ) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    prob a l n k (scaled (M a l) n k) = u a l (grid n k) := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have d : l * n + k = (n : ℝ) * (l + grid n k) := by unfold grid; field_simp
  unfold prob scaled u
  rw [d, show l * n + a * (n * M a l (grid n k)) = n * (l + a * M a l (grid n k)) by ring, mean_id]
  field_simp

private lemma grid_var (a : ℝ) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dV a l (grid n k) = 2 * slope a l n k * scaled (V a l) n k + noise (u a l (grid n k)) := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have d : l * n + k = (n : ℝ) * (l + grid n k) := by unfold grid; field_simp
  unfold dV slope scaled noise; rw [d]; field_simp

private lemma variance_bound {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs :
    Rule a l P) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    varK (P n k) ≤ (n : ℝ) * Real.exp (2 * l⁻¹) := by
  apply accumulate (u := fun k ↦ varK (P n k)) hn (by positivity) (Nat.cast_nonneg _) _ _ k hk
  · simp [varK, mu, avg_zero]
  · intro j hj
    rw [(moment_step ha ha' hl hs hn hj).2]
    have cb := (coef_bounds ha ha' hl hn j).2
    have up := p_bounds ha ha' hl hn (mu_bounds (P n j)).1 (mu_bounds _).2
    have hv := var_nonneg (P n j)
    rw [div_self (by exact_mod_cast hn.ne' : (n : ℝ)≠0)]
    rw [show 2 * l⁻¹ / (n : ℝ) = 2 * (l⁻¹ / n) by ring]
    apply add_le_add (mul_le_mul_of_nonneg_right (by linarith) hv)
    nlinarith [up.2, sq_nonneg (prob a l n j (mu (P n j)))]

private lemma moment_errors {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs :
    Rule a l P) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n k : ℕ, 0 < n → k ≤ n →
      |mu (P n k) - scaled (M a l) n k| ≤ A ∧ |varK (P n k) - scaled (V a l) n k| ≤ B := by
  obtain ⟨C, hC, ld⟩ := local_error (fun t ht ↦ deriv_M a hl ht.1) (smooth_rhs (a := a) hl).1
  obtain ⟨D, hD, ld'⟩ := local_error (fun t ht ↦ deriv_V a hl ht.1) (smooth_rhs (a := a) hl).2
  let A := C * Real.exp l⁻¹
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have mean (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) : |mu (P n k) - scaled (M a l) n k| ≤ A := by
    apply accumulate (u := fun k ↦ |mu (P n k) - scaled (M a l) n k|) hn (by positivity) hC _ _ k hk
    · simp [mu, avg_zero, scaled, grid, (init_profiles a l).1]
    · intro j hj; let d := mu (P n j) - scaled (M a l) n j
      have eq := (moment_step ha ha' hl hs hn hj).1
      have pp := affine a l n j (mu (P n j)) (scaled (M a l) n j)
      rw [grid_prob a hl hn] at pp
      have cb := coef_bounds ha ha' hl hn j
      have ident : mu (P n (j + 1)) - scaled (M a l) n (j + 1) =
          (1 + slope a l n j) * d -
            (scaled (M a l) n (j + 1) - scaled (M a l) n j - u a l (grid n j)) := by
        rw [eq, pp]
        dsimp [d]
        ring
      rw [ident]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_of_nonneg (by linarith [cb.1] : 0 ≤ 1 + slope a l n j)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (by linarith [cb.2]) (abs_nonneg d)) (ld n j hn hj)
  refine ⟨A, (D + l⁻¹ * A) * Real.exp (2 * l⁻¹), hA, by positivity, fun n k hn hk ↦
    ⟨mean n k hn hk, ?_⟩⟩
  apply accumulate (u := fun k ↦ |varK (P n k) - scaled (V a l) n k|) hn (by positivity) (show 0 ≤
    D + l⁻¹ * A by positivity) _ _ k hk
  · simp [varK, mu, avg_zero, scaled, grid, (init_profiles a l).2]
  · intro j hj
    let b := slope a l n j
    let p := prob a l n j (mu (P n j))
    let q := u a l (grid n j)
    have cb := coef_bounds ha ha' hl hn j
    have pp : p - q = b * (mu (P n j) - scaled (M a l) n j) := by
      dsimp [p, q, b]
      rw [affine a l n j (mu (P n j)) (scaled (M a l) n j), grid_prob a hl hn]
      ring
    have hp := p_bounds ha ha' hl hn (mu_bounds (P n j)).1 (mu_bounds _).2
    have hq := u_bounds (a := a) ha' hl (grid_in hn hj.le).1
    have er : |noise p - noise q| ≤ l⁻¹ * A / n := calc
      _ ≤ |p - q| := noise_abs hp ⟨hq.1.le, hq.2⟩
      _ = b * |mu (P n j) - scaled (M a l) n j| := by rw [pp, abs_mul, abs_of_nonneg cb.1]
      _ ≤ (l⁻¹ / n) * A := mul_le_mul cb.2 (mean n j hn hj.le) (abs_nonneg _) (by positivity)
      _ = _ := by ring
    let d := varK (P n j) - scaled (V a l) n j
    let e := scaled (V a l) n (j + 1) - scaled (V a l) n j - dV a l (grid n j)
    have ident : varK (P n (j + 1)) - scaled (V a l) n (j + 1) =
      (1 + 2 * b) * d + (noise p - noise q) - e := by
      rw [(moment_step ha ha' hl hs hn hj).2]
      dsimp [d, e, p, q, b, noise]
      rw [grid_var a hl hn]
      unfold noise
      ring
    rw [ident]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le ((1 + 2 * b) * d) (noise p - noise q)) |e|).trans
    rw [abs_mul, abs_of_nonneg (by dsimp [b]; linarith [cb.1] : 0 ≤ 1 + 2 * b)]
    have first : (1 + 2 * b) * |d| ≤ (1 + 2 * l⁻¹ / n) * |d| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      dsimp [b]
      rw [show 2 * l⁻¹ / (n : ℝ) = 2 * (l⁻¹ / n) by ring]
      linarith [cb.2]
    have last := add_le_add (add_le_add first er) (ld' n j hn hj)
    convert last using 1; dsimp [e, d]; ring

/-! ### Characteristic functions of the centered count -/

private def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private def bell (v t : ℝ) : ℂ := Complex.exp (-(v * t ^ 2 / 2 : ℝ) : ℝ)

private def phi {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (t : ℝ) := avg ν (fun x ↦
    phase (t * (x - mu ν)))

private lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by simp [phase, add_mul,
    Complex.exp_add]

private lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private lemma bell_norm {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : ‖bell v t‖ ≤ 1 := by
  change ‖Complex.exp ((-(v * t ^ 2 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private def quad (x : ℝ) : ℂ := 1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2

private lemma phase_quad {x : ℝ} (hx : |x| ≤ 1) : ‖phase x - quad x‖ ≤ |x| ^ 3 := by
  let z := (x : ℂ) * Complex.I
  have nz : ‖z‖ = |x| := by simp [z, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := z) (by simpa [nz] using hx) (n := 3) (by decide)
  have eq : (∑ j ∈ range 3, z ^ j / (j.factorial : ℂ)) = quad x := by
    norm_num [sum_range_succ, z, quad, mul_pow, Complex.I_sq]
    ring
  rw [eq, nz] at h
  change ‖Complex.exp z - quad x‖ ≤ _
  apply h.trans
  norm_num
  nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 3]

private def bern (p z : ℝ) : ℂ := (p : ℂ) * phase (z * (1 - p)) + (1 - (p : ℂ)) * phase (-z * p)

private lemma bern_quad {p z : ℝ} (hp : p ∈ Set.Icc 0 1) (hz : |z| ≤ 1) :
    ‖bern p z - (1 - ((noise p * z ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |z| ^ 3 := by
  let x := z * (1 - p); let y := -z * p
  have xz : |x| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
    nlinarith [mul_nonneg (abs_nonneg z) hp.1]
  have yz : |y| ≤ |z| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hp.2
  have eq : bern p z - (1 - ((noise p * z ^ 2 / 2 : ℝ) : ℂ)) =
      (p : ℂ) * (phase x - quad x) + (1 - (p : ℂ)) * (phase y - quad y) := by
    dsimp [bern, x, y, quad, noise]
    push_cast
    ring
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hp.2)]
  have h1 := (phase_quad (xz.trans hz)).trans (pow_le_pow_left₀ (abs_nonneg _) xz 3)
  have h2 := (phase_quad (yz.trans hz)).trans (pow_le_pow_left₀ (abs_nonneg _) yz 3)
  linarith [mul_le_mul_of_nonneg_left h1 hp.1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp.2)]

private lemma bell_quad {v z : ℝ} (hv : v ∈ Set.Icc 0 1) (hz : |z| ≤ 1) :
    ‖bell v z - (1 - ((v * z ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |z| ^ 3 := by
  let c := v * z ^ 2 / 2
  have c0 : 0 ≤ c := div_nonneg (mul_nonneg hv.1 (sq_nonneg _)) (by norm_num)
  have cz : c ≤ |z| ^ 2 := by
    dsimp [c]
    rw [sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hv.2 (sq_nonneg z)]
  have nz : ‖(-(c : ℂ))‖ = c := by simp [Real.norm_eq_abs, abs_of_nonneg c0]
  have bound : ‖(-(c : ℂ))‖ ≤ 1 := nz.trans_le (cz.trans (pow_le_one₀ (abs_nonneg _) hz))
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -(c : ℂ)) bound
  have eq : bell v z - (1 - (c : ℂ)) = Complex.exp (-(c : ℂ)) - 1 - (-(c : ℂ)) := by
    change Complex.exp (↑(-c : ℝ)) - _ = _
    rw [Complex.ofReal_neg]
    ring
  rw [eq]; rw [nz] at h; apply h.trans
  calc c ^ 2 ≤ (|z| ^ 2) ^ 2 := pow_le_pow_left₀ c0 cz 2
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hz (pow_nonneg (abs_nonneg z) 3)]

private lemma bern_bell {v p z : ℝ} (hp : p ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (hz : |z| ≤ 1) :
    ‖bern p z - bell v z‖ ≤ 2 * |z| ^ 3 + z ^ 2 / 2 * |noise p - v| := by
  let F (r : ℝ) : ℂ := 1 - ((r * z ^ 2 / 2 : ℝ) : ℂ)
  have diff : ‖F (noise p) - F v‖ = z ^ 2 / 2 * |noise p - v| := by
    have eq : F (noise p) - F v = ((-(z ^ 2 / 2) * (noise p - v) : ℝ) : ℂ) := by
      dsimp [F]
      push_cast
      ring
    rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity :
      0 ≤ z ^ 2 / 2)]
  have h1 := dist_triangle (bern p z) (F (noise p)) (F v)
  have h2 := dist_triangle (bern p z) (F v) (bell v z)
  simp only [dist_eq_norm] at h1 h2
  have h3 := bell_quad (z := z) hv hz; rw [norm_sub_rev] at h3
  change ‖F v - bell v z‖ ≤ _ at h3
  have h4 : ‖bern p z - F (noise p)‖ ≤ _ := bern_quad hp hz
  linarith

private lemma av_norm {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f : ℝ → ℂ) :
    ‖avg ν f‖ ≤ avg ν (fun x ↦ ‖f x‖) := by
  unfold avg
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro π _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  rfl

private lemma av_mono {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) {f g : ℝ → ℝ} (h :
    ∀ x ∈ Set.Icc (0 : ℝ) k, f x ≤ g x) : avg ν f ≤ avg ν g :=
  sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_left (h _ (bc_bounds π)) measureReal_nonneg

private lemma av_subC {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f g : ℝ → ℂ) :
    avg ν f - avg ν g = avg ν (fun x ↦ f x - g x) := by simp [avg, smul_sub, sum_sub_distrib]

private lemma av_mulC {k : ℕ} (ν : ProbabilityMeasure (SamplePartition k)) (f : ℝ → ℂ) (c : ℂ) :
    avg ν f * c = avg ν (fun x ↦ f x * c) := by simp [avg, sum_mul, mul_assoc]

-- Freeze only the innovation variance, not the innovation law. Split its error into the
-- third-order Bernoulli remainder and the variation of the conditional variance.
private lemma char_step {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs :
    Rule a l P)
    {n k : ℕ} (hn : 0 < n) (hk : k < n) (z : ℝ) (hz : |z| ≤ 1) :
    let ν := P n k
    let ν' := P n (k + 1)
    let b := slope a l n k
    let Z := (1 + b) * z
    ‖phi ν' z - bell (varK ν') z‖ ≤ ‖phi ν Z - bell (varK ν) Z‖ +
      2 * |z| ^ 3 + z ^ 2 / 2 * (b * Real.sqrt (varK ν) + b ^ 2 * varK ν) := by
  intro ν ν' b Z; let U := mu ν; let W := varK ν; let p := prob a l n k; let q := p U
  let v := noise q - b ^ 2 * W
  have b0 : 0 ≤ b := (coef_bounds ha ha' hl hn k).1
  have hp x (hx : x ∈ Set.Icc 0 (k : ℝ)) : p x ∈ Set.Icc 0 1 := p_bounds ha ha' hl hn hx.1 hx.2
  have hq := hp U (mu_bounds ν)
  have idp (x : ℝ) : p x = q + b * (x - U) := affine ..
  have ev : avg ν (fun x ↦ noise (p x)) = v := by
    calc
      _ = avg ν (fun x ↦ (noise q + b*(1-2*q)*(x-U)) - b ^ 2*(x-U) ^ 2) := by
        congr 1; funext x; rw [idp]; unfold noise; ring
      _ = _ := by rw [avsub, avadd, avscale, avscale, avg_const, centered]; simp [v, W, varK, U]
  have hv : v ∈ Set.Icc 0 1 := by
    constructor
    · rw [← ev]
      exact avnonneg _ (fun x hx ↦ mul_nonneg (hp x hx).1 (sub_nonneg.mpr (hp x hx).2))
    · dsimp [v, noise]
      nlinarith [hq.2, mul_nonneg (sq_nonneg b) (var_nonneg ν), sq_nonneg q]
  have mstep := moment_step ha ha' hl hs hn hk
  have m1 : mu ν' = U + q := mstep.1
  have v1 : varK ν' = (1 + b) ^ 2 * W + v := by
    rw [mstep.2]
    change (1 + 2 * b) * W + q * (1 - q) = _
    unfold v noise
    ring
  let e (x : ℝ) := phase (Z * (x - U))
  have next : phi ν' z = avg ν (fun x ↦ e x * bern (p x) z) := by
    unfold phi; rw [average_step ha ha' hl hs hn hk, m1]; congr 1; funext x
    change (p x : ℂ) * phase (z * (x + 1 - (U + q))) + ↑(1 - p x) * phase (z * (x - (U + q))) = _
    have s1 : z * (x + 1 - (U + q)) = Z * (x - U) + z * (1 - p x) := by
      rw [idp]
      unfold Z
      ring
    have s0 : z * (x - (U + q)) = Z * (x - U) + -z * p x := by
      rw [idp]
      unfold Z
      ring
    rw [s1, s0, phase_add, phase_add]; unfold e bern; push_cast; ring
  have noise_err (x : ℝ) (hx : x ∈ Set.Icc 0 (k : ℝ)) :
      |noise (p x) - v| ≤ b * |x - U| + b ^ 2 * W := by
    rw [show noise (p x) - v = (noise (p x) - noise q) + b ^ 2 * W by dsimp [v]; ring]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg b) (var_nonneg ν))]
    apply add_le_add_left
    calc _ ≤ |p x - q| := noise_abs (hp _ hx) hq
         _ = _ := by rw [idp, add_sub_cancel_left, abs_mul, abs_of_nonneg b0]
  have est : ‖phi ν' z - phi ν Z * bell v z‖ ≤
      2 * |z| ^ 3 + z ^ 2 / 2 * (b * Real.sqrt W + b ^ 2 * W) := by
    rw [next]
    change ‖avg ν _ - avg ν e * bell v z‖ ≤ _
    rw [av_mulC, av_subC]
    apply (av_norm ..).trans
    calc _ ≤ avg ν (fun x ↦ 2 * |z| ^ 3 + (z ^ 2 / 2) * (b * |x - U| + b ^ 2 * W)) :=
           av_mono _ (fun x hx ↦ by
           rw [← mul_sub, norm_mul, show ‖e x‖ = 1 from phase_norm _, one_mul]
           exact (bern_bell (hp _ hx) hv hz).trans (add_le_add_right
             (mul_le_mul_of_nonneg_left (noise_err x hx) (by positivity)) _))
         _ ≤ _ := by
           rw [avadd, avg_const, avscale, avadd, avscale, avg_const]
           gcongr
           exact abs_moment _
  have product : bell (varK ν') z = bell W Z * bell v z := by
    rw [v1]
    unfold bell
    rw [← Complex.exp_add]
    congr 1
    dsimp [Z]
    push_cast
    ring
  have tri := dist_triangle (phi ν' z) (phi ν Z * bell v z) (bell (varK ν') z)
  simp only [dist_eq_norm] at tri; rw [product, ← sub_mul, norm_mul] at tri
  have le := mul_le_of_le_one_right (norm_nonneg (phi ν Z - bell W Z)) (bell_norm hv.1 z)
  rw [product]
  change _ ≤ ‖phi ν Z - bell W Z‖ + 2 * |z| ^ 3 + z ^ 2 / 2 * (b * Real.sqrt W + b ^ 2 * W)
  linarith

-- Work backwards in frequency. A step takes z to (1+b)z, where b ≤ 1/(λn).
-- All frequencies needed for a fixed final argument are bounded by B/√n.
private lemma char_row {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs :
    Rule a l P) (t : ℝ) :
    Tendsto (fun n ↦ ‖phi (P n n) (t / Real.sqrt n) - bell (varK (P n n)) (t / Real.sqrt n)‖) atTop
      (𝓝 0) := by
  let L := l⁻¹
  let G := Real.exp (2 * L)
  let B := |t| * Real.exp L
  let C := L * Real.sqrt G + L ^ 2 * G
  let K := 2 * B ^ 3 + B ^ 2 / 2 * C
  have l0 : 0 ≤ L := by dsimp [L]; positivity
  have g0 : 0 ≤ G := (Real.exp_pos _).le
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have large : ∀ᶠ n : ℕ in atTop,
    B ≤ Real.sqrt n := (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
  filter_upwards [large, eventually_gt_atTop 0] with n big hn
  let s : ℝ := Real.sqrt n; have nn : 0 < (n : ℝ) := by exact_mod_cast hn
  have sp : 0 < s := Real.sqrt_pos.mpr nn
  have ss : s ^ 2 = (n : ℝ) := Real.sq_sqrt nn.le
  have s1 : 1 ≤ s := by dsimp [s]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have eqn (k : ℕ) : (k : ℝ) * (-L / n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr l0) nn.le)
  have cl (k : ℕ) (hk : k ≤ n) (z : ℝ) (hz : |z| ≤ B / s * Real.exp (k * (-L / n))) :
      ‖phi (P n k) z - bell (varK (P n k)) z‖ ≤ (k : ℝ) * (K / (n * s)) := by
    induction k generalizing z with
    | zero => simp [phi, mu, varK, avg_zero, bell, phase]
    | succ k ih =>
      let b := slope a l n k; let W := varK (P n k)
      have cb : 0 ≤ b ∧ b ≤ L / n := coef_bounds ha ha' hl hn k
      have zmax : |z| ≤ B / s := hz.trans (mul_le_of_le_one_right
        (by positivity) (Real.exp_le_one_iff.mpr (eqn _)))
      have hprev : |(1 + b) * z| ≤ B / s * Real.exp (k * (-L / n)) := by
        rw [abs_mul, abs_of_nonneg (by linarith [cb.1] : 0 ≤ 1 + b)]
        have ecoef : 1 + b ≤ Real.exp (L/n) := by
          calc
            1 + b ≤ 1 + L/n := by linarith [cb.2]
            _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (L/n)
        apply (mul_le_mul (ecoef) hz (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
      have cmp := char_step ha ha' hl hs hn hk z (zmax.trans ((div_le_one sp).mpr big))
      have W0 : 0 ≤ W := var_nonneg _
      have wle : W ≤ n * G := variance_bound ha ha' hl hs hn (by omega)
      have wroot := Real.sqrt_le_sqrt wle; rw [Real.sqrt_mul nn.le] at wroot
      have e1 : b * Real.sqrt W ≤ L * Real.sqrt G / s := by
        apply (mul_le_mul cb.2 wroot (Real.sqrt_nonneg _) (by positivity)).trans_eq
        change L / n * (s * Real.sqrt G) = _; rw [← ss]; field_simp
      have e2 : b ^ 2 * W ≤ L ^ 2 * G / s := by
        apply (mul_le_mul (pow_le_pow_left₀ cb.1 cb.2 2) wle W0 (by positivity)).trans
        rw [show (L / n) ^ 2 * (n * G) = L ^ 2 * G / n by field_simp]
        apply div_le_div_of_nonneg_left (by positivity) sp; rw [← ss]; nlinarith
      have et : b * Real.sqrt W + b ^ 2 * W ≤ C / s := by
        unfold C
        rw [add_div]
        exact add_le_add e1 e2
      have z2 : z ^ 2 ≤ (B / s) ^ 2 := by rw [← sq_abs]; gcongr
      have e3 := mul_le_mul (show z ^ 2 / 2 ≤ (B / s) ^ 2 / 2 by linarith) et (add_nonneg
        (mul_nonneg cb.1 (Real.sqrt_nonneg _)) (mul_nonneg (sq_nonneg _) W0)) (by positivity)
      have ih' := ih (by omega) ((1 + b) * z) hprev
      change ‖_ - _‖ ≤ ‖phi (P n k) ((1 + b) * z) - bell W ((1 + b) * z)‖ +
        2 * |z| ^ 3 + z ^ 2 / 2 * (b * Real.sqrt W + b ^ 2 * W) at cmp
      have err : 2 * (B / s) ^ 3 + (B / s) ^ 2 / 2 * (C / s) = K / (n * s) := by
        unfold K
        rw [← ss]
        ring
      have z3 := pow_le_pow_left₀ (abs_nonneg _) zmax 3
      push_cast; linarith
  have term : |t / s| ≤ B / s * Real.exp ((n : ℝ) * (-L / n)) := by
    rw [show (n : ℝ) * (-L / n) = -L by field_simp, Real.exp_neg]
    unfold B
    rw [abs_div, abs_of_pos sp]
    field_simp
    exact le_rfl
  have last := cl n le_rfl (t / s) term
  apply last.trans_eq
  change (n : ℝ) * (K / (n * s)) = K / s
  field_simp

private lemma weak_law {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs : Rule a l P)
    {A : ℝ} (hm : ∀ n : ℕ, 0 < n → |mu (P n n) - n * meanCoeff a l| ≤ A) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n n : Measure (SamplePartition n))
      {π | ε ≤ |blockCount π / n - meanCoeff a l|}) atTop (𝓝 0) := by
  let G := Real.exp (2 * l⁻¹)
  have lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((4*G/ε ^ 2)/n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ ↦ zero_le)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * A / ε)
  filter_upwards [big, eventually_gt_atTop 0] with n big hn
  have nn : 0 < (n : ℝ) := by exact_mod_cast hn
  let ν := (P n n : Measure (SamplePartition n))
  have eq : (∫ π, blockCount π ∂ν) = mu (P n n) := (avg_integral (P n n) id).symm
  have sub : {π : SamplePartition n | ε ≤ |blockCount π / n - meanCoeff a l|} ⊆
    {π | ε * n / 2 ≤ |blockCount π - ∫ σ, blockCount σ ∂ν|} := by
    intro π h; change _ ≤ _; rw [eq]; change ε ≤ _ at h
    rw [show blockCount π / n - meanCoeff a l =
      (blockCount π - n * meanCoeff a l) / n by field_simp, abs_div, abs_of_pos nn,
      le_div_iff₀ nn] at h
    have tri := abs_add_le (blockCount π - mu (P n n)) (mu (P n n) - n * meanCoeff a l)
    rw [sub_add_sub_cancel] at tri; linarith [hm n hn, (div_le_iff₀ he).mp big]
  apply (measure_mono sub).trans
  have mem : MemLp (blockCount (m := n)) 2 ν :=
    memLp_of_bounded (ae_of_all _ bc_bounds) Measurable.of_discrete.aestronglyMeasurable 2
  apply (meas_ge_le_variance_div_sq mem (show 0 < ε * n / 2 by positivity)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [var_eq]
  apply (div_le_div_of_nonneg_right (variance_bound ha ha' hl hs hn le_rfl) (sq_nonneg _)).trans_eq
  change (n : ℝ) * G / (ε * n / 2) ^ 2 = _; field_simp; ring

private lemma bell_limit {v q : ℝ} {V : ℕ → ℝ} (h : Tendsto (fun n : ℕ ↦ V n / n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ bell (V n) (q / Real.sqrt n)) atTop (𝓝 (bell v q)) := by
  let F (r : ℝ) := bell r q
  have cf : Continuous F := by dsimp [F, bell]; fun_prop
  apply (cf.continuousAt.tendsto.comp h).congr'
  apply Eventually.of_forall; intro n; change Complex.exp _ = Complex.exp _
  apply congrArg Complex.exp; apply congrArg Complex.ofReal
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private lemma bell_std {v : ℝ} (hv : 0 < v) (t : ℝ) : bell v (t / Real.sqrt v) =
    charFun (gaussianReal 0 1) t := by
  rw [charFun_gaussianReal]; unfold bell
  have e : v * (t / Real.sqrt v) ^ 2 / 2 = t ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hv.le]
    field_simp
  rw [e]; congr 1; push_cast; norm_num

private lemma char_scaled {n : ℕ} (ν : ProbabilityMeasure (SamplePartition n)) (m v t : ℝ) :
    charFun (Measure.map (fun π ↦ (blockCount π - n * m) / Real.sqrt (n * v)) (ν :
      Measure (SamplePartition n))) t =
      phase ((t / Real.sqrt v) * ((mu ν - n * m) / Real.sqrt n)) * phi ν ((t / Real.sqrt v) /
        Real.sqrt n) := by
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable]
  · unfold phi
    rw [avg_integral, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro π
    dsimp only
    rw [← phase_add]
    unfold phase
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    push_cast
    congr 1
    ring
  · exact (by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (↑t * ↑x * Complex.I))).aestronglyMeasurable

private lemma clt {a l : ℝ} {P : Row} (ha : 0 ≤ a) (ha' : a < 1) (hl : 0 < l) (hs : Rule a l P)
    {A B : ℝ} (hm : ∀ n : ℕ, 0 < n → |mu (P n n) - n * meanCoeff a l| ≤ A)
    (hv : ∀ n : ℕ, 0 < n → |varK (P n n) - n * varianceCoeff a l| ≤ B) :
    TendstoInDistribution (fun n (π : SamplePartition n) ↦
      (blockCount π - n * meanCoeff a l) / Real.sqrt (n * varianceCoeff a l)) atTop (id : ℝ →
      ℝ) (fun n ↦ (P n n : Measure _)) (gaussianReal 0 1) := by
  let m := meanCoeff a l; let v := varianceCoeff a l; let s := Real.sqrt v
  have vp : 0 < v := variance_pos ha' hl; have sp : 0 < s := Real.sqrt_pos.mpr vp
  have muerr : Tendsto (fun n : ℕ ↦ (mu (P n n) - n * m) / Real.sqrt n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hm n hn) (Real.sqrt_nonneg _)
  have vlim : Tendsto (fun n : ℕ ↦ varK (P n n) / n) atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat B) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with n hn; have nn : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [show varK (P n n) / n - v = (varK (P n n) - n * v) / n by field_simp, Real.norm_eq_abs,
      abs_div, abs_of_pos nn]
    exact div_le_div_of_nonneg_right (hv n hn) nn.le
  apply (tendstoInDistribution_iff_tendsto_charFun (fun _ ↦
    Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable).mpr
  intro t; let q := t / s
  have gv := bell_limit (q := q) vlim
  have ph := gv.congr_dist (by simpa only [dist_eq_norm,
    norm_sub_rev] using char_row ha ha' hl hs q)
  have cont : Continuous phase := by unfold phase; fun_prop
  have off : Tendsto (fun n : ℕ ↦ phase (q * ((mu (P n n) - n * m) / Real.sqrt n))) atTop (𝓝 1) :=
    by
    have eq : phase (q * 0) = 1 := by simp [phase]
    rw [← eq]; exact cont.continuousAt.tendsto.comp (muerr.const_mul q)
  have target := bell_std vp t
  rw [Measure.map_id, ← target]
  change Tendsto (fun n : ℕ ↦ charFun (Measure.map (fun π : SamplePartition n ↦
    (blockCount π - n * m) / Real.sqrt (n * v)) (P n n :
    Measure (SamplePartition n))) t) atTop (𝓝 (bell v q))
  simp_rw [char_scaled]; simpa only [one_mul] using off.mul ph

-- The proof uses the finite seating recursion directly; the docstring below stays as in the
-- wanted declaration.
/-- **Central limit theorem for Ewens–Pitman blocks with linearly growing concentration.**
Let `0 ≤ α < 1` and `λ > 0`. For each positive sample size `n`, `P n m` is the law of the
partition after `m ≤ n` elements, with concentration `θ = λ n` fixed throughout that sample.
Partitions use `Fin m`, relabeling `{1, …, m}`, with the full discrete measurable space.
The seating rule is specified by `hstep`: if `π'` restricts to `π` on the first `m` elements,
then `P n (m + 1) {π'} = P n m {π}` times the seating probability. A singleton block containing
the last element has probability `(λ n + α k) / (λ n + m)`; otherwise, joining an old block of
size `r` has probability `(r - α) / (λ n + m)`. Here `k` is the number of blocks of `π`, and
`r` is the size of the last element's block in `π'` minus one. Restriction is expressed by
preservation of the relation of belonging to the same block. At `m = 0`, the probability law
is necessarily concentrated on the unique empty partition, and the first element starts a
block with probability one. No relation between different rows `n` of the family is assumed.

Write `K_n = blockCount` under `P n n`, and set `b = 1 + 1 / λ`. The coefficients are
`m = meanCoeff α λ = (λ / α) (b^α - 1)` and
`s² = varianceCoeff α λ = (λ / α) (b^(2α) (1 - α / (1 + λ)) - b^α)` for `α > 0`;
at `α = 0` they are `λ log b` and `λ log b - λ / (λ + 1)`. Powers here are real powers.
As `n → ∞`, the following hold:

1. `E[K_n] = n m + O(1)`, with an eventually bounded absolute remainder;
2. `Var(K_n) = n s² + O(1)`, with an eventually bounded absolute remainder;
3. `K_n / n → m` in probability: for every `ε > 0`, `P(|K_n / n - m| ≥ ε) → 0`;
4. `(K_n - n m) / sqrt(n s²)` converges weakly to the standard normal law;
5. `meanCoeff a λ → meanCoeff 0 λ` as `a → 0+`;
6. `varianceCoeff a λ → varianceCoeff 0 λ` as `a → 0+`.

The finite partition spaces ensure that the block counts have finite second moments.
At `n = 0`, the empty partition gives `K_0 = 0`; Lean's convention `x / 0 = 0` fixes the
normalized variables at that one index and does not affect the limits.

Source: Claudia Contardi, Emanuele Dolera and Stefano Favaro, "Laws of large numbers and
central limit theorem for Ewens-Pitman model", Electron. J. Probab. 30 (2025), 1–51,
https://doi.org/10.1214/25-EJP1457. Numbering follows arXiv:2412.11493 (2024), Theorem 1.2
and Propositions 2.1–2.3, https://doi.org/10.48550/arXiv.2412.11493. -/
public theorem tendsto_blockCount_linear_concentration
    (α lam : ℝ) (hα_nonneg : 0 ≤ α) (hα_lt_one : α < 1) (hlam : 0 < lam)
    (P : (n m : ℕ) → ProbabilityMeasure (SamplePartition m))
    (hstep : ∀ n m : ℕ, 0 < n → m < n →
      ∀ (π : SamplePartition m) (π' : SamplePartition (m + 1)),
        (∀ i j : Fin m, i ∈ π.part j ↔
          Fin.castSucc i ∈ π'.part (Fin.castSucc j)) →
        (P n (m + 1) : Measure (SamplePartition (m + 1))) {π'} =
          (P n m : Measure (SamplePartition m)) {π} *
            ENNReal.ofReal
              (if (π'.part (Fin.last m)).card = 1 then
                (lam * (n : ℝ) + α * blockCount π) / (lam * (n : ℝ) + (m : ℝ))
              else
                (((π'.part (Fin.last m)).card : ℝ) - 1 - α) /
                  (lam * (n : ℝ) + (m : ℝ)))) :
    let m := meanCoeff α lam
    let s₂ := varianceCoeff α lam
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |(∫ π, blockCount π ∂(P n n : Measure (SamplePartition n))) - (n : ℝ) * m| ≤ C) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |variance blockCount (P n n : Measure (SamplePartition n)) - (n : ℝ) * s₂| ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => (P n n : Measure (SamplePartition n))
        {π | ε ≤ |blockCount π / (n : ℝ) - m|}) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun (n : ℕ) (π : SamplePartition n) =>
        (blockCount π - (n : ℝ) * m) / Real.sqrt ((n : ℝ) * s₂))
      atTop (id : ℝ → ℝ)
      (fun n : ℕ => (P n n : Measure (SamplePartition n))) (gaussianReal 0 1) ∧
    Tendsto (fun a : ℝ => meanCoeff a lam) (𝓝[>] 0) (𝓝 (meanCoeff 0 lam)) ∧
    Tendsto (fun a : ℝ => varianceCoeff a lam) (𝓝[>] 0) (𝓝 (varianceCoeff 0 lam)) := by
  let hs : Rule α lam P := hstep
  obtain ⟨A, B, hA, hB, h⟩ := moment_errors hα_nonneg hα_lt_one hlam hs
  have mh (n : ℕ) (hn : 0 < n) : |mu (P n n) - n * meanCoeff α lam| ≤ A := by
    simpa only [scaled, grid, div_self (by exact_mod_cast hn.ne' :
      (n : ℝ) ≠ 0), (end_profiles α hlam).1] using (h n n hn le_rfl).1
  have vh (n : ℕ) (hn : 0 < n) : |varK (P n n) - n * varianceCoeff α lam| ≤ B := by
    simpa only [scaled, grid, div_self (by exact_mod_cast hn.ne' :
      (n : ℝ) ≠ 0), (end_profiles α hlam).2] using (h n n hn le_rfl).2
  refine ⟨⟨A, hA, ?_⟩, ⟨B, hB, ?_⟩, fun _ he ↦ weak_law hα_nonneg hα_lt_one hlam hs mh he,
    clt hα_nonneg hα_lt_one hlam hs mh vh, endpoints hlam⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [mu, avg_integral, id_eq] using mh n hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [var_eq] using vh n hn

end
end WantedExt.Biology.EwensPitmanLinearConcentrationWanted
