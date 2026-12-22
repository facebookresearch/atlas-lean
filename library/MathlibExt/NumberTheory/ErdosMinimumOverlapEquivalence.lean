/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapConstant
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous and discrete minimum overlaps

A balanced partition gives two complementary grid functions. At a fractional translation their
overlap interpolates between the two adjacent discrete overlaps. Conversely, approximate an
admissible function in the integral norm and round its grid samples one at a time. A fourth-degree
potential controls the errors at all translations and the imbalance of the two resulting sets.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

/-- **The proposition that $M(N)/N$ tends to $C_{1b}$.** For a natural number $N$ let $M(N)$ be
the Erdős minimum overlap function: the least, over all pairs of disjoint finite sets
$A, B \subseteq \mathbb{Z}$ with $A \cup B = \{1, \dots, 2N\}$ and $|A| = |B|$, of the largest
number of pairs $(a, b) \in A \times B$ with a given difference $a - b$. This is the proposition
that $M(N)/N$ tends to the continuous Erdős minimum-overlap constant $C_{1b}$ as $N \to \infty$.

Source: Haugland 2016; Optimization Problems, Constant 1b. -/
def continuousDiscreteEquivalence : Prop :=
  Filter.Tendsto MinOverlapQuotient Filter.atTop (nhds C₁ᵦ)

/-- **The proposition that $C_{1b}$ is the largest asymptotic overlap constant.** Call a real
number $c$ a universal asymptotic lower bound when for every $\varepsilon > 0$ there is a
positive integer $N_0$ such that for every $N \ge N_0$ and all disjoint finite sets
$A, B \subseteq \mathbb{Z}$ with $A \cup B = \{1, \dots, 2N\}$ and $|A| = |B|$, some integer $x$
satisfies $(c - \varepsilon) N \le \#\{(a, b) \in A \times B : a - b = x\}$. This is the
proposition that the continuous Erdős minimum-overlap constant $C_{1b}$ is a universal asymptotic
lower bound and that every universal asymptotic lower bound $c$ satisfies $c \le C_{1b}$.

Source: Haugland 2016; Optimization Problems, Constant 1b. -/
def continuousDiscreteAsymptoticCharacterization : Prop :=
  IsGreatest {c : ℝ | DiscreteUniversalLowerBound c} C₁ᵦ

-- The index convention is one-based, as in the discrete partition.
private def gridCell (w : ℝ) (i : ℤ) : Set ℝ :=
  Ico (((i : ℝ) - 1) * w - 1) (i * w - 1)

private noncomputable def profile (w : ℝ) (S : Finset ℤ) (p : ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, (gridCell w i).indicator (fun _ => p i) t

private theorem gridCell_iff {w : ℝ} (hw : 0 < w) (i : ℤ) (t : ℝ) :
    t ∈ gridCell w i ↔ ⌊(t + 1) / w⌋ + 1 = i := by
  rw [← eq_sub_iff_add_eq, Int.floor_eq_iff]
  simp only [gridCell, mem_Ico, Int.cast_sub, Int.cast_one, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem profile_eval {w : ℝ} (hw : 0 < w) (S : Finset ℤ) (p : ℤ → ℝ) (t : ℝ) :
    profile w S p t = if ⌊(t + 1) / w⌋ + 1 ∈ S then p (⌊(t + 1) / w⌋ + 1) else 0 := by
  classical
  simp only [profile, Set.indicator_apply, gridCell_iff hw, Finset.sum_ite_eq]

private theorem profile_measurable (w : ℝ) (S : Finset ℤ) (p : ℤ → ℝ) :
    Measurable (profile w S p) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

private theorem profile_mass {w : ℝ} (hw : 0 < w) (S : Finset ℤ) (p : ℤ → ℝ) :
    (∫ t, profile w S p t) = w * ∑ i ∈ S, p i := by
  unfold profile
  rw [integral_finsetSum _ (fun i _ => (integrableOn_const (μ := volume) (s := gridCell w i)
    measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [gridCell, integral_indicator measurableSet_Ico, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, Real.volume_real_Ico]
  rw [show (i : ℝ) * w - 1 - ((i - 1) * w - 1) = w by ring, max_eq_left hw.le]

private def commonCell (w : ℝ) (i j : ℤ) (x : ℝ) : Set ℝ :=
  gridCell w i ∩ (fun t : ℝ => x + t) ⁻¹' gridCell w j

private theorem commonCell_eq (w : ℝ) (i j : ℤ) (x : ℝ) : commonCell w i j x =
    Ico (max (((i : ℝ) - 1) * w - 1) (((j : ℝ) - 1) * w - 1 - x))
      (min (i * w - 1) (j * w - 1 - x)) := by
  ext t
  simp only [commonCell, gridCell, mem_inter_iff, mem_preimage, mem_Ico, max_le_iff, lt_min_iff]
  constructor <;> intro h <;> constructor <;> constructor <;>
    linarith [h.1.1, h.1.2, h.2.1, h.2.2]

private theorem commonCell_volume {w : ℝ} (hw : 0 < w) (i j k : ℤ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ w) :
    volume.real (commonCell w i j (k * w + u)) =
      (if i - j = -k then w - u else 0) + (if i - j = -(k + 1) then u else 0) := by
  rw [commonCell_eq, Real.volume_real_Ico]
  by_cases h : i - j = -k
  · have hj : j = i + k := by omega
    subst j
    have h' : i - (i + k) ≠ -(k + 1) := by omega
    simp only [ite_eq_left h, ite_eq_right h', add_zero, Int.cast_add]
    rw [max_eq_left (a := ((i : ℝ) - 1) * w - 1) (by linarith only [hu]),
      min_eq_right (by linarith only [hu]), max_eq_left (by linarith only [hu'])]
    ring
  · by_cases h' : i - j = -(k + 1)
    · have hj : j = i + k + 1 := by omega
      subst j
      simp only [ite_eq_right h, ite_eq_left h', zero_add, Int.cast_add, Int.cast_one]
      rw [max_eq_right (a := ((i : ℝ) - 1) * w - 1) (by linarith only [hu']),
        min_eq_left (by linarith only [hu']), max_eq_left (by linarith only [hu])]
      ring
    · rw [ite_eq_right h, ite_eq_right h', add_zero]
      apply max_eq_right
      by_cases hl : j < i + k
      · have he : (j : ℝ) ≤ i + k - 1 := by exact_mod_cast (show j ≤ i + k - 1 by omega)
        exact (sub_le_sub (min_le_right _ _) (le_max_left _ _)).trans
          (by linarith only [mul_le_mul_of_nonneg_right he hw.le, hu])
      · have he : (i : ℝ) + k + 2 ≤ j := by exact_mod_cast (show i + k + 2 ≤ j by omega)
        exact (sub_le_sub (min_le_left _ _) (le_max_right _ _)).trans
          (by linarith only [mul_le_mul_of_nonneg_right he hw.le, hu'])

private noncomputable def corr (A B : Finset ℤ) (p q : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ ij ∈ A ×ˢ B, if ij.1 - ij.2 = k then p ij.1 * q ij.2 else 0

private theorem integral_profile_mul {w : ℝ} (hw : 0 < w) (A B : Finset ℤ)
    (p q : ℤ → ℝ) (k : ℤ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ w) :
    (∫ t, profile w A p t * profile w B q (k * w + u + t)) =
      (w - u) * corr A B p q (-k) + u * corr A B p q (-(k + 1)) := by
  classical
  let x : ℝ := k * w + u
  let F := fun (ij : ℤ × ℤ) => (commonCell w ij.1 ij.2 x).indicator
    (fun _ => p ij.1 * q ij.2)
  have prodEq (t : ℝ) : profile w A p t * profile w B q (x + t) = ∑ ij ∈ A ×ˢ B, F ij t := by
    rw [Finset.sum_product]
    unfold profile
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : t ∈ gridCell w i <;> by_cases hj : x + t ∈ gridCell w j <;>
      simp [F, commonCell, hi, hj]
  change (∫ t, profile w A p t * profile w B q (x + t)) = _
  simp_rw [prodEq]
  rw [integral_finsetSum _ (fun ij _ => by
    dsimp only [F]; rw [commonCell_eq]
    exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico)]
  unfold corr
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  dsimp only [F]
  rw [integral_indicator (by rw [commonCell_eq]; exact measurableSet_Ico), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, commonCell_volume hw _ _ _ hu hu']
  split_ifs <;> ring

private theorem corr_one (A B : Finset ℤ) (k : ℤ) :
    corr A B (fun _ => 1) (fun _ => 1) k = Overlap A B k := by
  classical
  simp [corr, Overlap, Finset.sum_boole]

private def board (n : ℕ) := Finset.Icc (1 : ℤ) (2 * n)

private theorem board_iff {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ⌊(t + 1) / (n : ℝ)⁻¹⌋ + 1 ∈ board n ↔ t ∈ Ico (-1 : ℝ) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [board, Finset.mem_Icc]
  have lower (k : ℤ) : 1 ≤ k + 1 ↔ 0 ≤ k := by omega
  have upper (k : ℤ) : k + 1 ≤ 2 * (n : ℤ) ↔ k < 2 * (n : ℤ) := by omega
  rw [lower, upper, Int.floor_nonneg, Int.floor_lt]
  simp only [div_inv_eq_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    mul_nonneg_iff_of_pos_right hn', mul_lt_mul_iff_left₀ hn', mem_Ico]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem constant_le_quotient {n : ℕ} (hn : 0 < n) : C₁ᵦ ≤ MinOverlapQuotient n := by
  classical
  obtain ⟨A, B, hd, hu, hc, hm⟩ := M_attained n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let w := (n : ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr hn'
  let idx (t : ℝ) := ⌊(t + 1) / w⌋ + 1
  have hidx (t : ℝ) : idx t ∈ A ∪ B ↔ t ∈ Ico (-1 : ℝ) 1 := by
    rw [hu]
    exact board_iff hn t
  let raw (S : Finset ℤ) := profile w S (fun _ => 1)
  have rawEq (S : Finset ℤ) (t : ℝ) : raw S t = if idx t ∈ S then 1 else 0 :=
    profile_eval hw S _ t
  let f (t : ℝ) := if t = 1 then 1 else raw A t
  have hfae : f =ᵐ[volume] raw A := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
    simp [f, ht]
  have ho (t : ℝ) (ht : t ∉ continuousSupportInterval) : idx t ∉ A ∪ B :=
    fun hi => ht ⟨((hidx t).mp hi).1, ((hidx t).mp hi).2.le⟩
  have hsup : ContinuousAdmissible f (raw B) := by
    refine ⟨(profile_measurable w A _).aemeasurable.congr hfae.symm,
      (profile_measurable w B _).aemeasurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      simp only [f, rawEq, mem_Icc]
      split_ifs <;> norm_num
    · intro t
      rw [rawEq]
      split_ifs <;> norm_num
    · intro t ht
      have ht' : t ≠ 1 := fun h => ht (by rw [h]; norm_num [continuousSupportInterval])
      have hnot : idx t ∉ A := fun hi => ho t ht (Finset.mem_union_left _ hi)
      simp [f, ht', rawEq, hnot]
    · intro t ht
      have hnot : idx t ∉ B := fun hi => ho t ht (Finset.mem_union_right _ hi)
      simp [rawEq, hnot]
    · intro t ht
      by_cases he : t = 1
      · have hnot : idx t ∉ B := fun hi => ((hidx t).1 (Finset.mem_union_right _ hi)).2.ne he
        simp [f, he, rawEq, he ▸ hnot]
      · have hm' := (hidx t).2 ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
        have hd' : idx t ∈ A → idx t ∉ B := fun ha hb => Finset.disjoint_left.mp hd ha hb
        rw [Finset.mem_union] at hm'
        rw [show f t = raw A t by simp [f, he], rawEq, rawEq]
        split_ifs <;> simp_all
    · rw [integral_congr_ae hfae, show raw A = profile w A (fun _ => 1) by rfl,
        profile_mass hw]
      have hcard := Finset.card_union_of_disjoint hd
      rw [hu, Int.card_Icc] at hcard
      have hA : A.card = n := by omega
      simp [hA, w, hn'.ne']
  apply (continuousMinimumOverlapConstant_isUniversalLowerBound _ _ hsup).trans
  apply csSup_le (continuousOverlapValues_nonempty _ _)
  rintro _ ⟨x, _, rfl⟩
  let k := ⌊x / w⌋
  let u := x - k * w
  have hlo := (le_div_iff₀ hw).mp (Int.floor_le (x / w))
  have hhi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
  have hu0 : 0 ≤ u := by dsimp [u, k]; linarith
  have hu1 : u ≤ w := by dsimp [u, k]; linarith
  have hx : x = k * w + u := by dsimp [u]; ring
  have hg : continuousOverlap f (raw B) x = ∫ t, raw A t * raw B (x + t) := by
    unfold continuousOverlap
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp [continuousOverlapIntegrand, hsup.zero_outside_f t ht])]
    exact integral_congr_ae (hfae.mono fun t ht => by simp [continuousOverlapIntegrand, ht])
  rw [hg, hx]
  change (∫ t, profile w A (fun _ => 1) t * profile w B (fun _ => 1) (k * w + u + t)) ≤ _
  rw [integral_profile_mul hw A B (fun _ => 1) (fun _ => 1) k hu0 hu1,
    corr_one, corr_one, MinOverlapQuotient, hm]
  have bound (j : ℤ) : (Overlap A B j : ℝ) ≤ MaxOverlap A B := by
    exact_mod_cast Overlap_le_MaxOverlap A B j
  calc
    _ ≤ (w - u) * MaxOverlap A B + u * MaxOverlap A B :=
      add_le_add (mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr hu1))
        (mul_le_mul_of_nonneg_left (bound _) hu0)
    _ = _ := by dsimp [w]; ring

-- With m coordinates still to round, the quadratic term pays for the second-order
-- error of the next rounding step. The linear errors can all be summed before
-- deciding whether to round the coordinate up or down.
private def potential (m : ℕ) (x : ℝ) := x ^ 4 + 8 * m * x ^ 2 + 4 * (m : ℝ) ^ 2

private lemma potential_step (m : ℕ) (x y : ℝ) (hy : |y| ≤ 1) :
    potential m (x + y) ≤ potential (m + 1) x + (4 * x ^ 3 + 16 * m * x) * y := by
  have h₂ : y ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (abs_nonneg y) zero_le_one).mpr hy
  have h₄ : y ^ 2 * y ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)).trans
    (by simpa using h₂)
  have hₓ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)
  have hₘ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m)
  dsimp [potential]
  push_cast
  nlinarith [sq_nonneg (x * y - y ^ 2)]

private lemma round_many {J : Type*} (rows : Finset J) (F : J → (ℤ → ℝ) → ℝ)
    (target : J → ℝ) (active : Finset ℤ)
    (affine : ∀ (q : ℤ → ℝ), (∀ i, q i ∈ Icc (0 : ℝ) 1) → ∀ i ∈ active,
      ∃ d : J → ℝ, (∀ j ∈ rows, |d j| ≤ 1) ∧ ∀ j ∈ rows, ∀ z ∈ Icc (0 : ℝ) 1,
        F j (Function.update q i z) = F j q + (z - q i) * d j) :
    ∀ (s : Finset ℤ), s ⊆ active → ∀ p : ℤ → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
      ∃ q : ℤ → ℝ, (∀ i ∈ s, q i = 0 ∨ q i = 1) ∧ (∀ i ∉ s, q i = p i) ∧
        ∑ j ∈ rows, (F j q - target j) ^ 4 ≤
          ∑ j ∈ rows, potential s.card (F j p - target j) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ p _
    exact ⟨p, by simp, by simp, by simp [potential]⟩
  | insert i s hi ih =>
    intro hs p hp
    obtain ⟨d, hd, he⟩ := affine p hp i (hs (Finset.mem_insert_self _ _))
    let x := fun j => F j p - target j
    let L := ∑ j ∈ rows, (4 * (x j) ^ 3 + 16 * s.card * x j) * d j
    let z : ℝ := if 0 ≤ L then 0 else 1
    have hz : z ∈ Icc (0 : ℝ) 1 := by unfold z; split <;> norm_num
    have hdir : (z - p i) * L ≤ 0 := by
      dsimp only [z]
      split_ifs with h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hp i).1]) h
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hp i).2]) (le_of_not_ge h)
    let p' := Function.update p i z
    have hp' (l : ℤ) : p' l ∈ Icc (0 : ℝ) 1 := by
      by_cases e : l = i
      · simpa [p', e] using hz
      · simpa [p', Function.update_of_ne e] using hp l
    obtain ⟨q, hq, hfix, hpot⟩ := ih (fun _ h => hs (Finset.mem_insert_of_mem h)) p' hp'
    refine ⟨q, ?_, ?_, hpot.trans ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with e | h
      · subst l
        rw [hfix i hi, show p' i = z by simp [p']]
        dsimp [z]; split <;> simp
      · exact hq l h
    · intro l hl
      simp only [Finset.mem_insert, not_or] at hl
      rw [hfix l hl.2]
      exact Function.update_of_ne hl.1 ..
    · have hz' : |z - p i| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1, (hp i).2],
          by linarith [hz.2, (hp i).1]⟩
      have hbound (j) (hj : j ∈ rows) : potential s.card (F j p' - target j) ≤
          potential (s.card + 1) (x j) +
            (z - p i) * ((4 * (x j) ^ 3 + 16 * s.card * x j) * d j) := by
        have hy : |(z - p i) * d j| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul hz' (hd j hj) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [show F j p' - target j = x j + (z - p i) * d j by
          dsimp only [p', x]; rw [he j hj z hz]; ring]
        exact (potential_step s.card _ _ hy).trans_eq (by ring)
      have hsum := Finset.sum_le_sum hbound
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rw [Finset.card_insert_of_notMem hi]
      exact hsum.trans (by linarith only [hdir])

private def shifts (n : ℕ) := Finset.Icc (-(2 * (n : ℤ))) (2 * n)

-- The zero row controls cardinality; every other row controls one shift.
private noncomputable def row (S : Finset ℤ) (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  if k = 0 then ∑ i ∈ S, p i else corr S S p (fun i => 1 - p i) k

private theorem corr_single (S : Finset ℤ) (k : ℤ) (p q : ℤ → ℝ) :
    corr S S p q k = ∑ a ∈ S, if a - k ∈ S then p a * q (a - k) else 0 := by
  unfold corr
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : ℤ) : i - j = k ↔ i - k = j := by omega
  simp only [h, Finset.sum_ite_eq]

-- For a nonzero shift, a coordinate occurs once on each side, never in the same pair.
-- Its slope is therefore the difference of two numbers in the unit interval.
private lemma row_affine (S : Finset ℤ) (p : ℤ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (i : ℤ) (hi : i ∈ S) : ∃ d : ℤ → ℝ, (∀ k, |d k| ≤ 1) ∧
    ∀ k z, row S k (Function.update p i z) = row S k p + (z - p i) * d k := by
  let b k := if i - k ∈ S then 1 - p (i - k) else 0
  let a k := if i + k ∈ S then p (i + k) else 0
  refine ⟨fun k => if k = 0 then 1 else b k - a k, ?_, ?_⟩
  · intro k
    by_cases e : k = 0
    · simp [e]
    · simp only [ite_eq_right e, abs_le, a, b]
      split_ifs <;> constructor <;> linarith [(hp (i + k)).1, (hp (i + k)).2,
        (hp (i - k)).1, (hp (i - k)).2]
  · intro k z
    by_cases hk : k = 0
    · simp only [row, hk, ite_true, mul_one]
      rw [← Finset.add_sum_erase S (Function.update p i z) hi,
        ← Finset.add_sum_erase S p hi, Function.update_self]
      have e : ∑ j ∈ S.erase i, Function.update p i z j = ∑ j ∈ S.erase i, p j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
      rw [e]; ring
    · simp only [row, ite_eq_right hk, corr_single]
      have hterm (j : ℤ) (hj : j ∈ S) :
          (if j - k ∈ S then Function.update p i z j * (1 - Function.update p i z (j - k)) else 0) =
          (if j - k ∈ S then p j * (1 - p (j - k)) else 0) +
            (z - p i) * ((if j = i then b k else 0) - (if j = i + k then p j else 0)) := by
        by_cases hji : j = i
        · subst j
          have hn : i - k ≠ i := by omega
          have hn' : i ≠ i + k := by omega
          simp only [Function.update_self, Function.update_of_ne hn, ite_true, ite_eq_right hn',
            sub_zero, b]
          split_ifs <;> ring
        · by_cases hjk : j = i + k
          · simp [hjk, hi, Function.update_of_ne, hk]; ring
          · have e : j - k ≠ i := by omega
            simp [hji, hjk, Function.update_of_ne e]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      simp [hi, a]

private theorem rows_rounded {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    (hbig : 4 * (2 * (n : ℝ)) ^ 2 * (4 * n + 1) < (δ * n) ^ 4)
    (p : ℤ → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℤ → ℝ, (∀ i ∈ board n, q i = 0 ∨ q i = 1) ∧
      ∀ k ∈ shifts n, |row (board n) k q - row (board n) k p| < δ * n := by
  let S := board n
  let T := shifts n
  obtain ⟨q, hq, _, hsum⟩ := round_many T (row S) (fun k => row S k p) S
    (fun r hr i hi => by
      obtain ⟨d, hd, he⟩ := row_affine S r hr i hi
      exact ⟨d, fun j _ => hd j, fun j _ z _ => he j z⟩) S (fun _ h => h) p hp
  refine ⟨q, hq, fun k hk => ?_⟩
  have hS : S.card = 2 * n := by dsimp [S, board]; rw [Int.card_Icc]; omega
  have hT : T.card = 4 * n + 1 := by dsimp [T, shifts]; rw [Int.card_Icc]; omega
  have hle := Finset.single_le_sum (f := fun j => (row S j q - row S j p) ^ 4)
    (fun j _ => by positivity) (show k ∈ T from hk)
  have hsum' : ∑ j ∈ T, (row S j q - row S j p) ^ 4 ≤
      (4 * n + 1 : ℝ) * (4 * (2 * n) ^ 2) := by simpa [potential, hS, hT] using hsum
  have hlt : |row S k q - row S k p| ^ 4 < (δ * n) ^ 4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    exact hle.trans_lt (hsum'.trans_lt (by linarith only [hbig]))
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h 4)) hlt

private def bit (A : Finset ℤ) (i : ℤ) : ℝ := if i ∈ A then 1 else 0

private theorem row_congr {S : Finset ℤ} {p q : ℤ → ℝ} (h : ∀ i ∈ S, p i = q i) (k : ℤ) :
    row S k p = row S k q := by
  by_cases hk : k = 0
  · simpa only [row, ite_eq_left hk] using Finset.sum_congr rfl h
  · simp only [row, ite_eq_right hk, corr]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [h _ (Finset.mem_product.mp hij).1, h _ (Finset.mem_product.mp hij).2]

private theorem row_bit {S A : Finset ℤ} (hA : A ⊆ S) (k : ℤ) :
    row S k (bit A) = if k = 0 then (A.card : ℝ) else Overlap A (S \ A) k := by
  classical
  have hfilter : S.filter (· ∈ A) = A := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨hA hi, hi⟩⟩
  by_cases hk : k = 0
  · simp [row, hk, bit, Finset.inter_eq_right.mpr hA]
  · rw [row, ite_eq_right hk, ite_eq_right hk, corr_single, ← corr_one A (S \ A) k]
    unfold corr
    rw [Finset.sum_product, ← hfilter, Finset.sum_filter]
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro i _
    have h (j : ℤ) : i - j = k ↔ i - k = j := by omega
    simp only [h, one_mul, Finset.sum_ite_eq, Finset.mem_sdiff, bit]
    split_ifs <;> simp_all

private theorem row_insert {S A : Finset ℤ} {i : ℤ} (hi : i ∈ S) (ha : i ∉ A) (k : ℤ) :
    |row S k (bit (insert i A)) - row S k (bit A)| ≤ 1 := by
  have hb (l : ℤ) : bit A l ∈ Icc (0 : ℝ) 1 := by unfold bit; split <;> norm_num
  obtain ⟨d, hd, he⟩ := row_affine S (bit A) hb i hi
  have hup : bit (insert i A) = Function.update (bit A) i 1 := by
    funext j
    by_cases hj : j = i <;> simp [bit, hj, Function.update]
  rw [hup, he]
  simpa [bit, ha] using hd k

private theorem row_nested {S U V : Finset ℤ} (huv : U ⊆ V) (hvs : V ⊆ S) (k : ℤ) :
    |row S k (bit V) - row S k (bit U)| ≤ ((V.card : ℝ) - U.card) := by
  classical
  have h (D : Finset ℤ) (hd : Disjoint D U) (hds : D ⊆ S) :
      |row S k (bit (D ∪ U)) - row S k (bit U)| ≤ (D.card : ℝ) := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert i D hi ih =>
      have hd' : Disjoint D U := hd.mono_left (Finset.subset_insert _ _)
      have hiu : i ∉ U := fun hu => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hu
      have hs : i ∈ S := hds (Finset.mem_insert_self _ _)
      rw [Finset.insert_union, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (abs_sub_le _ (row S k (bit (D ∪ U))) _).trans (by
        linarith only [row_insert (A := D ∪ U) hs (by simp [hi, hiu]) k,
          ih hd' ((Finset.subset_insert _ _).trans hds)])
  have hb := h (V \ U) Finset.sdiff_disjoint ((Finset.sdiff_subset).trans hvs)
  rwa [Finset.sdiff_union_of_subset huv, Finset.card_sdiff_of_subset huv,
    Nat.cast_sub (Finset.card_le_card huv)] at hb

private lemma balanced_near (n : ℕ) (U : Finset ℤ) (hU : U ⊆ board n) :
    ∃ A : Finset ℤ, A ⊆ board n ∧ A.card = n ∧ ∀ k,
      row (board n) k (bit A) ≤ row (board n) k (bit U) + |(U.card : ℝ) - n| := by
  classical
  by_cases h : n ≤ U.card
  · obtain ⟨A, ha, hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨A, ha.trans hU, hc, fun k => ?_⟩
    have hl := (abs_le.mp (row_nested ha hU k)).1
    rw [hc] at hl
    linarith [le_abs_self ((U.card : ℝ) - n)]
  · have hcard : (board n).card = 2 * n := by unfold board; rw [Int.card_Icc]; omega
    obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq (s := board n \ U) (n := n - U.card)
      (by rw [Finset.card_sdiff_of_subset hU, hcard]; omega)
    have hd : Disjoint D U := Finset.sdiff_disjoint.mono_left hD
    have hA : D ∪ U ⊆ board n := Finset.union_subset (hD.trans Finset.sdiff_subset) hU
    have hdcard : (D ∪ U).card = n := by rw [Finset.card_union_of_disjoint hd, hc]; omega
    refine ⟨D ∪ U, hA, hdcard, fun k => ?_⟩
    have hu := (abs_le.mp (row_nested (Finset.subset_union_right : U ⊆ D ∪ U) hA k)).2
    rw [hdcard] at hu
    linarith [neg_le_abs ((U.card : ℝ) - n)]

private lemma profile_integrable (w : ℝ) (S : Finset ℤ) (p : ℤ → ℝ) :
    Integrable (profile w S p) := integrable_finsetSum _ fun i _ =>
  (integrableOn_const (μ := volume) (s := gridCell w i) measure_Ico_lt_top.ne).integrable_indicator
    measurableSet_Ico

private theorem fractional_rows {f g : ℝ → ℝ} (h : ContinuousAdmissible f g) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ p : ℤ → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧
      |(n : ℝ)⁻¹ * row (board n) 0 p - 1| ≤ 3 * η ∧ ∀ k ∈ shifts n, k ≠ 0 →
        (n : ℝ)⁻¹ * row (board n) k p ≤ continuousPairScore f g + 6 * η := by
  classical
  obtain ⟨v, hvc, hclose, hv, hvi⟩ := h.integrable_f.exists_hasCompactSupport_integral_sub_le hη
  obtain ⟨ρ, hρ, hvu⟩ := Metric.uniformContinuous_iff.mp
    (hvc.uniformContinuous_of_continuous hv) η hη
  have hwidth := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).2 ρ hρ
  filter_upwards [hwidth, eventually_gt_atTop 0] with n hsmall hn
  let w := (n : ℝ)⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  have hwρ : w < ρ := by simpa [w] using hsmall
  let p (i : ℤ) : ℝ := projIcc 0 1 zero_le_one (v (i * w - 1))
  have hp (i : ℤ) : p i ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one (v (i * w - 1))).2
  let S := board n
  let P := profile w S p
  let Q := profile w S (fun i => 1 - p i)
  let I := Ico (-1 : ℝ) 1
  have he (t : ℝ) : ⌊(t + 1) / w⌋ + 1 ∈ S ↔ t ∈ I := board_iff hn t
  have hiP : Integrable P := profile_integrable ..
  have hiQ : Integrable Q := profile_integrable ..
  have hbP (t : ℝ) : P t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [P]; rw [profile_eval hw]; split <;> first | exact hp _ | norm_num
  have hbQ (t : ℝ) : Q t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [Q]; rw [profile_eval hw]; split
    · exact ⟨sub_nonneg.mpr (hp _).2, sub_le_self _ (hp _).1⟩
    · norm_num
  let E (t : ℝ) := |P t - f t|
  have hEi : Integrable E := (hiP.sub h.integrable_f).abs
  have hVi : Integrable (fun t => ‖f t - v t‖) := (h.integrable_f.sub hvi).norm
  have hIi : Integrable (I.indicator (fun _ => η)) :=
    (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  have hE : ∫ t, E t ≤ 3 * η := by
    have hle : E ≤ᵐ[volume] fun t => ‖f t - v t‖ + I.indicator (fun _ => η) t := by
      filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
      by_cases hm : t ∈ I
      · rw [indicator_of_mem hm, Real.norm_eq_abs]
        let i := ⌊(t + 1) / w⌋ + 1
        have hc : t ∈ gridCell w i := (gridCell_iff hw i t).2 rfl
        obtain ⟨ha, hb⟩ := hc
        have hd : dist (i * w - 1) t < ρ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith only [hb])]
          linarith only [ha, hwρ]
        have hvd := hvu hd
        rw [Real.dist_eq] at hvd
        dsimp only [E, P]; rw [profile_eval hw, ite_eq_left ((he t).2 hm)]
        calc
          |p i - f t| = |p i - (projIcc 0 1 zero_le_one (f t) : ℝ)| := by
            rw [projIcc_of_mem _ (h.range_f t)]
          _ ≤ |v (i * w - 1) - f t| := Set.abs_projIcc_sub_projIcc zero_le_one
          _ ≤ _ := (abs_sub_le _ (v t) _).trans (by linarith only [hvd, abs_sub_comm (f t) (v t)])
      · have ho : t ∉ continuousSupportInterval := fun hm' => hm ⟨hm'.1, lt_of_le_of_ne hm'.2 ht⟩
        simp [E, P, profile_eval hw, he, hm, h.zero_outside_f _ ho]
    have H := integral_mono_ae hEi (hVi.add hIi) hle
    change (∫ t, E t) ≤ ∫ t, ‖f t - v t‖ + I.indicator (fun _ => η) t at H
    have hmass : (∫ t, I.indicator (fun _ => η) t) = 2 * η := by
      dsimp only [I]
      rw [integral_indicator measurableSet_Ico, integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Ico, smul_eq_mul]
      norm_num
    rw [integral_add hVi hIi, hmass] at H
    linarith
  have hQerr : (fun t => |Q t - g t|) =ᵐ[volume] E := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
    by_cases hm : t ∈ I
    · have hc := h.complementary t ⟨hm.1, hm.2.le⟩
      dsimp only [Q, E, P]
      rw [profile_eval hw, profile_eval hw]
      simp only [ite_eq_left ((he t).2 hm)]
      rw [show 1 - p (⌊(t + 1) / w⌋ + 1) - g t = -(p (⌊(t + 1) / w⌋ + 1) - f t) by linarith,
        abs_neg]
    · have ho : t ∉ continuousSupportInterval := fun hm' => hm ⟨hm'.1, lt_of_le_of_ne hm'.2 ht⟩
      simp [E, P, Q, profile_eval hw, he, hm, h.zero_outside_f _ ho, h.zero_outside_g _ ho]
  refine ⟨p, hp, ?_, ?_⟩
  · have hb := norm_integral_le_integral_norm (f := fun t => P t - f t) (μ := volume)
    rw [integral_sub hiP h.integrable_f, h.integral_f, Real.norm_eq_abs] at hb
    simpa [row, profile_mass hw, P, S, w, Real.norm_eq_abs, E] using hb.trans hE
  · intro k hk hk0
    let x := -(k : ℝ) * w
    have hx : x ∈ continuousTranslationInterval := by
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
      have hl' : -(2 * (n : ℝ)) ≤ k := by exact_mod_cast hl
      have hr' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hr
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      change (-2 : ℝ) ≤ -(k : ℝ) / n ∧ -(k : ℝ) / n ≤ 2
      exact ⟨(le_div_iff₀ hn').2 (by linarith), (div_le_iff₀ hn').2 (by linarith)⟩
    have hm := integral_profile_mul hw S S p (fun i => 1 - p i) (-k) (u := 0) le_rfl hw.le
    simp only [Int.cast_neg, add_zero, sub_zero, neg_neg, zero_mul] at hm
    change w * row S k p ≤ _
    rw [row, ite_eq_right hk0, ← hm]
    have H (t : ℝ) : P t * Q (x + t) ≤ f t * g (x + t) + E t + |Q (x + t) - g (x + t)| := by
      have h₁ := le_abs_self (P t - f t)
      have h₂ := le_abs_self (Q (x + t) - g (x + t))
      dsimp only [E]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (hbQ (x + t)).1,
        mul_le_mul_of_nonneg_left (hbQ (x + t)).2 (abs_nonneg (P t - f t)),
        mul_le_mul_of_nonneg_left h₂ (h.range_f t).1,
        mul_le_mul_of_nonneg_right (h.range_f t).2 (abs_nonneg (Q (x + t) - g (x + t)))]
    have hfi : Integrable (continuousOverlapIntegrand f g x) :=
      (h.overlap_integrable x).integrable_of_forall_notMem_eq_zero fun t ht => by
        simp [continuousOverlapIntegrand, h.zero_outside_f t ht]
    have hqe : Integrable (fun t => |Q t - g t|) := (hiQ.sub h.integrable_g).abs
    have hqi : Integrable (fun t => |Q (x + t) - g (x + t)|) :=
      ((measurePreserving_add_left volume x).integrable_comp hqe.aestronglyMeasurable).2 hqe
    have Hb := integral_mono_of_nonneg (ae_of_all _ (fun t => mul_nonneg (hbP t).1 (hbQ (x + t)).1))
      ((hfi.add hEi).add hqi) (ae_of_all _ H)
    have hbase : (∫ t, continuousOverlapIntegrand f g x t) = continuousOverlap f g x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        simp [continuousOverlapIntegrand, h.zero_outside_f t ht]).symm
    have hscore : continuousOverlap f g x ≤ continuousPairScore f g :=
      le_csSup h.overlapValues_bddAbove ⟨x, hx, rfl⟩
    change (∫ t, P t * Q (x + t)) ≤
      ∫ t, (continuousOverlapIntegrand f g x t + E t) + |Q (x + t) - g (x + t)| at Hb
    have hadd : Integrable (fun t => continuousOverlapIntegrand f g x t + E t) := hfi.add hEi
    rw [integral_add hadd hqi, integral_add hfi hEi, hbase] at Hb
    have hshift : (∫ t, |Q (x + t) - g (x + t)|) = ∫ t, E t :=
      (integral_add_left_eq_self (μ := volume) (fun t => |Q t - g t|) x).trans
        (integral_congr_ae hQerr)
    change (∫ t, P t * Q (x + t)) ≤ _
    linarith only [Hb, hE, hscore, hshift]

private theorem eventual_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, MinOverlapQuotient n < C₁ᵦ + ε := by
  classical
  let δ := ε / 16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have near : ∃ f g, ContinuousAdmissible f g ∧ continuousPairScore f g < C₁ᵦ + δ := by
    by_contra! h
    have hb : C₁ᵦ + δ ∈ continuousValidLowerBounds := fun f g ha => h f g ha
    have := continuousMinimumOverlapConstant_isGreatest.2 hb
    linarith
  obtain ⟨f, g, hfg, hnear⟩ := near
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (80 / δ ^ 4)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, fractional_rows hfg hδ]
    with n hn hn0 hfrac
  obtain ⟨p, hp, hp0, hpk⟩ := hfrac
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlarge : 80 < δ ^ 4 * n := by
    have h := hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn)
    rwa [div_lt_iff₀ (by positivity), mul_comm] at h
  have hbig : 4 * (2 * (n : ℝ)) ^ 2 * (4 * n + 1) < (δ * n) ^ 4 := by
    nlinarith only [mul_lt_mul_of_pos_right hlarge (show (0 : ℝ) < n ^ 3 by positivity),
      mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg (n : ℝ))]
  obtain ⟨q, hq, hd⟩ := rows_rounded hδ hn0 hbig p hp
  let S := board n
  let U := S.filter (q · = 1)
  have hU : U ⊆ S := Finset.filter_subset _ _
  have bitEq : ∀ i ∈ S, q i = bit U i := by
    intro i hi
    rcases hq i hi with h | h <;> simp [bit, U, hi, h]
  have hm : row S 0 q = U.card := by rw [row_congr bitEq, row_bit hU]; simp
  have h0 : (0 : ℤ) ∈ shifts n := by simp [shifts]
  have hm' := hd 0 h0
  change |row S 0 q - row S 0 p| < δ * n at hm'
  rw [hm] at hm'
  have hp0' : |row S 0 p - n| ≤ 3 * δ * n := by
    calc
      _ = |((n : ℝ)⁻¹ * row S 0 p - 1) * n| := by
        congr 1
        field_simp
      _ = |(n : ℝ)⁻¹ * row S 0 p - 1| * n := by rw [abs_mul, abs_of_pos hn']
      _ ≤ _ := mul_le_mul_of_nonneg_right hp0 hn'.le
  have hsize : |(U.card : ℝ) - n| ≤ 4 * δ * n :=
    (abs_sub_le _ (row S 0 p) _).trans (by linarith)
  obtain ⟨A, hA, hcard, hAnear⟩ := balanced_near n U hU
  let B := S \ A
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hun : A ∪ B = S := Finset.union_sdiff_of_subset hA
  have hS : S.card = 2 * n := by dsimp [S, board]; rw [Int.card_Icc]; omega
  have hc : A.card = B.card := by rw [Finset.card_sdiff_of_subset hA, hcard, hS]; omega
  obtain ⟨k, hk⟩ := MaxOverlap_attained A B
  have hle : (M n : ℝ) ≤ Overlap A B k := by
    rw [← hk]; exact_mod_cast M_le_MaxOverlap n A B hAB hun hc
  have hnon : 0 ≤ C₁ᵦ := continuousMinimumOverlapConstant_isGreatest.2
    (show (0 : ℝ) ∈ continuousValidLowerBounds from fun _ _ h => (continuousPairScore_mem_unit h).1)
  apply (div_lt_iff₀ hn').2
  by_cases hz : Overlap A B k = 0
  · rw [hz, Nat.cast_zero] at hle
    exact hle.trans_lt (mul_pos (by linarith) hn')
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hab, hk'⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  change a - b = k at hk'
  have haS := Finset.mem_Icc.mp (hA ha)
  have hbS := Finset.mem_Icc.mp (Finset.sdiff_subset (show b ∈ S \ A from hb))
  have hmem : k ∈ shifts n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hk0 : k ≠ 0 := fun e => (Finset.disjoint_left.mp hAB ha) ((show a = b by omega).symm ▸ hb)
  have hrow := hAnear k
  rw [row_bit hA, ite_eq_right hk0] at hrow
  rw [← row_congr bitEq k] at hrow
  have hdev := (abs_lt.mp (hd k hmem)).2
  have hscore := hpk k hmem hk0
  have hpkn : row S k p ≤ (continuousPairScore f g + 6 * δ) * n := by
    apply (div_le_iff₀ hn').mp
    simpa only [div_eq_inv_mul] using hscore
  change (Overlap A B k : ℝ) ≤ row S k q + _ at hrow
  change row S k q - row S k p < _ at hdev
  have hclose := mul_lt_mul_of_pos_right hnear hn'
  dsimp only [δ] at *
  linarith only [hle, hrow, hdev, hpkn, hclose, hsize, mul_pos hε hn']

private theorem discreteLower_iff (c : ℝ) : DiscreteUniversalLowerBound c ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, c - ε ≤ MinOverlapQuotient n := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN, h⟩ := h ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨A, B, hd, hu, hc, hm⟩ := M_attained n
    obtain ⟨k, hk⟩ := h n hn A B hd hu hc
    apply (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hN.trans_le hn)).2
    rw [hm]
    exact hk.trans (by exact_mod_cast Overlap_le_MaxOverlap A B k)
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    refine ⟨max 1 N, by omega, ?_⟩
    intro n hn A B hd hu hc
    obtain ⟨k, hk⟩ := MaxOverlap_attained A B
    refine ⟨k, ?_⟩
    rw [← hk]
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ((le_div_iff₀ hp).1 (hN n (by omega))).trans
      (by exact_mod_cast M_le_MaxOverlap n A B hd hu hc)

private theorem greatest_of_convergence (h : continuousDiscreteEquivalence) :
    continuousDiscreteAsymptoticCharacterization := by
  have ht := tendsto_order.mp (show Tendsto MinOverlapQuotient atTop (𝓝 C₁ᵦ) from h)
  constructor
  · apply (discreteLower_iff _).2
    intro ε hε
    exact (ht.1 (C₁ᵦ - ε) (by linarith)).mono fun _ hn => hn.le
  · intro b hb
    by_contra! hlt
    let ε := (b - C₁ᵦ) / 2
    have hp : 0 < ε := by dsimp [ε]; linarith
    have hu := ht.2 (b - ε) (by dsimp [ε]; linarith)
    obtain ⟨n, hn, hn'⟩ := (((discreteLower_iff b).1 hb ε hp).and hu).exists
    exact (not_lt_of_ge hn) hn'

/-- **The normalized minimum overlap tends to $C_{1b}$.** For a natural number $N$ let $M(N)$ be
the Erdős minimum overlap function: the least, over all pairs of disjoint finite sets
$A, B \subseteq \mathbb{Z}$ with $A \cup B = \{1, \dots, 2N\}$ and $|A| = |B|$, of the largest
number of pairs $(a, b) \in A \times B$ with a given difference $a - b$. Then $M(N)/N$ tends to
the continuous Erdős minimum-overlap constant $C_{1b}$ as $N \to \infty$.

Source: Haugland 2016 and Optimization Problems 1b. -/
public theorem continuousDiscreteEquivalence_holds : continuousDiscreteEquivalence := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hb.trans_le (constant_le_quotient hn)
  · intro b hb
    convert eventual_upper (ε := b - C₁ᵦ) (sub_pos.mpr hb) using 1
    ring_nf

/-- **The continuous constant $C_{1b}$ is the largest asymptotic overlap constant.** Call a real
number $c$ a universal asymptotic lower bound when for every $\varepsilon > 0$ there is a
positive integer $N_0$ such that for every $N \ge N_0$ and all disjoint finite sets
$A, B \subseteq \mathbb{Z}$ with $A \cup B = \{1, \dots, 2N\}$ and $|A| = |B|$, some integer $x$
satisfies $(c - \varepsilon) N \le \#\{(a, b) \in A \times B : a - b = x\}$. Then the continuous
Erdős minimum-overlap constant $C_{1b}$ is a universal asymptotic lower bound, and every
universal asymptotic lower bound $c$ satisfies $c \le C_{1b}$.

Source: Haugland 2016 and the uniform partition clause of Optimization Problems 1b. -/
public theorem continuousDiscreteAsymptoticCharacterization_holds :
  continuousDiscreteAsymptoticCharacterization :=
  greatest_of_convergence continuousDiscreteEquivalence_holds

end MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted
