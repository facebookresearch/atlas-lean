/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DudleyRademacher
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import Cslib.MachineLearning.PACLearning.VCDimension
import CSLibExt.MachineLearning.PACLearning.DualVCDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Algebra.BigOperators.WeightedGeomSum
import MathlibExt.Combinatorics.BinomialPartialSum
import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Packing

/-!
# Covering numbers and Rademacher complexity of the 0-1 loss of a VC class

Let $\mathcal H$ be a class of binary classifiers on $X$ of finite VC dimension $d$, and let
$S = ((x_1, y_1), \dots, (x_n, y_n))$ be a labelled sample. The 0-1 losses of the hypotheses on $S$
form a set $A \subseteq \{0, 1\}^n$ of value vectors. For $n \ge 1$, two of them are at empirical
$L^2$ distance $\alpha$ exactly when the hypotheses disagree on $\alpha^2 n$ sample positions,
repeated points counted.

* For $\alpha > 0$ the empirical covering number of $A$ (or of any translate of $A$) at scale
  $\alpha$ is at most $2 \sum_{j \le d} \binom{k}{j}$ with $k = \lceil 4d/\alpha^2 \rceil$
  (`empiricalCoveringNumber_zeroOneLoss_le`), hence, for $\alpha \le 1$, at most $2 (5e/\alpha^2)^d$
  (`empiricalCoveringNumber_zeroOneLoss_le_pow`). The proof applies Haussler's packing bound
  (`card_le_two_mul_sum_choose`) to the sets of sample positions where the hypotheses equal $1$.
* Dudley's chaining bound then gives, for $n \ge 1$, empirical Rademacher complexity
  $R(A) \le (14 + 36\sqrt d)/\sqrt n$ (`rademacherComplexity_zeroOneLoss_le`), with no logarithm of
  $n$ or $d$.

## References

* D. Haussler, Sphere packing numbers for subsets of the Boolean $n$-cube with bounded
  Vapnik-Chervonenkis dimension, *Journal of Combinatorial Theory, Series A* 69 (1995).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open Finset Real
open Cslib.MachineLearning.Rademacher
open scoped NNReal ENNReal

namespace Cslib.MachineLearning.PACLearning

variable {X : Type*} {n : ℕ}

/-! ### Packing of hypotheses on a sample -/

-- The sample positions where a hypothesis equals one.
private def positiveSet (h : X → Bool) (x : Fin n → X) : Finset (Fin n) :=
  univ.filter fun l ↦ h (x l) = true

-- Two positive sets differ exactly at the positions where the hypotheses disagree.
private theorem card_sdiff_add_card_sdiff_positiveSet (h h' : X → Bool) (x : Fin n → X) :
    (positiveSet h x \ positiveSet h' x).card + (positiveSet h' x \ positiveSet h x).card =
      (univ.filter fun l ↦ h (x l) ≠ h' (x l)).card := by
  rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  congr 1
  ext l
  simp only [positiveSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases h (x l) <;> cases h' (x l) <;> simp

-- The positive sets of hypotheses of a class have VC dimension at most that of the class.
private theorem vcDim_image_positiveSet_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H)
    (F : Finset (X → Bool)) (hFH : ∀ h ∈ F, h ∈ H) (x : Fin n → X) :
    (F.image fun h ↦ positiveSet h x).vcDim ≤ vcDim H := by
  classical
  refine Finset.sup_le fun T hT ↦ ?_
  have hsh := Finset.mem_shatterer.1 hT
  have hpb : SetShatters ((fun h : X → Bool ↦ h ∘ x) '' H) (↑T : Set (Fin n)) := by
    intro W' hW'
    obtain ⟨u, hu, hTu⟩ := hsh (Finset.filter_subset (fun l ↦ l ∈ W') T)
    obtain ⟨h, hhF, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨h ∘ x, ⟨h, hFH h hhF, rfl⟩, ?_⟩
    ext l
    have heq := Finset.ext_iff.mp hTu l
    simp only [Finset.mem_inter, positiveSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at heq
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Function.comp_apply, Finset.mem_coe]
    have hb : (h (x l) = true ∧ l ∈ T) ↔ (l ∈ T ∧ l ∈ W') := by
      simpa only [and_comm] using heq
    exact hb.trans ⟨fun z ↦ z.2, fun z ↦ ⟨hW' z, z⟩⟩
  obtain ⟨hinj, hW⟩ := hpb.of_pullback
  have hW' : SetShatters H ↑(T.image x) := by
    simpa only [Finset.coe_image] using hW
  have hle := le_csSup hH ⟨T.image x, rfl, hW'⟩
  rwa [Finset.card_image_of_injOn hinj] at hle

-- Haussler's packing bound for hypotheses of a class that pairwise disagree on at least `D`
-- sample points.
private theorem card_le_two_mul_sum_choose_of_separated {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (F : Finset (X → Bool)) (hFH : ∀ h ∈ F, h ∈ H) (x : Fin n → X)
    {D k : ℕ} (hD : 0 < D)
    (hsep : ∀ h ∈ F, ∀ h' ∈ F, h ≠ h' → D ≤ (univ.filter fun l ↦ h (x l) ≠ h' (x l)).card)
    (hs : 4 * vcDim H * n ≤ D * (k + 1)) :
    F.card ≤ 2 * ∑ j ∈ range (vcDim H + 1), k.choose j := by
  have : DecidableEq (X → Bool) := Classical.decEq _
  set 𝒜 := F.image fun h ↦ positiveSet h x with h𝒜
  have hinj : Set.InjOn (fun h ↦ positiveSet h x) F := by
    intro h hh h' hh' heq
    by_contra hne
    have := hsep h hh h' hh' hne
    rw [← card_sdiff_add_card_sdiff_positiveSet] at this
    simp only at heq
    rw [heq, Finset.sdiff_self, Finset.card_empty, add_zero] at this
    omega
  have hcard : F.card = 𝒜.card := (Finset.card_image_of_injOn hinj).symm
  have hd := vcDim_image_positiveSet_le hH F hFH x
  rw [hcard]
  by_cases hk : k ≤ n
  · refine MathlibExt.Combinatorics.VCPacking.card_le_two_mul_sum_choose 𝒜 hd ?_ hD
      (by simpa using hk) (by simpa using hs)
    intro s hs' t ht hst
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨h', hh', rfl⟩ := Finset.mem_image.1 ht
    rw [card_sdiff_add_card_sdiff_positiveSet]
    exact hsep h hh h' hh' fun he ↦ hst (by rw [he])
  · calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
      _ ≤ ∑ j ∈ Iic 𝒜.vcDim, (Fintype.card (Fin n)).choose j := Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ j ∈ Iic (vcDim H), k.choose j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hd)
            (fun _ _ _ ↦ Nat.zero_le _) |>.trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [Fintype.card_fin]
          exact Nat.choose_le_choose j (by omega)
      _ ≤ 2 * ∑ j ∈ range (vcDim H + 1), k.choose j := by
          rw [Nat.range_succ_eq_Iic]
          omega

/-! ### Covering numbers of the 0-1 loss class -/

-- The Euclidean distance between two translated 0-1 loss vectors is the root of the number of
-- sample points where the hypotheses disagree.
private theorem dist_toLp_zeroOneLoss (S : Fin n → X × Bool) (c : Fin n → ℝ) (h h' : X → Bool) :
    dist (WithLp.toLp 2 fun l ↦ zeroOneLoss h (S l) + c l)
        (WithLp.toLp 2 fun l ↦ zeroOneLoss h' (S l) + c l) =
      √((univ.filter fun l ↦ h (S l).1 ≠ h' (S l).1).card : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Real.dist_eq, sq_abs, add_sub_add_right_eq_sub, zeroOneLoss, Set.indicator_apply,
    Set.mem_ofPred_eq]
  have key : ∀ a b y : Bool, ((if a ≠ y then (1 : ℝ) else 0) - if b ≠ y then 1 else 0) ^ 2 =
      ((if a ≠ b then 1 else 0 : ℕ) : ℝ) := by
    intro a b y
    cases a <;> cases b <;> cases y <;> norm_num
  exact key _ _ _

/-- **Covering numbers of the 0-1 loss of a VC class: let $\mathcal H$ be a class of binary
classifiers on $X$ of finite VC dimension $d$, let $S$ be a labelled sample of size $n$, let
$c \in \mathbb{R}^n$ and $\alpha > 0$, and let $k = \lceil 4d/\alpha^2 \rceil$. Then the translate
by $c$ of the set of 0-1 loss vectors of $\mathcal H$ on $S$ has empirical covering number at
scale $\alpha$ at most $2 \sum_{j \le d} \binom{k}{j}$.** The cover is proper, at empirical $L^2$
radius $\alpha$.

Source: in substance, D. Haussler, Sphere packing numbers for subsets of the Boolean $n$-cube
with bounded Vapnik-Chervonenkis dimension, *Journal of Combinatorial Theory, Series A* 69
(1995). -/
theorem empiricalCoveringNumber_zeroOneLoss_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H)
    (S : Fin n → X × Bool) (c : Fin n → ℝ) {α : ℝ≥0} (hα : 0 < α) :
    empiricalCoveringNumber α ((· + c) '' sampleValues ((fun h ↦ zeroOneLoss h) '' H) S) ≤
      ((2 * ∑ j ∈ range (vcDim H + 1), (⌈4 * vcDim H / (α : ℝ) ^ 2⌉₊).choose j : ℕ) : ℕ∞) := by
  have : DecidableEq (X → Bool) := Classical.decEq _
  set ψ : (X → Bool) → EuclideanSpace ℝ (Fin n) := fun h ↦
    WithLp.toLp 2 fun l ↦ zeroOneLoss h (S l) + c l with hψ
  set A := WithLp.toLp 2 '' ((· + c) '' sampleValues ((fun h ↦ zeroOneLoss h) '' H) S) with hA
  have hAψ : A = ψ '' H := by
    ext p
    simp only [hA, hψ, sampleValues, Set.mem_image, exists_exists_and_eq_and]
    rfl
  unfold empiricalCoveringNumber
  refine (Metric.coveringNumber_le_packingNumber _ _).trans (iSup₂_le fun C hCA ↦ iSup_le
    fun hsep ↦ ?_)
  rw [← hA, hAψ] at hCA
  -- The set `A` is finite: its points are translated vectors of zeros and ones.
  have hAfin : (ψ '' H).Finite := by
    refine (Set.finite_range fun b : Fin n → Bool ↦ (WithLp.toLp 2 fun l ↦
      (if b l then (1 : ℝ) else 0) + c l : EuclideanSpace ℝ (Fin n))).subset ?_
    rintro _ ⟨h, -, rfl⟩
    refine ⟨fun l ↦ decide (h (S l).1 ≠ (S l).2), ?_⟩
    simp only [hψ, zeroOneLoss, Set.indicator_apply, Set.mem_ofPred_eq]
    congr 1
    funext l
    by_cases hl : h (S l).1 ≠ (S l).2 <;> simp [hl]
  have hCfin : C.Finite := hAfin.subset hCA
  -- Choose a hypothesis for each point of `C`.
  set φ := Function.invFunOn ψ H with hφ
  have hφmem : ∀ p ∈ C, φ p ∈ H ∧ ψ (φ p) = p := fun p hp ↦
    ⟨Function.invFunOn_mem (hCA hp), Function.invFunOn_eq (hCA hp)⟩
  have hφinj : Set.InjOn φ C := fun p hp q hq hpq ↦ by
    rw [← (hφmem p hp).2, ← (hφmem q hq).2, hpq]
  set F := hCfin.toFinset.image φ with hF
  have hFcard : F.card = hCfin.toFinset.card :=
    Finset.card_image_of_injOn (by simpa using hφinj)
  set d := vcDim H
  set k := ⌈4 * d / (α : ℝ) ^ 2⌉₊ with hk
  set D := ⌊(α : ℝ) ^ 2 * n⌋₊ + 1 with hD
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hFle : F.card ≤ 2 * ∑ j ∈ range (d + 1), k.choose j := by
    refine card_le_two_mul_sum_choose_of_separated (D := D) hH F (fun h hh ↦ ?_)
      (fun l ↦ (S l).1) (Nat.succ_pos _) (fun h hh h' hh' hne ↦ ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
      exact (hφmem p (by simpa using hp)).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hh'
      rw [Set.Finite.mem_toFinset] at hp hq
      have hpq : p ≠ q := fun h ↦ hne (by rw [h])
      have hlt := hsep hp hq hpq
      rw [← (hφmem p hp).2, ← (hφmem q hq).2, edist_dist, hψ, dist_toLp_zeroOneLoss] at hlt
      set N := (univ.filter fun l ↦ φ p (S l).1 ≠ φ q (S l).1).card
      have h1 : (α : ℝ) * √n < √(N : ℝ) := by
        have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hlt
        simpa using this
      have h2 : (α : ℝ) ^ 2 * n < N := by
        have h0 : 0 ≤ (α : ℝ) * √n := by positivity
        have := mul_self_lt_mul_self h0 h1
        rwa [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq] at this
      exact Nat.floor_lt (by positivity) |>.2 h2
    · have h1 : (α : ℝ) ^ 2 * n < D := by
        rw [hD]
        push_cast
        exact Nat.lt_floor_add_one _
      have h2 : 4 * d / (α : ℝ) ^ 2 ≤ k := Nat.le_ceil _
      have h3 : (4 * d * n : ℝ) ≤ D * (k + 1) := by
        rw [div_le_iff₀ (by positivity)] at h2
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d,
          Nat.cast_nonneg (α := ℝ) k, sq_nonneg (α : ℝ)]
      exact_mod_cast h3
  rw [hCfin.encard_eq_coe_toFinset_card, ← hFcard]
  exact_mod_cast hFle

/-- **Covering numbers of the 0-1 loss of a VC class, closed form: let $\mathcal H$ be a class of
binary classifiers on $X$ of finite VC dimension $d$, let $S$ be a labelled sample, let
$c \in \mathbb{R}^n$ and $0 < \alpha \le 1$. Then the translate by $c$ of the set of 0-1 loss
vectors of $\mathcal H$ on $S$ has empirical covering number at scale $\alpha$ at most
$2 (5e/\alpha^2)^d$, with $e = \exp(1)$.**

Source: in substance, D. Haussler, Sphere packing numbers for subsets of the Boolean $n$-cube
with bounded Vapnik-Chervonenkis dimension, *Journal of Combinatorial Theory, Series A* 69
(1995). -/
theorem empiricalCoveringNumber_zeroOneLoss_le_pow {H : ConceptClass X Bool}
    (hH : HasFiniteVCDim H) (S : Fin n → X × Bool) (c : Fin n → ℝ) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ((empiricalCoveringNumber α ((· + c) '' sampleValues ((fun h ↦ zeroOneLoss h) '' H) S)).toNat
      : ℝ) ≤ 2 * (5 * exp 1 / (α : ℝ) ^ 2) ^ vcDim H := by
  have h := ENat.toNat_le_of_le_natCast (empiricalCoveringNumber_zeroOneLoss_le hH S c hα)
  refine (Nat.cast_le.2 h).trans ?_
  set d := vcDim H
  set k := ⌈4 * d / (α : ℝ) ^ 2⌉₊ with hk
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hα1R : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα2 : (α : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hαR.le hα1R
  push_cast
  gcongr
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (k : ℝ) < 4 * d / (α : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : (4 * d : ℝ) ≤ 4 * d / (α : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hdk : d ≤ k := by
    have : (d : ℝ) ≤ k := by linarith [Nat.le_ceil (4 * d / (α : ℝ) ^ 2)]
    exact_mod_cast this
  refine (Real.sum_choose_le_exp_mul_div_pow (D := k) hd hdk).trans
    (pow_le_pow_left₀ (by positivity) ?_ d)
  have hka : (k : ℝ) * (α : ℝ) ^ 2 ≤ 5 * d := by
    have := mul_lt_mul_of_pos_right hkR (by positivity : (0 : ℝ) < (α : ℝ) ^ 2)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_pos 1]

/-! ### Rademacher complexity -/

-- The weighted sum of the first chaining scales: `∑_{j < K} (j + 1) / 2 ^ (j + 1) ≤ 2`.
private theorem sum_succ_div_two_pow_le (K : ℕ) :
    ∑ j ∈ range K, ((j : ℝ) + 1) / 2 ^ (j + 1) ≤ 2 := by
  have hgeom : ∑ j ∈ range K, 1 / (2 : ℝ) ^ (j + 1) ≤ 1 := by
    calc ∑ j ∈ range K, 1 / (2 : ℝ) ^ (j + 1)
        = (1 / 2) * ∑ j ∈ range K, (1 / (2 : ℝ)) ^ j := by
          simp only [Finset.mul_sum, one_div, pow_succ, mul_inv_rev, inv_pow]
      _ ≤ (1 / 2) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by norm_num)
      _ = 1 := by norm_num
  simp_rw [add_div]
  rw [Finset.sum_add_distrib]
  linarith [MathlibExt.sum_range_div_two_pow_succ_le_one K]

-- One term of the chaining sum: the root of the log of the covering number at scale
-- `2 ^ -(j + 1)` is at most `(j + 1)(1 + 3 √d)`.
private theorem sqrt_log_coveringNumber_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H)
    (S : Fin n → X × Bool) (c : Fin n → ℝ) (j : ℕ) :
    √(Real.log ((empiricalCoveringNumber (dudleyScale j)
        ((· + c) '' sampleValues ((fun h ↦ zeroOneLoss h) '' H) S)).toNat : ℝ)) ≤
      (j + 1) * (1 + 3 * √(vcDim H)) := by
  set d := vcDim H
  set N := (empiricalCoveringNumber (dudleyScale j)
    ((· + c) '' sampleValues ((fun h ↦ zeroOneLoss h) '' H) S)).toNat
  have hscale : (dudleyScale j : ℝ) = ((2 : ℝ) ^ (j + 1))⁻¹ := by simp [dudleyScale]
  have hpos : 0 < dudleyScale j := by simp [dudleyScale]
  have hle1 : dudleyScale j ≤ 1 := by
    simp only [dudleyScale]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcov : (N : ℝ) ≤ 2 * (5 * Real.exp 1 * 4 ^ (j + 1)) ^ d := by
    refine (empiricalCoveringNumber_zeroOneLoss_le_pow hH S c hpos hle1).trans (le_of_eq ?_)
    rw [hscale, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    norm_num
    rfl
  -- The logarithm of the covering number.
  have hlog : Real.log N ≤ (j + 1) * (1 + 5 * d) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hN, Nat.cast_zero, Real.log_zero]
      positivity
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hl4 : Real.log 4 < 7 / 5 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hbase : 5 * Real.exp 1 * 4 ^ (j + 1) ≤ (4 : ℝ) ^ (j + 3) := by
      rw [show (4 : ℝ) ^ (j + 3) = 16 * 4 ^ (j + 1) by ring]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (j + 1)]
    calc Real.log N ≤ Real.log (2 * (5 * Real.exp 1 * 4 ^ (j + 1)) ^ d) :=
          Real.log_le_log (by exact_mod_cast hN) hcov
      _ = Real.log 2 + d * Real.log (5 * Real.exp 1 * 4 ^ (j + 1)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 1 + d * ((j + 3) * (7 / 5)) := by
          gcongr
          calc Real.log (5 * Real.exp 1 * 4 ^ (j + 1)) ≤ Real.log ((4 : ℝ) ^ (j + 3)) :=
                Real.log_le_log (by positivity) hbase
            _ = (j + 3) * Real.log 4 := by rw [Real.log_pow]; push_cast; ring
            _ ≤ (j + 3) * (7 / 5) := by gcongr
      _ ≤ (j + 1) * (1 + 5 * d) := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : √(1 + 5 * (d : ℝ)) ≤ 1 + 3 * √(d : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hd0, Real.sqrt_nonneg (d : ℝ)]
  have hj : √((j : ℝ) + 1) ≤ j + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  calc √(Real.log N) ≤ √(((j : ℝ) + 1) * (1 + 5 * d)) := Real.sqrt_le_sqrt hlog
    _ = √((j : ℝ) + 1) * √(1 + 5 * (d : ℝ)) := Real.sqrt_mul (by positivity) _
    _ ≤ (j + 1) * (1 + 3 * √(d : ℝ)) := by gcongr

/-- **Rademacher complexity of the 0-1 loss of a VC class: let $\mathcal H$ be a class of binary
classifiers on $X$ of finite VC dimension $d$ and $S$ a labelled sample of size $n \ge 1$. Then
the empirical Rademacher complexity of the set of 0-1 loss vectors of $\mathcal H$ on $S$ is at
most $(14 + 36\sqrt d)/\sqrt n$.** The complexity is the average over the $2^n$ sign vectors of
the supremum of the correlations, divided by $n$; there is no logarithm of $n$ or $d$.

Source: in substance, D. Haussler, Sphere packing numbers for subsets of the Boolean $n$-cube
with bounded Vapnik-Chervonenkis dimension, *Journal of Combinatorial Theory, Series A* 69
(1995), with the chaining bound of R. M. Dudley. -/
theorem rademacherComplexity_zeroOneLoss_le {H : ConceptClass X Bool} (hH : HasFiniteVCDim H)
    (hn : 1 ≤ n) (S : Fin n → X × Bool) :
    rademacherComplexity (sampleValues ((fun h ↦ zeroOneLoss h) '' H) S) ≤
      (14 + 36 * √(vcDim H)) / √n := by
  set A := sampleValues ((fun h ↦ zeroOneLoss h) '' H) S with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrhs : 0 ≤ (14 + 36 * √(vcDim H : ℝ)) / √n := by positivity
  rcases H.eq_empty_or_nonempty with hH0 | ⟨h₀, hh₀⟩
  · have hA0 : A = ∅ := by simp [hA, sampleValues, hH0]
    rw [hA0]
    simpa [rademacherComplexity, supCorr] using hrhs
  -- Translate the loss vectors so that they contain the origin.
  set v₀ : Fin n → ℝ := fun l ↦ zeroOneLoss h₀ (S l) with hv₀
  have hv₀A : v₀ ∈ A := ⟨zeroOneLoss h₀, ⟨h₀, hh₀, rfl⟩, rfl⟩
  have hval : ∀ a ∈ A, ∀ l, 0 ≤ a l ∧ a l ≤ 1 := by
    rintro a ⟨f, ⟨h, -, rfl⟩, rfl⟩ l
    simp only [zeroOneLoss, Set.indicator_apply]
    split_ifs <;> norm_num
  have hAb : Bornology.IsBounded A := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun a ha ↦ ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro l
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hval a ha l]
  rw [← rademacherComplexity_add_singleton ⟨v₀, hv₀A⟩ hAb (-v₀), Set.add_singleton]
  set U := (· + -v₀) '' A with hU
  have h0 : (0 : Fin n → ℝ) ∈ U := ⟨v₀, hv₀A, by simp⟩
  have hUc : ∀ a ∈ U, ∀ l, |a l| ≤ 1 := by
    rintro _ ⟨a, ha, rfl⟩ l
    simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, abs_le]
    constructor <;> linarith [hval a ha l, hval v₀ hv₀A l]
  refine (dudley_discrete hn h0 hUc n hn).trans ?_
  unfold dudleyDiscreteRHS
  set d := vcDim H
  have hsum : ∑ j ∈ range (n - 1), (dudleyScale j : ℝ) *
      √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat)) ≤ 2 * (1 + 3 * √(d : ℝ)) := by
    calc ∑ j ∈ range (n - 1), (dudleyScale j : ℝ) *
          √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))
        ≤ ∑ j ∈ range (n - 1), ((j : ℝ) + 1) / 2 ^ (j + 1) * (1 + 3 * √(d : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hs : (dudleyScale j : ℝ) = 1 / 2 ^ (j + 1) := by simp [dudleyScale]
          rw [hs, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
          gcongr
          exact sqrt_log_coveringNumber_le hH S (-v₀) j
      _ = (∑ j ∈ range (n - 1), ((j : ℝ) + 1) / 2 ^ (j + 1)) * (1 + 3 * √(d : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (1 + 3 * √(d : ℝ)) := by gcongr; exact sum_succ_div_two_pow_le _
  have hpow : √(n : ℝ) ≤ 2 ^ n := by
    calc √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast hn))
      _ ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have h1 : 2 / (2 : ℝ) ^ n ≤ 2 / √n := div_le_div_of_nonneg_left (by norm_num) hsq hpow
  have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 6 / √n)
  calc 2 / (2 : ℝ) ^ n + 6 / √n * ∑ j ∈ range (n - 1), (dudleyScale j : ℝ) *
        √(Real.log ((empiricalCoveringNumber (dudleyScale j) U).toNat))
      ≤ 2 / √n + 6 / √n * (2 * (1 + 3 * √(d : ℝ))) := add_le_add h1 h2
    _ = (14 + 36 * √(d : ℝ)) / √n := by field_simp; ring

end Cslib.MachineLearning.PACLearning
