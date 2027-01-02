/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposability
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelDecomposableSetNcardLe
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Density of max-min indecomposable polynomials

We count failures of `IsMaxMinIndecomposable`, the factorization condition alone. As in the
statement of that predicate, a monomial is not separately excluded from the numerator.

We use the bounds on the Hoeffding extremal set and on level-decomposable strings outside it.
For the remaining factorizations into two nonmonomials, one factor has at most one digit at
least `b / 2`. If it has none, the product omits `b / 2`. Otherwise, shifting from that digit
to another positive digit shifts every occurrence of `b / 2` in the product to a nonzero digit.
In either case some nonzero cyclic shift misses the pair `(b / 2, 0)` when `n ≥ 1`.

Each nonzero shift has at least `(n + 1) / 3` disjoint pairs of positions. Forbidding one of the
`b²` possible values on each such pair gives an exponentially small proportion, even after
summing over the shifts.
-/

namespace MetaMathlibExt

open Filter Topology Finset

-- A maximal family of disjoint directed edges of a fixed-point-free permutation covers
-- at least two thirds of the vertices: every unused vertex points into the set of starts.
private lemma disjointEdges {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (hσ : ∀ i, σ i ≠ i) :
    ∃ s : Finset α, Disjoint s (s.image σ) ∧ Fintype.card α ≤ 3 * s.card := by
  let F := univ.filter fun s : Finset α => Disjoint s (s.image σ)
  obtain ⟨s, hs, hmax⟩ := F.exists_max_image card ⟨∅, by simp [F]⟩
  have hd := (mem_filter.mp hs).2
  refine ⟨s, hd, ?_⟩
  have hsub : (s ∪ s.image σ)ᶜ ⊆ s.image σ.symm := by
    intro i hi
    obtain ⟨his, hiσ⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp hi))
    suffices σ i ∈ s from mem_image.mpr ⟨σ i, this, σ.symm_apply_apply _⟩
    by_contra h
    have h' : insert i s ∈ F := by
      simp [F, image_insert, disjoint_insert_left, disjoint_insert_right, hd, hiσ, h, hσ]
    exact (lt_irrefl _ <| (card_lt_card (ssubset_insert his)).trans_le (hmax _ h'))
  have hc := card_le_card hsub
  rw [card_compl, card_union_of_disjoint hd, card_image_of_injective _ σ.injective,
    card_image_of_injective _ σ.symm.injective] at hc
  omega

private def missingPair {m b : ℕ} [NeZero m] (p : Fin b × Fin b) (d : Fin m) :
    Set (Fin m → Fin b) :=
  {a | d ≠ 0 ∧ ∀ i, (a i, a (i + d)) ≠ p}

-- Encode the digits at the selected pairs together, and all remaining digits separately.
private lemma missingPair_bound {m b : ℕ} [NeZero m] (p : Fin b × Fin b) (d : Fin m)
    (hd : d ≠ 0) :
    ∃ k : ℕ, m ≤ 3 * k ∧ 2 * k ≤ m ∧
      (missingPair p d).ncard ≤ (b ^ 2 - 1) ^ k * b ^ (m - 2 * k) := by
  classical
  let σ := Equiv.addRight d
  obtain ⟨s, hs, hm⟩ := disjointEdges σ (by simp [σ, hd])
  rw [Fintype.card_fin] at hm
  let t := s ∪ s.image σ
  have ht : t.card = 2 * s.card := by
    unfold t
    rw [card_union_of_disjoint hs, card_image_of_injective _ σ.injective, two_mul]
  have hle := t.card_le_univ
  rw [ht, Fintype.card_fin] at hle
  refine ⟨s.card, hm, hle, ?_⟩
  let code : missingPair p d → (↥s → {q : Fin b × Fin b // q ≠ p}) × (↥tᶜ → Fin b) :=
    fun a => (fun i => ⟨(a.val i, a.val (σ i)), a.property.2 i⟩, fun i => a.val i)
  have hinj : Function.Injective code := by
    intro a a' h
    have he (i : ↥s) : (a.val i, a.val (σ i)) = (a'.val i, a'.val (σ i)) :=
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ t
    · rcases mem_union.mp hi with h1 | h2
      · exact (Prod.mk.inj (he ⟨i, h1⟩)).1
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h2
        exact (Prod.mk.inj (he ⟨j, hj⟩)).2
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_compl.mpr hi⟩
  have hp : Fintype.card {q : Fin b × Fin b // q ≠ p} = b ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl (· = p), Fintype.card_subtype_eq, Fintype.card_prod,
      Fintype.card_fin, sq]
  have h := Fintype.card_le_of_injective code hinj
  rw [Set.fintypeCard_eq_ncard, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, hp, Fintype.card_coe, Fintype.card_coe, card_compl, ht,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

private lemma missingPair_union_bound {b : ℕ} (hb : 2 ≤ b) (p : Fin b × Fin b) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (m : ℕ) [NeZero m],
      ((⋃ d : Fin m, missingPair p d).ncard : ℝ) ≤ m * r ^ m * (b : ℝ) ^ m := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (1 : ℝ) < (b : ℝ) ^ 2 := by nlinarith
  let q := ((b : ℝ) ^ 2 - 1) / (b : ℝ) ^ 2
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq' : q < 1 := (div_lt_one (by linarith : 0 < (b : ℝ) ^ 2)).mpr (by linarith)
  let r := q ^ (1 / 3 : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨r, hr, Real.rpow_lt_one hq.le hq' (by norm_num), ?_⟩
  intro m hm
  refine le_trans (Nat.cast_le.mpr (Set.ncard_iUnion_le_of_fintype (missingPair (m := m) p))) ?_
  rw [Nat.cast_sum, mul_assoc]
  suffices ∀ d : Fin m, ((missingPair p d).ncard : ℝ) ≤ r ^ m * (b : ℝ) ^ m by
    simpa using sum_le_sum (s := univ) (fun d _ => this d)
  intro d
  by_cases hd : d = 0
  · have hempty : missingPair p d = ∅ := by simp [missingPair, hd]
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨k, hk, hk', hcard⟩ := missingPair_bound p d hd
  have hpow : q ^ k ≤ r ^ m := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq'.le (by
      have : (m : ℝ) ≤ 3 * k := by exact_mod_cast hk
      linarith)
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by nlinarith : 1 ≤ b ^ 2),
    Nat.cast_pow, Nat.cast_one, Nat.cast_pow]
  calc
    _ = q ^ k * (b : ℝ) ^ m := by
      rw [show (b : ℝ) ^ 2 - 1 = q * (b : ℝ) ^ 2 from (div_mul_cancel₀ _ (by linarith)).symm,
        mul_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.add_sub_of_le hk']
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

private lemma maxMinMul_eq_iff {f g h : ℕ → ℕ} : maxMinMul g h = f ↔
    (∀ i j, min (g i) (h j) ≤ f (i + j)) ∧
    ∀ k, ∃ i j, i + j = k ∧ f k ≤ min (g i) (h j) := by
  constructor
  · rintro rfl
    constructor
    · intro i j
      exact le_sup (f := fun p : ℕ × ℕ => min (g p.1) (h p.2))
        (show (i, j) ∈ antidiagonal (i + j) from mem_antidiagonal.mpr rfl)
    · intro k
      obtain ⟨⟨i, j⟩, hmem, heq⟩ := exists_mem_eq_sup (antidiagonal k)
        ⟨(0, k), mem_antidiagonal.mpr (zero_add k)⟩ (fun p => min (g p.1) (h p.2))
      exact ⟨i, j, mem_antidiagonal.mp hmem, heq.le⟩
  · rintro ⟨h₁, h₂⟩
    funext k
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      exact (mem_antidiagonal.mp hp) ▸ h₁ p.1 p.2
    · obtain ⟨i, j, hij, hk⟩ := h₂ k
      exact hk.trans (le_sup (f := fun p : ℕ × ℕ => min (g p.1) (h p.2))
        (show (i, j) ∈ antidiagonal k from mem_antidiagonal.mpr hij))

private def capDigits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (g : ℕ → ℕ) : Fin (n + 1) → Fin b :=
  fun i => ⟨min (g i) (b - 1), by omega⟩

private lemma capDigits_product {b n : ℕ} (hb : 2 ≤ b) {a : Fin (n + 1) → Fin b}
    {g h : ℕ → ℕ} (he : maxMinMul g h = digitSeq a) :
    maxMinMul (digitSeq (capDigits hb n g)) (digitSeq (capDigits hb n h)) = digitSeq a := by
  obtain ⟨hub, hhit⟩ := maxMinMul_eq_iff.mp he
  have hle (u : ℕ → ℕ) (i : ℕ) : digitSeq (capDigits hb n u) i ≤ u i := by
    unfold digitSeq capDigits
    split <;> simp
  refine maxMinMul_eq_iff.mpr ⟨fun i j => (min_le_min (hle g i) (hle h j)).trans (hub i j), ?_⟩
  intro k
  obtain ⟨i, j, hij, hk⟩ := hhit k
  refine ⟨i, j, hij, ?_⟩
  by_cases hkn : k < n + 1
  · have hi : i < n + 1 := by omega
    have hj : j < n + 1 := by omega
    simp only [digitSeq, capDigits, dite_eq_left hkn, dite_eq_left hi, dite_eq_left hj] at hk ⊢
    have := (a ⟨k, hkn⟩).isLt
    omega
  · rw [digitSeq_of_le a (le_of_not_gt hkn)]
    exact Nat.zero_le _

open scoped Fin.NatCast in
private lemma two_large_digits {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    {a : Fin (n + 1) → Fin b}
    (hp : ∀ d : Fin (n + 1), d ≠ 0 → ∃ k, (a k).val = b / 2 ∧ (a (k + d)).val = 0)
    {g h : ℕ → ℕ} (he : maxMinMul g h = digitSeq a) (hg : ¬ IsMaxMinMonomial g) :
    2 ≤ lunarLevelCount (b / 2) (capDigits hb n g) := by
  obtain ⟨hub, hhit⟩ := maxMinMul_eq_iff.mp he
  have hit (k : Fin (n + 1)) (hk : (a k).val = b / 2) :
      ∃ i j : ℕ, i + j = k.val ∧ b / 2 ≤ g i ∧ b / 2 ≤ h j := by
    obtain ⟨i, j, hij, hle⟩ := hhit k.val
    simp only [digitSeq, dite_eq_left k.isLt, hk, le_min_iff] at hle
    exact ⟨i, j, hij, hle⟩
  have pos {i j : ℕ} (hi : g i ≠ 0) (hj : h j ≠ 0) :
      i + j < n + 1 ∧ (a ((i + j : ℕ) : Fin (n + 1))).val ≠ 0 := by
    have hpos : 0 < digitSeq a (i + j) := lt_of_lt_of_le (by omega) (hub i j)
    have hij : i + j < n + 1 := by
      by_contra! hge
      rw [digitSeq_of_le _ hge] at hpos
      exact lt_irrefl _ hpos
    exact ⟨hij, by simpa [digitSeq, hij, Fin.natCast_eq_mk hij] using hpos.ne'⟩
  -- Choose a large digit at i and a different positive digit at u in the first factor.
  obtain ⟨k, hk, _⟩ := hp (Fin.last n) (by simp [Fin.ext_iff]; omega)
  obtain ⟨i, j, hij, hi, hj⟩ := hit k hk
  obtain ⟨u, hu, hui⟩ : ∃ u, g u ≠ 0 ∧ u ≠ i := by
    by_contra! hsingle
    exact hg ⟨i, fun u => ⟨hsingle u, fun e => by rw [e]; omega⟩⟩
  have hu' : u < n + 1 := by
    have := (pos hu (j := j) (by omega)).1
    omega
  have hi' : i < n + 1 := by omega
  let d : Fin (n + 1) := (u : Fin (n + 1)) - i
  have hd : d ≠ 0 := sub_ne_zero.mpr (by
    rw [Fin.natCast_eq_mk hu', Fin.natCast_eq_mk hi']
    exact fun e => hui (congrArg Fin.val e))
  -- A product digit followed by zero at shift u - i cannot have come from i.
  obtain ⟨l, hl, hl0⟩ := hp d hd
  obtain ⟨v, w, hvw, hv, hw⟩ := hit l hl
  have hne : i ≠ v := by
    rintro rfl
    have hshift : l + d = ((u + w : ℕ) : Fin (n + 1)) := by
      have heq : (i : Fin (n + 1)) + w = l := by rw [← Nat.cast_add, hvw, Fin.cast_val_eq_self]
      rw [← heq, Nat.cast_add]
      unfold d
      abel
    rw [hshift] at hl0
    exact (pos hu (j := w) (by omega)).2 hl0
  refine one_lt_card.mpr ⟨⟨i, hi'⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
    ⟨v, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, fun e => hne (congrArg Fin.val e)⟩ <;>
    simp only [capDigits] <;> omega

private lemma exceptional_subset {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (p : Fin b × Fin b) (h₁ : p.1.val = b / 2) (h₂ : p.2.val = 0) :
    {a : Fin (n + 1) → Fin b | ¬ IsMaxMinIndecomposable (digitSeq a)} ⊆
      lunarLevelDecomposableSet b n ∪ ⋃ d : Fin (n + 1), missingPair p d := by
  intro a ha
  refine or_iff_not_imp_right.mpr fun havoid => ?_
  have hp (d : Fin (n + 1)) (hd : d ≠ 0) :
      ∃ k, (a k).val = b / 2 ∧ (a (k + d)).val = 0 := by
    by_contra h
    refine havoid (Set.mem_iUnion.mpr ⟨d, hd, fun i e => h ⟨i, ?_, ?_⟩⟩)
    · exact (congrArg (fun q : Fin b × Fin b => q.1.val) e).trans h₁
    · exact (congrArg (fun q : Fin b × Fin b => q.2.val) e).trans h₂
  change ¬ ∀ g h, maxMinMul g h = digitSeq a → IsMaxMinMonomial g ∨ IsMaxMinMonomial h at ha
  push Not at ha
  obtain ⟨g, h, he, hg, hh⟩ := ha
  have he' : maxMinMul h g = digitSeq a := by
    obtain ⟨hub, hhit⟩ := maxMinMul_eq_iff.mp he
    refine maxMinMul_eq_iff.mpr ⟨fun i j => ?_, fun k => ?_⟩
    · rw [min_comm, add_comm i j]
      exact hub j i
    · obtain ⟨i, j, hij, hle⟩ := hhit k
      exact ⟨j, i, (add_comm j i).trans hij, hle.trans_eq (min_comm _ _)⟩
  exact ⟨capDigits hb n g, capDigits hb n h, two_large_digits hb hn hp he hg,
    two_large_digits hb hn hp he' hh, capDigits_product hb he⟩

-- With deviation x^(3/4), the exponential in the extremal bound decays at least as
-- fast as exp(-√x/12) for x ≥ 1.
private lemma extremal_decay :
    Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ (3 / 4 : ℝ)) ^ 2 / (4 * (x + 2))))
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1 / 12) (by norm_num)).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hsq : (x ^ (3 / 4 : ℝ)) ^ 2 = x * x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, show (3 / 4 : ℝ) * (↑(2 : ℕ)) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx0, Real.rpow_one]
  simp only [Function.comp_apply, ← Real.rpow_mul hx0.le, hsq]
  rw [show (1 / 2 : ℝ) * 4 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Real.rpow_nonneg hx0.le (1 / 2))]

-- The logarithm of the nonextremal level bound, after dividing out the number of
-- strings and then dividing the logarithm by x, tends to -log 2 / 3.
private lemma level_decay :
    Tendsto (fun x : ℝ => x ^ (2 * x ^ (3 / 4 : ℝ) + 4) *
      (2 : ℝ) ^ (x ^ (3 / 4 : ℝ) / 2 - x / 3)) atTop (𝓝 0) := by
  have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h₃ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).inv_tendsto_atTop
  have h := ((h₁.const_mul 2).add (h₂.const_mul 4)).add
    (((h₃.div_const 2).sub_const (1 / 3)).mul_const (Real.log 2))
  have hneg := tendsto_id.atTop_mul_neg (by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith) h
  refine (Real.tendsto_exp_atBot.comp hneg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have he : x ^ (3 / 4 : ℝ) = x / x ^ (1 / 4 : ℝ) := by
    rw [eq_div_iff (by positivity), ← Real.rpow_add hx]
    norm_num
  simp only [Function.comp_apply, id_eq, Pi.inv_apply]
  rw [Real.rpow_def_of_pos hx (2 * x ^ (3 / 4 : ℝ) + 4),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, he]
  congr 1
  field_simp

-- Normalize by b^n, a lower bound on the number of degree-n strings.
private lemma exceptional_density {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ =>
      ({a : Fin (n + 1) → Fin b | ¬ IsMaxMinIndecomposable (digitSeq a)}.ncard : ℝ) /
        (b : ℝ) ^ n) atTop (𝓝 0) := by
  let p : Fin b × Fin b := (⟨b / 2, by omega⟩, ⟨0, by omega⟩)
  obtain ⟨r, hr, hr', hM⟩ := missingPair_union_bound hb p
  obtain ⟨C, _, hH⟩ := lunarHoeffdingExtremalSet_ncard_le hb
  have h₁ := (extremal_decay.comp tendsto_natCast_atTop_atTop).const_mul C
  have h₂ := (level_decay.comp tendsto_natCast_atTop_atTop).mul_const (b : ℝ)
  have h₃ := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').comp
    (tendsto_add_atTop_nat 1)).mul_const (b : ℝ)
  have hsum := (h₁.add h₂).add h₃
  simp only [Function.comp_apply, pow_one, zero_mul, mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let d := (n : ℝ) ^ (3 / 4 : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < d := by unfold d; positivity
  let H := lunarHoeffdingExtremalSet b n d
  let D := lunarLevelDecomposableSet b n
  let M := ⋃ i : Fin (n + 1), missingPair p i
  let A := {a : Fin (n + 1) → Fin b | ¬ IsMaxMinIndecomposable (digitSeq a)}
  have hsub : A ⊆ H ∪ (D \ H) ∪ M := by
    intro a ha
    rcases exceptional_subset hb hn p rfl rfl ha with h | h
    · by_cases he : a ∈ H
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr ⟨h, he⟩)
    · exact Or.inr h
  have hc : A.ncard ≤ H.ncard + (D \ H).ncard + M.ncard :=
    (Set.ncard_le_ncard hsub).trans <| (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  rw [div_le_iff₀ (by positivity)]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_add]
  refine (add_le_add (add_le_add (hH n hn d hd)
    (lunarLevelDecomposableSet_diff_ncard_le hb n hd)) (hM (n + 1))).trans_eq ?_
  rw [pow_succ]
  unfold d
  ring

/-- **Almost all max-min polynomials are indecomposable.** Fix an integer $b \ge 2$. For each
$n$, among the polynomials of degree $n$ with coefficients in $\mathcal{B}_b = \{0, \dots, b - 1\}$,
that is, coefficient strings $(a_0, \dots, a_n)$ with $a_n \ne 0$, the proportion of those that
are indecomposable over the max-min semiring tends to $1$ as $n \to \infty$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7, Theorem 11
(`jis-2025-25.2.7-thm-11`). -/
public theorem maxMin_indecomposable_density {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ =>
      ({a : Fin (n + 1) → Fin b | digitSeq a n ≠ 0 ∧ IsMaxMinIndecomposable (digitSeq a)}.ncard
          : ℝ) /
        ({a : Fin (n + 1) → Fin b | digitSeq a n ≠ 0}.ncard : ℝ))
      atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (exceptional_density hb)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    let S := {a : Fin (n + 1) → Fin b | digitSeq a n ≠ 0}
    let T := {a : Fin (n + 1) → Fin b |
      digitSeq a n ≠ 0 ∧ IsMaxMinIndecomposable (digitSeq a)}
    have hTS : T ⊆ S := fun _ h => h.1
    have hcount : b ^ n ≤ S.ncard := by
      let one : Fin b := ⟨1, hb⟩
      have hinj := Fin.snoc_left_injective (α := fun _ : Fin (n + 1) => Fin b) one
      have h := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := S) _
        (fun a _ => by
          change digitSeq (Fin.snoc (α := fun _ => Fin b) a one) n ≠ 0
          rw [digitSeq, dite_eq_left (Nat.lt_succ_self n)]
          change (Fin.snoc (α := fun _ => Fin b) a one (Fin.last n)).val ≠ 0
          rw [Fin.snoc_last]
          exact Nat.one_ne_zero) hinj.injOn
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun] using h
    have hpos : 0 < (b : ℝ) ^ n := pow_pos (by exact_mod_cast (show 0 < b by omega)) _
    have hle : (b : ℝ) ^ n ≤ S.ncard := by exact_mod_cast hcount
    have htotal : ((S \ T).ncard : ℝ) + T.ncard = S.ncard := by
      exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset hTS
    have hsub : S \ T ⊆ {a | ¬ IsMaxMinIndecomposable (digitSeq a)} :=
      fun _ h hi => h.2 ⟨h.1, hi⟩
    rw [sub_le_comm]
    calc
      _ = ((S \ T).ncard : ℝ) / S.ncard := by
        rw [← sub_eq_iff_eq_add.mpr htotal.symm, sub_div, div_self (hpos.trans_le hle).ne']
      _ ≤ _ := div_le_div₀ (by positivity) (Nat.cast_le.mpr (Set.ncard_le_ncard hsub)) hpos hle
  · filter_upwards with n
    apply div_le_one_of_le₀ _ (by positivity)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard fun _ h => h.1)

end MetaMathlibExt
