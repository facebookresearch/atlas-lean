/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import MathlibExt.NumberTheory.Digits.ZeckendorfClosureUnitReduction
public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq

/-!
# Points where the Zeckendorf ratio is not differentiable

For a periodic Zeckendorf pair `L`, `L'` with fundamental sequences `Q`, `Q'`, the function
`zeckendorfDeltaStar L L' Q Q'` has no derivative at the evaluation at `Q'` of any member of
`lStarClosure L`. This is `not_differentiableAt_zeckendorfDeltaStar`.

The private predicate `Admissible L x` compares each digit of `x` with the digit of the maximal
block of `L` that is open there. It holds on `lStarClosure L`, it passes from `L` to `L'`, and a
nonzero word with finitely many nonzero digits that satisfies it lies in `lStarCollection L`.
-/

namespace MetaMathlibExt

open Finset Filter Topology

namespace ZeckendorfDeltaStar

section Words

variable {L L' : List ℕ} {x y : ℕ → ℕ} {i m n : ℕ}

/-- The digit at `i` of the maximal block open after the first `i` digits of `x`. -/
private def cap (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  maxLStarBlock L (blockStartAfter L x i) i

/-- No digit of `x` exceeds the digit of the open maximal block. -/
private def Admissible (L : List ℕ) (x : ℕ → ℕ) : Prop := ∀ i, x i ≤ cap L x i

private theorem start_le (L : List ℕ) (x : ℕ → ℕ) (i : ℕ) : blockStartAfter L x i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [blockStartAfter]; split <;> omega

-- Between the start of the open block and `i`, the start is unchanged and `x` follows the block.
private theorem run (L : List ℕ) (x : ℕ → ℕ) (i j : ℕ) (hj : blockStartAfter L x i ≤ j)
    (hji : j < i) : blockStartAfter L x j = blockStartAfter L x i ∧
      x j = maxLStarBlock L (blockStartAfter L x i) j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [blockStartAfter] at hj ⊢
    split at hj
    · rename_i h
      rw [ite_eq_left h]
      rcases (Nat.le_of_lt_succ hji).eq_or_lt with rfl | hlt
      · exact ⟨rfl, h⟩
      · exact ih hj hlt
    · omega

private theorem start_congr {s : ℕ} (hs : blockStartAfter L x s = blockStartAfter L y s)
    (hi : s ≤ i) (h : ∀ j, s ≤ j → j < i → x j = y j) :
    blockStartAfter L x i = blockStartAfter L y i := by
  induction i, hi using Nat.le_induction with
  | base => exact hs
  | succ i hi ih =>
    rw [blockStartAfter, blockStartAfter, h i hi (Nat.lt_succ_self i),
      ih fun j hj hji => h j hj (hji.trans (Nat.lt_succ_self i))]

private theorem start_of_zero (he : L.getD 0 0 ≠ 0) (h : ∀ j < m, x j = 0) :
    blockStartAfter L x m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockStartAfter, ih fun j hj => h j (hj.trans (Nat.lt_succ_self m)),
      h m (Nat.lt_succ_self m), ite_eq_right]
    rw [maxLStarBlock_of_le le_rfl]
    simpa using he.symm

private theorem start_shift (hm : blockStartAfter L x m = m) (i : ℕ) :
    blockStartAfter L (fun j => x (j + m)) i + m = blockStartAfter L x (i + m) := by
  induction i with
  | zero => simpa [blockStartAfter] using hm.symm
  | succ i ih =>
    have hb (s : ℕ) : maxLStarBlock L (s + m) (i + m) = maxLStarBlock L s i := by
      simp [maxLStarBlock, show i + m - (s + m) = i - s by omega]
    rw [show i + 1 + m = i + m + 1 by omega, blockStartAfter, blockStartAfter, ← ih, hb]
    split <;> omega

private theorem Admissible.shift (hx : Admissible L x) (hm : blockStartAfter L x m = m) :
    Admissible L fun j => x (j + m) := by
  intro i
  have h := hx (i + m)
  rw [cap, ← start_shift hm] at h
  simpa [cap, maxLStarBlock, show ∀ s, i + m - (s + m) = i - s by omega] using h

-- Mirrors the private lemma `closure_valid` in
-- `ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq`.
private theorem admissible_of_mem_lStarClosure (he : L.getD 0 0 ≠ 0) (hx : x ∈ lStarClosure L) :
    Admissible L x := by
  have key {I : Set (ℕ × ℕ)} {y : ℕ → ℕ} (h : IsLStarBlockSum L I y) : Admissible L y := by
    intro i
    by_cases hi : ∃ p ∈ I, i ∈ Set.Icc p.1 p.2
    · obtain ⟨p, hp, hpi⟩ := hi
      rw [cap, (blockStartAfter_eq_of_isLStarBlockSum he h i).1 p hp hpi]
      rcases hpi.2.eq_or_lt with rfl | hlt
      · exact (h.2.2.1 p hp).2.le
      · exact ((h.2.2.1 p hp).1 i hpi.1 hlt).le
    · push Not at hi
      rw [h.2.2.2 i hi]
      exact Nat.zero_le _
  rcases hx with ⟨-, I, hI⟩ | ⟨b, I, hI, hIb, htail⟩
  · exact key hI
  have heq (i : ℕ) (hi : i ≤ b) : blockStartAfter L x i =
      blockStartAfter L (fun j => if j < b then x j else 0) i :=
    blockStartAfter_congr i fun j hj => (ite_eq_left (hj.trans_le hi)).symm
  intro i
  rcases lt_or_ge i b with hi | hi
  · simpa [cap, heq i hi.le, hi] using key hI i
  · have hs : blockStartAfter L x i = b := by
      induction i, hi using Nat.le_induction with
      | base =>
        exact (heq b le_rfl).trans ((blockStartAfter_eq_of_isLStarBlockSum he hI b).2
          fun p hp hi => (hIb p hp).not_ge hi.2)
      | succ i hi ih => rw [blockStartAfter, ih, ite_eq_left (htail i hi)]
    rw [cap, hs, htail i hi]

-- If all later caps vanished, the open block would never end, yet it repeats the head of `L`.
private theorem Admissible.exists_cap_ne_zero (hx : Admissible L x) (hL : 0 < L.length)
    (he : L.getD 0 0 ≠ 0) (n : ℕ) : ∃ k ≥ n, cap L x k ≠ 0 := by
  by_contra! h
  have hs (k : ℕ) (hk : n ≤ k) : blockStartAfter L x k = blockStartAfter L x n := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [blockStartAfter, ite_eq_left, ih]
      exact (Nat.le_zero.mp ((hx k).trans (h k hk).le)).trans (h k hk).symm
  have hn : n ≤ blockStartAfter L x n + L.length * n :=
    (Nat.le_mul_of_pos_left n hL).trans (Nat.le_add_left _ _)
  have h0 := h _ hn
  rw [cap, hs _ hn, maxLStarBlock_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    Nat.mul_mod_right] at h0
  exact he h0

-- The blocks are the intervals from the open start to each digit below its cap. Mirrors the
-- private lemma `blocks_of_admissible` in `ZeckendorfRealExpansion`.
private theorem Admissible.mem_lStarCollection (hx : Admissible L x) (hL : 0 < L.length)
    (he : L.getD 0 0 ≠ 0) (hx0 : x ≠ 0) (hfin : ∀ i, n < i → x i = 0) :
    x ∈ lStarCollection L := by
  classical
  have hsep {k k' : ℕ} (hk : x k < cap L x k) (h : k < k') : k < blockStartAfter L x k' := by
    by_contra! hle
    exact hk.ne (by rw [cap, (run L x k' k hle h).1]; exact (run L x k' k hle h).2)
  refine ⟨hx0, {p | p.1 = blockStartAfter L x p.2 ∧ x p.2 < cap L x p.2}, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, k⟩ ⟨hs, -⟩
    exact hs.trans_le (start_le L x k)
  · rintro ⟨s, k⟩ ⟨hs, hk⟩ ⟨s', k'⟩ ⟨hs', hk'⟩ hne
    refine Set.disjoint_left.mpr fun j hj hj' => ?_
    simp only [Set.mem_Icc] at hs hk hs' hk' hj hj'
    rcases lt_trichotomy k k' with h | rfl | h
    · have := hsep hk h
      omega
    · exact hne (by rw [hs, hs'])
    · have := hsep hk' h
      omega
  · rintro ⟨s, k⟩ ⟨hs, hk⟩
    simp only at hs hk
    subst hs
    exact ⟨fun j hj hjk => (run L x k j hj hjk).2, hk⟩
  · intro i hi
    have hstop : ∃ k, i ≤ k ∧ x k < cap L x k := by
      obtain ⟨k, hk, hck⟩ := hx.exists_cap_ne_zero hL he (max i (n + 1))
      exact ⟨k, by omega, by rw [hfin k (by omega)]; exact Nat.pos_of_ne_zero hck⟩
    obtain ⟨hik, hk⟩ := Nat.find_spec hstop
    set k := Nat.find hstop
    have hs (j : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
        blockStartAfter L x j = blockStartAfter L x i := by
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j hij ih =>
        rw [blockStartAfter, ite_eq_left, ih (by omega)]
        exact (hx j).eq_of_not_lt fun h => Nat.find_min hstop hjk ⟨hij, h⟩
    exact (hi (blockStartAfter L x k, k) ⟨rfl, hk⟩
      ⟨(hs k hik le_rfl).trans_le (start_le L x i), hik⟩).elim

private theorem Admissible.of_pair (hp : IsPeriodicZeckendorfPair L L') (hx : Admissible L x) :
    Admissible L' x := by
  have hL := hp.two_le_length
  -- Along a maximal block of `L`, the digits stay below those of the open block of `L'`.
  have key {s i : ℕ} (hsi : s ≤ i) (hs : blockStartAfter L' x s = s)
      (h : ∀ j, s ≤ j → j < i → x j = maxLStarBlock L s j) :
      maxLStarBlock L s i ≤ cap L' x i := by
    have hN : i + 1 ≤ L.length * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
    let b := s + L.length * (i + 1)
    have hib : i < b := by omega
    let ζ : ℕ → ℕ := fun j => if j < b then maxLStarBlock L s j else 0
    have hζ : IsProperLStarBlock L ζ s b := by
      refine ⟨by omega, fun j hj => ite_eq_left hj, ?_, fun j hj => ite_eq_right (by omega)⟩
      simpa [ζ, b, maxLStarBlock_of_le] using Nat.pos_of_ne_zero hp.head_ne_zero
    have hζ0 : ζ ≠ 0 := fun h0 => hp.head_ne_zero (by
      simpa [ζ, maxLStarBlock_of_le, show s < b by omega] using congrFun h0 s)
    obtain ⟨I, hI, -⟩ := exists_lStarBlockSum_of_properLStarBlock L L' hL hp.head_ne_zero
      hp.two_le_length' hp.head_ne_zero' hp.ssubset hζ hζ0
    have hst : blockStartAfter L' ζ i = blockStartAfter L' x i :=
      start_congr ((start_of_zero hp.head_ne_zero' fun j hj => by
        simp [ζ, maxLStarBlock_of_lt hj]).trans hs.symm) hsi fun j hj hji => by
          simp [ζ, hji.trans hib, h j hj hji]
    simpa [cap, hst, ζ, hib] using
      admissible_of_mem_lStarClosure hp.head_ne_zero' (Or.inl ⟨hζ0, I, hI⟩) i
  have hrun (i : ℕ) :
      blockStartAfter L' x (blockStartAfter L x i) = blockStartAfter L x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      by_cases h : x i = maxLStarBlock L (blockStartAfter L x i) i
      · rwa [show blockStartAfter L x (i + 1) = blockStartAfter L x i from ite_eq_left h]
      · rw [show blockStartAfter L x (i + 1) = i + 1 from ite_eq_right h, blockStartAfter,
          ite_eq_right]
        exact (((hx i).lt_of_ne h).trans_le
          (key (start_le L x i) ih fun j hj hji => (run L x i j hj hji).2)).ne
  exact fun i => (hx i).trans
    (key (start_le L x i) (hrun i) fun j hj hji => (run L x i j hj hji).2)

/-- The digits of `x` below `n`, the digit `d` at `n`, and zeros above `n`. -/
private def cut (x : ℕ → ℕ) (n d i : ℕ) : ℕ := if i < n then x i else if i = n then d else 0

private theorem Admissible.cut_of_le (hx : Admissible L x) {d : ℕ} (hd : d ≤ cap L x n) :
    Admissible L (cut x n d) := by
  intro i
  have hs (hi : i ≤ n) : blockStartAfter L (cut x n d) i = blockStartAfter L x i :=
    blockStartAfter_congr i fun j hj => ite_eq_left (hj.trans_le hi)
  rcases lt_trichotomy i n with hi | rfl | hi
  · simpa [cap, hs hi.le, cut, hi] using hx i
  · simpa [cap, hs le_rfl, cut] using hd
  · simp [cut, hi.not_gt, hi.ne']

private theorem cut_of_gt {d : ℕ} (hi : n < i) : cut x n d i = 0 := by
  simp [cut, hi.not_gt, hi.ne']

end Words

section Values

variable {L L' : List ℕ} {Q Q' : ℕ → ℝ} {x : ℕ → ℕ} {m n : ℕ}

private theorem eval_cut (Q : ℕ → ℝ) (x : ℕ → ℕ) (n d : ℕ) :
    zeckendorfRealEval Q (cut x n d) = ∑ i ∈ range n, (x i : ℝ) * Q i + d * Q n := by
  rw [zeckendorfRealEval, tsum_eq_sum (s := range (n + 1)), sum_range_succ]
  · congr 1
    · exact sum_congr rfl fun k hk => by rw [cut, ite_eq_left (mem_range.mp hk)]
    · simp [cut]
  · intro k hk
    rw [cut_of_gt (by simpa using hk), Nat.cast_zero, zero_mul]

private theorem eval_shift (hQ : ∀ k, Q k = Q 0 ^ (k + 1)) (h : ∀ i < m, x i = 0) :
    zeckendorfRealEval Q x = Q 0 ^ m * zeckendorfRealEval Q fun i => x (i + m) := by
  have hsupp : Function.support (fun k => (x k : ℝ) * Q k) ⊆ Set.range (· + m) := fun k hk =>
    ⟨k - m, Nat.sub_add_cancel (le_of_not_gt fun hkm => hk (by simp [h k hkm]))⟩
  rw [zeckendorfRealEval, zeckendorfRealEval, ← (add_left_injective m).tsum_eq hsupp,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hQ (k + m), hQ k]
  ring

/-- A bounded word has a convergent evaluation, and cutting it at `n`, with a digit `0` or `1`
there, moves its value by at most a constant times `Q 0 ^ n`. -/
private theorem exists_eval_cut_near (h0 : 0 < Q 0) (h1 : Q 0 < 1)
    (hQ : ∀ k, Q k = Q 0 ^ (k + 1)) {D : ℕ} (hD : ∀ i, x i ≤ D) :
    (Summable fun i => (x i : ℝ) * Q i) ∧ ∃ K, ∀ n d, d ≤ 1 →
      |zeckendorfRealEval Q (cut x n d) - zeckendorfRealEval Q x| ≤ K * Q 0 ^ n := by
  have hpos (i : ℕ) : 0 < Q i := (pow_pos h0 (i + 1)).trans_eq (hQ i).symm
  have hs : Summable fun i => (D : ℝ) * Q i :=
    ((summable_congr fun i => (hQ i).trans (pow_succ _ _)).mpr
      ((summable_geometric_of_lt_one h0.le h1).mul_right _)).mul_left _
  have hnn (y : ℕ → ℕ) (i : ℕ) : 0 ≤ (y i : ℝ) * Q i := mul_nonneg (Nat.cast_nonneg _) (hpos i).le
  have hle (n i : ℕ) : (x (i + n) : ℝ) * Q i ≤ D * Q i :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD _)) (hpos i).le
  have hsum (n : ℕ) : Summable fun i => (x (i + n) : ℝ) * Q i :=
    hs.of_nonneg_of_le (hnn fun i => x (i + n)) (hle n)
  refine ⟨hsum 0, ∑' i, (D : ℝ) * Q i + 1, fun n d hd => ?_⟩
  have hqn := pow_pos h0 n
  have hsplit : zeckendorfRealEval Q x = ∑ i ∈ range n, (x i : ℝ) * Q i +
      Q 0 ^ n * ∑' i, (x (i + n) : ℝ) * Q i := by
    have h := (hsum 0).sum_add_tsum_nat_add n
    simp only [add_zero] at h
    rw [zeckendorfRealEval, ← h, ← tsum_mul_left]
    refine congrArg _ (tsum_congr fun i => ?_)
    rw [hQ (i + n), hQ i]
    ring
  have hT := mul_le_mul_of_nonneg_left ((hsum n).tsum_le_tsum (hle n) hs) hqn.le
  have hT0 : 0 ≤ Q 0 ^ n * ∑' i, (x (i + n) : ℝ) * Q i :=
    mul_nonneg hqn.le (tsum_nonneg (hnn fun i => x (i + n)))
  have hd1 : (d : ℝ) * Q n ≤ Q 0 ^ n := by
    rw [hQ n, pow_succ]
    exact (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hd)).trans
      (mul_le_of_le_one_right hqn.le h1.le)
  rw [eval_cut, hsplit, add_sub_add_left_eq_sub, abs_le]
  constructor <;> linarith [hnn (fun _ => d) n]

/-- For a nonzero admissible word with finitely many nonzero digits and value `t` at `Q'`, the
product of `δ*` at `t` and `t ^ γ` is the value of the word at `Q`. -/
private theorem deltaStar_mul_rpow (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    (hx : Admissible L x) (hx0 : x ≠ 0) (hfin : ∀ i, n < i → x i = 0) :
    zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' x) *
      zeckendorfRealEval Q' x ^ Real.logb (Q' 0) (Q 0) = zeckendorfRealEval Q x := by
  classical
  obtain ⟨ha, -⟩ := hQ.mem_Ioo 0
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hL := hp.two_le_length
  have hL' := hp.two_le_length'
  have hgeom := hQ.eq_pow hL hp.head_ne_zero
  have hgeom' := hQ'.eq_pow hL' hp.head_ne_zero'
  obtain ⟨ht0, ht1⟩ := hQ'.bijOn.mapsTo
    ((hx.of_pair hp).mem_lStarCollection (by omega) hp.head_ne_zero' hx0 hfin)
  set t := zeckendorfRealEval Q' x with ht
  have h : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ t ∧ t < Q' 0 ^ m := by
    have hex : ∃ m : ℕ, Q' 0 ^ (m + 1) ≤ t := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht0 hb'
      exact ⟨k, (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ k)).trans hk.le⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rwa [h0, pow_zero]
    · have hmin := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega, not_le] at hmin
  -- The digits below the chosen scale vanish. Shifting them away gives a word in both collections,
  -- which barred reversal fixes.
  have hzero (i : ℕ) (hi : i < h.choose) : x i = 0 := by
    by_contra hne
    have hs : Summable fun k => (x k : ℝ) * Q' k :=
      summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => by
        simp [hfin k (by simpa using hk)]
    have hi' : Q' i ≤ t := by
      refine le_trans ?_ (hs.le_tsum i fun k _ => mul_nonneg (Nat.cast_nonneg _) (hQ'.pos k).le)
      exact le_mul_of_one_le_left (hQ'.pos i).le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    rw [hgeom' i] at hi'
    exact (h.choose_spec.2.trans_le (pow_le_pow_of_le_one hb.le hb'.le hi)).not_ge hi'
  set m := h.choose
  let z : ℕ → ℕ := fun i => x (i + m)
  have hz : Admissible L z := hx.shift (start_of_zero hp.head_ne_zero hzero)
  have hz0 : z ≠ 0 := fun h0 => hx0 (funext fun i => by
    rcases lt_or_ge i m with hi | hi
    · exact hzero i hi
    · simpa [z, Nat.sub_add_cancel hi] using congrFun h0 (i - m))
  have hzfin (i : ℕ) (hi : n < i) : z i = 0 := hfin _ (by omega)
  have hzmem := (hz.of_pair hp).mem_lStarCollection (by omega) hp.head_ne_zero' hz0 hzfin
  have hrev : zeckendorfRevBar L z = z := (mem_lStarClosure_iff_zeckendorfRevBar_eq hp hzmem).mp
    (Or.inl (hz.mem_lStarCollection (by omega) hp.head_ne_zero hz0 hzfin))
  have hbm : 0 < Q' 0 ^ m := pow_pos hb m
  have htz : t / Q' 0 ^ m = zeckendorfRealEval Q' z := by
    rw [ht, eval_shift hgeom' hzero, mul_div_cancel_left₀ _ hbm.ne']
  have hex : ∃ η ∈ lStarCollection L', zeckendorfRealEval Q' η = t / Q' 0 ^ m :=
    ⟨z, hzmem, htz.symm⟩
  have hη : hex.choose = z :=
    hQ'.bijOn.injOn hex.choose_spec.1 hzmem (hex.choose_spec.2.trans htz)
  have hpow : (Q' 0 ^ m) ^ Real.logb (Q' 0) (Q 0) = Q 0 ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, mul_comm, Real.rpow_mul hb.le,
      Real.rpow_logb hb hb'.ne ha, Real.rpow_natCast]
  rw [zeckendorfDeltaStar, dite_eq_left h, zeckendorfDeltaStarOne, dite_eq_left hex, hη, hrev,
    Real.div_rpow ht0.le hbm.le, hpow, eval_shift hgeom hzero, div_div_eq_mul_div,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 _).ne', mul_comm]

/-- The larger collection has the smaller first weight. This restates the private lemma
`first_weight_lt` of `ZeckendorfDeltaStar`, with a proof from
`zeckendorfDeltaStar_lt_add_fundamental` at the word whose only nonzero digit is a `1` at `0`. -/
private theorem weight_lt (hp : IsPeriodicZeckendorfPair L L')
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q') :
    Q' 0 < Q 0 := by
  obtain ⟨ha, -⟩ := hQ.mem_Ioo 0
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have hL := hp.two_le_length
  have hL' := hp.two_le_length'
  have hu : Admissible L (cut 0 0 1) := Admissible.cut_of_le (fun _ => Nat.zero_le _) (by
    simpa [cap, blockStartAfter, maxLStarBlock] using Nat.one_le_iff_ne_zero.mpr hp.head_ne_zero)
  have hu0 : cut 0 0 1 ≠ 0 := fun h => absurd (congrFun h 0) (by simp [cut])
  have humem := (hu.of_pair hp).mem_lStarCollection (by omega) hp.head_ne_zero' hu0
    fun i hi => cut_of_gt hi
  have hrev := (mem_lStarClosure_iff_zeckendorfRevBar_eq hp humem).mp
    (Or.inl (hu.mem_lStarCollection (by omega) hp.head_ne_zero hu0 fun i hi => cut_of_gt hi))
  have hv (R : ℕ → ℝ) : zeckendorfRealEval R (cut 0 0 1) = R 0 := by simp [eval_cut]
  have h := (zeckendorfDeltaStar_lt_add_fundamental hp hQ hQ' humem (hv Q').ge
    (m := zeckendorfGenericExponent Q Q') (Nat.le_succ _)).2
  rw [hrev, hv, hv, hQ.eq_pow hL hp.head_ne_zero (zeckendorfGenericExponent Q Q'),
    hQ'.eq_pow hL' hp.head_ne_zero' (zeckendorfGenericExponent Q Q')] at h
  generalize zeckendorfGenericExponent Q Q' = k at h
  by_contra! hle
  have hg : 1 ≤ Real.logb (Q' 0) (Q 0) := by
    rw [← Real.logb_self_eq_one_iff.mpr ⟨hb.ne', hb'.ne, by linarith⟩]
    exact (Real.logb_le_logb_of_base_lt_one hb hb' hb ha).mpr hle
  have hk : 1 + Q 0 ^ k ≤ (1 + Q' 0 ^ k) ^ Real.logb (Q' 0) (Q 0) :=
    (add_le_add_right (pow_le_pow_left₀ ha.le hle k) 1).trans
      (Real.self_le_rpow_of_one_le (by linarith [pow_pos hb k]) hg)
  rw [show Q' 0 + Q' 0 ^ (k + 1) = Q' 0 * (1 + Q' 0 ^ k) by ring,
    Real.mul_rpow hb.le (by positivity), Real.rpow_logb hb hb'.ne ha, div_self ha.ne',
    one_lt_div (by positivity), pow_succ', ← mul_one_add] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left hk ha.le)

end Values

end ZeckendorfDeltaStar

open ZeckendorfDeltaStar

/-- **$\delta^*$ is not differentiable at the evaluations of $\bar E^*$.** Let $L$ and $\tilde L$
be lists of natural numbers of length at least $2$ with nonzero first entries whose periodic
Zeckendorf collections $E$ and $\tilde E$ satisfy $E \subsetneq \tilde E$. Let $Q$ be a fundamental
sequence of the collection $E^*$ determined by $L$, let $\tilde Q$ be a fundamental sequence of the
collection $\tilde E^*$ determined by $\tilde L$, and let $\delta^*$ be the function determined by
$L$, $\tilde L$, $Q$ and $\tilde Q$. For every $\varepsilon$ in the closure $\bar E^*$ determined
by $L$, $\delta^*$ is not differentiable at $\sum_k \varepsilon_k \tilde Q_k$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 10 (`integers-2025-A25-thm-10`). -/
public theorem not_differentiableAt_zeckendorfDeltaStar {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {ε : ℕ → ℕ} (hε : ε ∈ lStarClosure L) :
    ¬ DifferentiableAt ℝ (zeckendorfDeltaStar L L' Q Q') (zeckendorfRealEval Q' ε) := by
  intro hd
  obtain ⟨ha, -⟩ := hQ.mem_Ioo 0
  obtain ⟨hb, hb'⟩ := hQ'.mem_Ioo 0
  have he := hp.head_ne_zero
  have hL := hp.two_le_length
  have hadm := admissible_of_mem_lStarClosure he hε
  obtain ⟨j, hj⟩ : ∃ j, ε j ≠ 0 := by
    rcases hε with h | ⟨b, I, -, -, h⟩
    · exact Function.ne_iff.mp h.1
    · exact ⟨b, by rw [h b le_rfl, maxLStarBlock_of_le le_rfl]; simpa using he⟩
  have hD (i : ℕ) : ε i ≤ L.sum := by
    refine (hadm i).trans ?_
    rw [cap, maxLStarBlock_of_le (start_le L ε i), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), Option.getD_some]
    exact List.le_sum_of_mem (List.getElem_mem _)
  obtain ⟨hs, K, hK⟩ := exists_eval_cut_near hb hb'
    (hQ'.eq_pow hp.two_le_length' hp.head_ne_zero') hD
  have ht : 0 < zeckendorfRealEval Q' ε := hs.tsum_pos
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hQ'.pos i).le) j
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hQ'.pos j))
  -- A derivative bounds the increments of `s ↦ δ* s * s ^ γ` at the point linearly.
  obtain ⟨C, hC0, hC⟩ := (hd.mul (Real.differentiableAt_rpow_const_of_ne
    (Real.logb (Q' 0) (Q 0)) ht.ne')).isBigO_sub.exists_pos
  have htend (d : ℕ) (hd : d ≤ 1) : Tendsto (fun n => zeckendorfRealEval Q' (cut ε n d)) atTop
      (𝓝 (zeckendorfRealEval Q' ε)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hK n d hd) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul K
  have hratio : ∀ᶠ n in atTop, C * (2 * K) * (Q' 0 / Q 0) ^ n < Q 0 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le ha.le)
      ((div_lt_one ha).mpr (weight_lt hp hQ hQ'))).const_mul (C * (2 * K))
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds ha)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((((htend 0 zero_le_one).eventually hC.bound).and
    ((htend 1 le_rfl).eventually hC.bound)).and (hratio.and (eventually_gt_atTop j)))
  obtain ⟨n, hn, hcap⟩ := hadm.exists_cap_ne_zero (by omega) he N
  obtain ⟨⟨h0, h1⟩, hr, hjn⟩ := hN n hn
  -- At such an `n` both cut words are admissible, and their numerators differ by `Q n`.
  have hval (d : ℕ) (hd : d ≤ cap L ε n) := deltaStar_mul_rpow hp hQ hQ' (hadm.cut_of_le hd)
    (fun h => hj (by simpa [cut, hjn] using congrFun h j)) fun i hi => cut_of_gt hi
  simp only [Pi.mul_apply, hval 0 (Nat.zero_le _), hval 1 (Nat.one_le_iff_ne_zero.mpr hcap),
    eval_cut Q, Real.norm_eq_abs, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at h0 h1
  replace h0 := h0.trans (mul_le_mul_of_nonneg_left (hK n 0 zero_le_one) hC0.le)
  replace h1 := h1.trans (mul_le_mul_of_nonneg_left (hK n 1 le_rfl) hC0.le)
  have hQn : Q n ≤ C * (2 * K) * Q' 0 ^ n := by
    linarith [(abs_le.mp h0).1, (abs_le.mp h1).2]
  have hr' := mul_lt_mul_of_pos_right hr (pow_pos ha n)
  rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos ha n).ne', ← pow_succ',
    ← hQ.eq_pow hL he n] at hr'
  exact hQn.not_gt hr'

end MetaMathlibExt
