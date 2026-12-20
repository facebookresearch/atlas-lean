/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large sets avoiding a given subset sum (Erdős Problem 771)

Source: T. F. Bloom, Erdős Problems, Problem #771, https://www.erdosproblems.com/771 (status
PROVED). UnsolvedMath record UM-30007025 (`EP-771`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

As on erdosproblems.com/771, `S` may depend on `m` (Erdős and Graham take `S` the multiples of the
least prime not dividing `m`). The property is downward closed in the size, so `f(n) = (1/2 + o(1))
n / log n` is stated as: for every `ε > 0` and all large `n`, some size `≥ (1/2 - ε) n / log n` has
the property and no size above `(1/2 + ε) n / log n` does (natural logarithm). Compared with the
formal-conjectures statement `ErdosProblems/771.lean` (equivalent; no code imported).

## Proof

Both bounds use `log (lcm (1, …, s)) ∼ s`. For the lower bound choose `s` just above
`2 log n`, so the lcm exceeds `n²`. Any positive target at most `n²` then misses some
divisor `d ≤ s`, and a set of multiples of `d` avoids the target.

For the upper bound take `s` just below `2 log n` and choose a target `m` divisible by
every integer from `1` through `s`. In a set with more than `n/s + 1 + 4s¹³` elements,
many pairs have the same short difference `d ≤ s`. Choosing one endpoint from each of a
disjoint collection of such pairs produces a progression of subset sums with step `d`.
Pairs in a common residue class with larger differences extend this progression to at least
`n` steps. In each collection the lower endpoints have the same residue, and the number of
pairs is a multiple of `d`, so the progression starts at a multiple of `d`. A maximal
supplementary sum from unused elements puts `m` within reach of the progression: otherwise
another block of `d` terms in one residue class fits. This proves the asymptotic bound,
not the sharper exact extremal formula of Alon and Freiman.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AvoidedSubsetSumErdosProblem771Wanted

/-- For every `m ≥ 1` some `k`-element `S ⊆ {1, …, n}` has no subset with sum `m` (`S` depends on
`m`). -/
def IsSubsetSumAvoiding (n k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ S ⊆ Finset.Icc 1 n, S.card = k ∧ ∀ T ⊆ S, ∑ a ∈ T, a ≠ m

/-- Erdős Problem 771 (Erdős and Graham): `f(n) = (1/2 + o(1)) n / log n`, where `f(n)` is the
largest `k` with `IsSubsetSumAvoiding n k`. -/
def subsetSumAvoidingAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (∃ k : ℕ, (1 / 2 - ε) * (n / Real.log n) ≤ k ∧ IsSubsetSumAvoiding n k) ∧
    ∀ k : ℕ, IsSubsetSumAvoiding n k → (k : ℝ) ≤ (1 / 2 + ε) * (n / Real.log n)

open Finset Filter
open scoped Topology

private lemma avoiding_of_lcm {n k r : ℕ} (hr : 1 ≤ r) (hkr : k * r ≤ n)
    (hl : n ^ 2 < r.lcmUpto) : IsSubsetSumAvoiding n k := by
  classical
  intro m hm
  have hk : k ≤ n := (Nat.le_mul_of_pos_right k hr).trans hkr
  by_cases h : n ^ 2 < m
  · refine ⟨Icc 1 k, Icc_subset_Icc_right hk, by simp, fun T hT => ?_⟩
    have hc : T.card ≤ k := by simpa using card_le_card hT
    have hs := sum_le_sum (s := T) (g := fun _ => n) (fun a ha => (mem_Icc.mp (hT ha)).2.trans hk)
    simp only [sum_const, nsmul_eq_mul] at hs
    exact ne_of_lt ((hs.trans (Nat.mul_le_mul_right n (hc.trans hk))).trans_lt
      (by simpa [sq] using h))
  · have hex : ∃ d ∈ Icc 1 r, ¬d ∣ m := by
      by_contra! hall
      have hdiv : r.lcmUpto ∣ m := Finset.lcm_dvd (f := id) hall
      exact (not_lt_of_ge (Nat.le_of_dvd hm hdiv)) ((le_of_not_gt h).trans_lt hl)
    obtain ⟨d, hd, hdm⟩ := hex
    obtain ⟨hd1, hdr⟩ := mem_Icc.mp hd
    let S := (Icc 1 k).image (fun a => a * d)
    refine ⟨S, ?_, ?_, fun T hT he => hdm (he ▸ ?_)⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨ha1, hak⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hd1, (Nat.mul_le_mul hak hdr).trans hkr⟩
    · rw [show S = _ from rfl, card_image_of_injective _ (mul_left_injective₀ (by omega : d ≠ 0))]
      simp
    · apply Finset.dvd_sum
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp (hT ha)
      exact dvd_mul_left d b

private lemma lower_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, (1 / 2 - ε) * (n / Real.log n) ≤ k ∧ IsSubsetSumAvoiding n k := by
  let δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  let r (n : ℕ) := ⌈(2 + δ) * Real.log n⌉₊
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto r atTop atTop := tendsto_nat_ceil_atTop.comp
    (Tendsto.const_mul_atTop (by positivity : 0 < 2 + δ) hlog)
  have hpnt := Nat.tendsto_log_lcmUpto_div_atTop.comp hr
  have hrate : 2 / (2 + δ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < δ / 4 by positivity)
  filter_upwards [(tendsto_order.mp hpnt).1 _ hrate, hsmall, hr.eventually_ge_atTop 1,
    hlog.eventually_gt_atTop (1 / δ), eventually_gt_atTop (1 : ℕ)] with n hP hsmall hr1 hlarge hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos hn'
  change 1 / δ < Real.log n at hlarge
  have hδL := (div_lt_iff₀ hδ).1 hlarge
  have hLo : (2 + δ) * Real.log n ≤ r n := Nat.le_ceil _
  have hHi : (r n : ℝ) ≤ (2 + 2 * δ) * Real.log n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (2 + δ) * Real.log n by positivity)
    change (⌈(2 + δ) * Real.log n⌉₊ : ℝ) ≤ _
    linarith
  have hrpos : 0 < (r n : ℝ) := by exact_mod_cast hr1
  change 2 / (2 + δ) < Real.log ((r n).lcmUpto : ℝ) / r n at hP
  have hP' := (div_lt_div_iff₀ (by positivity : 0 < 2 + δ) hrpos).1 hP
  have hln : 2 * Real.log n < Real.log ((r n).lcmUpto : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := 2 + δ) (by nlinarith [hLo, hP']) (by positivity)
  have hpow : n ^ 2 < (r n).lcmUpto := by
    have hlogpow : Real.log ((n : ℝ) ^ 2) < Real.log ((r n).lcmUpto : ℝ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using hln
    exact_mod_cast (Real.log_lt_log_iff (by positivity)
      (by exact_mod_cast Nat.lcmUpto_pos (r n))).mp hlogpow
  let D := (2 + 2 * δ) * Real.log n
  have hD : 0 < D := by dsimp [D]; positivity
  let k := ⌊(n : ℝ) / D⌋₊
  have hk : (k : ℝ) ≤ n / D := Nat.floor_le (by positivity)
  have hkr : k * r n ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hHi (Nat.cast_nonneg k)).trans ((le_div_iff₀ hD).1 hk)
  refine ⟨k, ?_, avoiding_of_lcm hr1 hkr hpow⟩
  have hh := Nat.lt_floor_add_one ((n : ℝ) / D)
  change (n : ℝ) / D < (k : ℝ) + 1 at hh
  have hh' := (div_lt_iff₀ hD).1 hh
  change ‖Real.log n‖ ≤ δ / 4 * ‖(n : ℝ)‖ at hsmall
  rw [Real.norm_eq_abs, abs_of_pos hL, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at hsmall
  rw [← mul_div_assoc, div_le_iff₀ hL]
  apply le_of_mul_le_mul_right (a := 2 + 2 * δ) _ (by positivity)
  dsimp [D] at hh'
  nlinarith [mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg n),
    mul_nonneg (sub_nonneg.mpr hδε) (mul_nonneg hδ.le (Nat.cast_nonneg n)),
    mul_le_mul_of_nonneg_right hδ1 hL.le, mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg n)]

-- `Covers A d b w` means that the subset sums contain `b, b + d, …, b + w * d`.
private def Covers (A : Finset ℕ) (d b w : ℕ) : Prop :=
  ∀ j ≤ w, ∃ T ⊆ A, ∑ a ∈ T, a = b + d * j

private lemma covers_grow {S A : Finset ℕ} {n d b w g K r : ℕ}
    (hA : Disjoint A S) (hS : S ⊆ Icc 1 n) (hcov : Covers A d b w)
    (hfind : ∀ R ⊆ S, R.card ≤ 2 * K → ∃ x ∈ S \ R, ∃ e,
      g ≤ e ∧ e ≤ w + 1 ∧ x + d * e ∈ S \ R ∧ x ≡ r [MOD d]) :
    ∃ R ⊆ S, R.card ≤ 2 * K ∧ ∃ c ≤ K * n,
      c ≡ K * r [MOD d] ∧ Covers (A ∪ R) d (b + c) (w + K * g) := by
  classical
  suffices aux : ∀ i ≤ K, ∃ R ⊆ S, R.card ≤ 2 * i ∧ ∃ c ≤ i * n,
      c ≡ i * r [MOD d] ∧ Covers (A ∪ R) d (b + c) (w + i * g) from aux K le_rfl
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨∅, empty_subset _, by simp, 0, by simp, by simp [Nat.ModEq],
      by simpa using hcov⟩
  | succ i ih =>
    intro hi
    obtain ⟨R, hRS, hcR, c, hc, hcr, hprev⟩ := ih (by omega)
    obtain ⟨x, hx, e, hge, hew, hy, hxr⟩ := hfind R hRS (by omega)
    let y := x + d * e
    obtain ⟨hxS, hxR⟩ := mem_sdiff.mp hx
    obtain ⟨hyS, hyR⟩ := mem_sdiff.mp hy
    have hxA : x ∉ A := fun hx' => disjoint_left.mp hA hx' hxS
    have hyA : y ∉ A := fun hy' => disjoint_left.mp hA hy' hyS
    refine ⟨insert x (insert y R), insert_subset hxS (insert_subset hyS hRS), ?_,
      c + x, ?_, ?_, ?_⟩
    · have h₁ := card_insert_le x (insert y R)
      have h₂ := card_insert_le y R
      omega
    · rw [Nat.succ_mul]; exact Nat.add_le_add hc (mem_Icc.mp (hS hxS)).2
    · simpa [Nat.succ_mul] using hcr.add hxr
    · intro j hj
      have ht : A ∪ R ⊆ A ∪ insert x (insert y R) :=
        union_subset_union_right (fun a ha => mem_insert_of_mem (mem_insert_of_mem ha))
      by_cases hj' : j ≤ w + i * g
      · obtain ⟨T, hT, htT⟩ := hprev j hj'
        have hxT : x ∉ T := fun h => (mem_union.mp (hT h)).elim hxA hxR
        refine ⟨insert x T, insert_subset (mem_union_right _ (mem_insert_self ..))
          (hT.trans ht), ?_⟩
        rw [sum_insert hxT, htT]; omega
      · have he : e ≤ j := by omega
        have hdiff : j - e ≤ w + i * g := by rw [Nat.succ_mul] at hj; omega
        obtain ⟨T, hT, htT⟩ := hprev (j - e) hdiff
        have hyT : y ∉ T := fun h => (mem_union.mp (hT h)).elim hyA hyR
        refine ⟨insert y T, insert_subset (mem_union_right _
          (mem_insert_of_mem (mem_insert_self ..))) (hT.trans ht), ?_⟩
        rw [sum_insert hyT, htT]
        have hh := congrArg (d * ·) (Nat.sub_add_cancel he)
        dsimp [y]; rw [Nat.mul_add] at hh; omega

private lemma big_fiber {S : Finset ℕ} {f : ℕ → ℕ} {u k : ℕ}
    (hf : ∀ x ∈ S, f x < u) (hk : u * k < S.card) :
    ∃ r < u, k < (S.filter (fun x => f x = r)).card := by
  obtain ⟨r, hr, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := range u) (f := f) (n := k) (fun x hx => mem_range.mpr (hf x hx))
    (by simpa using hk)
  exact ⟨r, mem_range.mp hr, h⟩

-- Apart from at most one element per block of length `s`, each element starts
-- a pair at distance at most `s`. Pigeonhole their distances and lower residues.
private lemma short_pairs {n s K : ℕ} {S : Finset ℕ} (hs : 0 < s)
    (hS : S ⊆ Icc 1 n) (hcard : n / s + 1 + s * (s * (4 * K)) < S.card) :
    ∃ d ∈ Icc 1 s, ∃ r, ∀ R : Finset ℕ, R.card ≤ 2 * K →
      ∃ x ∈ S \ R, x + d ∈ S \ R ∧ x ≡ r [MOD d] := by
  classical
  let G := S.filter (fun x => ∃ d ∈ Icc 1 s, x + d ∈ S)
  have hbad : (S \ G).card ≤ n / s + 1 := by
    suffices h : (S \ G).card ≤ (range (n / s + 1)).card by simpa using h
    apply card_le_card_of_injOn (fun x => x / s)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (hS (mem_sdiff.mp hx).1)).2))
    · intro a ha b hb hq
      have hsep : ∀ {i j : ℕ}, i ∈ S \ G → j ∈ S → i < j → i / s = j / s → False := by
        intro i j hi hj hij he
        have h₁ := Nat.div_add_mod i s
        have h₂ := Nat.div_add_mod j s
        rw [he] at h₁
        have h₃ := Nat.mod_lt j hs
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, j-i,
          mem_Icc.mpr ⟨by omega, by omega⟩, by simpa [Nat.add_sub_of_le hij.le] using hj⟩)
      rcases lt_trichotomy a b with h | h | h
      · exact (hsep ha (mem_sdiff.mp hb).1 h hq).elim
      · exact h
      · exact (hsep hb (mem_sdiff.mp ha).1 h hq.symm).elim
  have hcG : s * (s * (4 * K)) < G.card := by
    have hh := card_le_card_sdiff_add_card (s := S) (t := G)
    omega
  let f (x : ℕ) := if h : x ∈ G then ((mem_filter.mp h).2.choose) else 1
  have hf {x} (hx : x ∈ G) : f x ∈ Icc 1 s ∧ x + f x ∈ S := by
    simpa only [f, dite_eq_left hx] using (mem_filter.mp hx).2.choose_spec
  obtain ⟨d, hd, hF⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := G) (t := Icc 1 s) (f := f) (n := s * (4 * K)) (fun x hx => (hf hx).1)
    (by simpa using hcG)
  have hd0 := (mem_Icc.mp hd).1
  obtain ⟨r, hr, hV⟩ := big_fiber (S := G.filter (fun x => f x = d))
    (f := (· % d)) (k := 4 * K) (fun _ _ => Nat.mod_lt _ hd0)
    ((Nat.mul_le_mul_right _ (mem_Icc.mp hd).2).trans_lt hF)
  refine ⟨d, hd, r, fun R hR => ?_⟩
  let V := (G.filter (fun x => f x = d)).filter (fun x => x % d = r)
  let B := R ∪ R.image (· - d)
  have hcB : B.card ≤ 4 * K := by
    apply (card_union_le ..).trans
    have hh := card_image_le (s := R) (f := fun x => x - d)
    omega
  obtain ⟨x, hx, hxB⟩ := not_subset.mp (show ¬ V ⊆ B from fun h =>
    (not_lt_of_ge ((card_le_card h).trans hcB)) hV)
  obtain ⟨hxF, hxr⟩ := mem_filter.mp hx
  obtain ⟨hxG, hfx⟩ := mem_filter.mp hxF
  have hpair := (hf hxG).2
  rw [hfx] at hpair
  refine ⟨x, mem_sdiff.mpr ⟨(mem_filter.mp hxG).1, fun h => hxB (mem_union_left _ h)⟩,
    mem_sdiff.mpr ⟨hpair, fun h => hxB (mem_union_right _ ?_)⟩, ?_⟩
  · exact mem_image.mpr ⟨x + d, h, Nat.add_sub_cancel x d⟩
  · change x % d = r % d; rwa [Nat.mod_eq_of_lt hr]

-- In a single residue class, look in blocks of length `W`: a block with more than
-- `d * g + 1` surviving elements has two endpoints at least `d * g` apart.
private lemma medium_pairs {n d W g K : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n)
    (hd : 0 < d) (hW : 0 < W)
    (hcard : d * (2 * K + (n / W + 1) * (d * g + 1)) < S.card) :
    ∃ r, ∀ R : Finset ℕ, R.card ≤ 2 * K → ∃ x ∈ S \ R, ∃ e,
      g ≤ e ∧ e ≤ W + 1 ∧ x + d * e ∈ S \ R ∧ x ≡ r [MOD d] := by
  classical
  obtain ⟨r, hr, hV⟩ := big_fiber (S := S) (f := (· % d)) (fun _ _ => Nat.mod_lt _ hd) hcard
  let V := S.filter (fun x => x % d = r)
  refine ⟨r, fun R hR => ?_⟩
  have hc := card_le_card_sdiff_add_card (s := V) (t := R)
  have hsz : (n / W + 1) * (d * g + 1) < (V \ R).card := by change _ < V.card at hV; omega
  obtain ⟨j, _, hj⟩ := big_fiber (S := V \ R) (f := (· / W))
    (fun x hx => Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (hS (mem_filter.mp (mem_sdiff.mp hx).1).1)).2)) hsz
  let F := (V \ R).filter (fun x => x / W = j)
  change d * g + 1 < F.card at hj
  have hne : F.Nonempty := card_pos.mp (by omega)
  let x := F.min' hne
  let y := F.max' hne
  have hx := F.min'_mem hne
  have hy := F.max'_mem hne
  have hxy : x ≤ y := F.min'_le _ hy
  have hspan : d * g ≤ y - x := by
    have hsub : F ⊆ Icc x y := fun a ha => mem_Icc.mpr ⟨F.min'_le a ha, F.le_max' a ha⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h; omega
  obtain ⟨hxV, hxb⟩ := mem_filter.mp hx
  obtain ⟨hyV, hyb⟩ := mem_filter.mp hy
  obtain ⟨hxS, hxr⟩ := mem_filter.mp (mem_sdiff.mp hxV).1
  obtain ⟨hyS, hyr⟩ := mem_filter.mp (mem_sdiff.mp hyV).1
  have hmod : x ≡ y [MOD d] := hxr.trans hyr.symm
  obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' hxy).mp hmod
  have hyEq : x + d * e = y := by omega
  have hxdiv := Nat.div_add_mod x W
  have hydiv := Nat.div_add_mod y W
  change x / W = j at hxb; change y / W = j at hyb
  rw [hxb] at hxdiv; rw [hyb] at hydiv
  refine ⟨x, mem_sdiff.mpr ⟨hxS, (mem_sdiff.mp hxV).2⟩, e, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_left (he ▸ hspan) hd
  · have he' := Nat.le_mul_of_pos_left e hd
    have := Nat.mod_lt y hW
    omega
  · rw [hyEq]; exact mem_sdiff.mpr ⟨hyS, (mem_sdiff.mp hyV).2⟩
  · change x % d = r % d; rwa [Nat.mod_eq_of_lt hr]

-- Take a maximal supplementary sum which is divisible by `d` and does not
-- overshoot. If the gap exceeds `dn`, another block of `d` like residues fits.
private lemma finish_cover {S A : Finset ℕ} {n d b w m q : ℕ}
    (hS : S ⊆ Icc 1 n) (hAS : A ⊆ S) (hd : 0 < d) (hb : d ∣ b) (hm : d ∣ m)
    (hbm : b ≤ m) (hw : n ≤ w) (hq : m ≤ q * q)
    (hcard : 2 * q + d * d + A.card < S.card) (hcov : Covers A d b w) :
    ∃ T ⊆ S, ∑ a ∈ T, a = m := by
  classical
  let V := (S \ A) \ range q
  have hcV : q + d * d < V.card := by
    have h₁ := card_le_card_sdiff_add_card (s := S) (t := A)
    have h₂ := card_le_card_sdiff_add_card (s := S \ A) (t := range q)
    rw [card_range] at h₂; dsimp [V]; omega
  let candidates := V.powerset.filter (fun U => d ∣ ∑ x ∈ U, x ∧ b + ∑ x ∈ U, x ≤ m)
  have hne : ∅ ∈ candidates := by simpa [candidates] using hbm
  obtain ⟨U, hU, hmax⟩ := candidates.exists_max_image (fun U => ∑ x ∈ U, x) ⟨∅, hne⟩
  obtain ⟨hUV, hdiv, hle⟩ := mem_filter.mp hU
  have hUV' := mem_powerset.mp hUV
  let z := m - (b + ∑ x ∈ U, x)
  have hz : z + (b + ∑ x ∈ U, x) = m := Nat.sub_add_cancel hle
  obtain ⟨j, hj⟩ := Nat.dvd_sub hm (dvd_add hb hdiv)
  change z = d * j at hj
  have hjw : j ≤ w := by
    by_contra! hjw
    have hgap : d * n < z := hj ▸ Nat.mul_lt_mul_of_pos_left (by omega : n < j) hd
    have hsmall : U.card < q := by
      have hsum : U.card * q ≤ ∑ a ∈ U, a := by
        simpa using (sum_le_sum (s := U) (f := fun _ => q) (g := id) fun x hx =>
          Nat.le_of_not_lt (fun h => (mem_sdiff.mp (hUV' hx)).2 (mem_range.mpr h)))
      by_contra! h
      have hsq := Nat.mul_le_mul_right q h
      omega
    have hc := card_le_card_sdiff_add_card (s := V) (t := U)
    obtain ⟨r, hr, hR⟩ := big_fiber (S := V \ U) (f := (· % d))
      (k := d) (fun _ _ => Nat.mod_lt _ hd) (by omega)
    obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hR.le
    have hRvu : R ⊆ V \ U := hRsub.trans (filter_subset ..)
    have hdR : d ∣ ∑ a ∈ R, a := by
      have hmod : (∑ a ∈ R, a) ≡ (∑ _a ∈ R, r) [MOD d] :=
        Nat.ModEq.sum (fun a ha => by
          change a % d = r % d
          rw [Nat.mod_eq_of_lt hr]; exact (mem_filter.mp (hRsub ha)).2)
      exact Nat.modEq_zero_iff_dvd.mp (by simpa [hRcard, Nat.ModEq] using hmod)
    have hRS : R ⊆ S := fun a ha =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hRvu ha)).1).1).1
    have hsum : ∑ a ∈ R, a ≤ d * n := by simpa [hRcard] using
      (sum_le_sum (s := R) (g := fun _ => n) (fun a ha => (mem_Icc.mp (hS (hRS ha))).2))
    have hpos : 0 < ∑ a ∈ R, a := by
      have h := sum_le_sum (s := R) (f := fun _ => 1) (g := id)
        (fun a ha => (mem_Icc.mp (hS (hRS ha))).1)
      simpa [hRcard] using hd.trans_le (by simpa [hRcard] using h)
    have hdis : Disjoint U R := disjoint_left.mpr fun a ha hr => (mem_sdiff.mp (hRvu hr)).2 ha
    have hUR : U ∪ R ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hUV' (hRvu.trans sdiff_subset)), by
        rw [sum_union hdis]; exact ⟨dvd_add hdiv hdR, by omega⟩⟩
    have hh := hmax _ hUR
    simp only [sum_union hdis] at hh; omega
  obtain ⟨T, hT, ht⟩ := hcov j hjw
  have hUS : U ⊆ S \ A := hUV'.trans sdiff_subset
  have hdis : Disjoint T U := disjoint_left.mpr fun a ha hu => (mem_sdiff.mp (hUS hu)).2 (hT ha)
  refine ⟨T ∪ U, union_subset (hT.trans hAS) (hUS.trans sdiff_subset), ?_⟩
  rw [sum_union hdis, ht]; omega

private lemma budgets {s u : ℕ} (hs : 100 ≤ s) (hu : 1 ≤ u) :
    2 * (2 * s ^ 11 + s * (2 * (u * s ^ 11) + (u * s ^ 6 + 1) * (s * s ^ 6 + 1))) < u * s ^ 15 ∧
    2 * (2 * (u * s ^ 14) + s * s + 2 * s ^ 11 + 2 * (u * s ^ 11)) < u * s ^ 15 ∧
    2 * (u * s ^ 11) * (u * s ^ 16) + u ^ 2 * s ^ 27 ≤ (u * s ^ 14) ^ 2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hu
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> omega

private lemma cover_dense {n s : ℕ} (hs : 100 ≤ s) (hbig : s ^ 16 ≤ n)
    (hlcm : s.lcmUpto * s ^ 5 ≤ n ^ 2) :
    ∃ m ≥ 1, ∀ S ⊆ Icc 1 n, n / s + 1 + 4 * s ^ 13 < S.card →
      ∃ T ⊆ S, ∑ a ∈ T, a = m := by
  classical
  let u := n / s ^ 16 + 1
  have hu : 1 ≤ u := Nat.le_add_left ..
  have hs0 : 0 < s := by omega
  have hnU : n ≤ u * s ^ 16 := by
    simpa [u, Nat.mul_comm] using (Nat.lt_mul_div_succ n (pow_pos hs0 16)).le
  have hUn : u * s ^ 16 ≤ 2 * n := by
    dsimp [u]; rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self n (s ^ 16); omega
  obtain ⟨bmed, bfin, bsum⟩ := budgets hs hu
  let L := s.lcmUpto
  let H := 2 * (u * s ^ 11) * n
  let m := L * (H / L + 1)
  have hL := Nat.lcmUpto_pos s
  have hHm : H < m := Nat.lt_mul_div_succ _ hL
  have hmH : m ≤ H + L := by
    dsimp [m]; rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_mul_le_self H L; simpa [Nat.mul_comm] using Nat.add_le_add_right this L
  have hLbound : L ≤ u ^ 2 * s ^ 27 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hs0 5)
    calc L * s ^ 5 ≤ n ^ 2 := hlcm
      _ ≤ (u * s ^ 16) ^ 2 := Nat.pow_le_pow_left hnU _
      _ = _ := by ring
  have hmSq : m ≤ (u * s ^ 14) * (u * s ^ 14) := by
    apply hmH.trans
    calc H + L ≤ 2 * (u * s ^ 11) * (u * s ^ 16) + u ^ 2 * s ^ 27 := by dsimp [H]; gcongr
      _ ≤ _ := by simpa [sq] using bsum
  refine ⟨m, by omega, fun S hS hcard => ?_⟩
  have hnS : n < S.card * s := (Nat.div_lt_iff_lt_mul hs0).mp (by omega)
  have hSc : u * s ^ 15 ≤ 2 * S.card := by
    apply Nat.le_of_mul_le_mul_right _ hs0
    calc u * s ^ 15 * s = u * s ^ 16 := by ring
      _ ≤ 2 * n := hUn
      _ ≤ 2 * S.card * s := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hnS.le
  obtain ⟨d, hd, r, hshort⟩ := short_pairs (K := s ^ 11) hs0 hS (by
    convert hcard using 1; ring)
  obtain ⟨hd0, hds⟩ := mem_Icc.mp hd
  let K := d * s ^ 10
  have hK : K ≤ s ^ 11 := by calc
    K ≤ s * s ^ 10 := Nat.mul_le_mul_right _ hds
    _ = _ := by ring
  obtain ⟨A, hAS, hAc, a, ha, had, hcov⟩ := covers_grow (A := ∅) (b := 0) (w := 0)
    (g := 1) (d := d) (K := K) (r := r) (by simp) hS (by
      intro j hj; exact ⟨∅, le_rfl, by simp [Nat.eq_zero_of_le_zero hj]⟩) (by
      intro R _ hR
      obtain ⟨x, hx, hy, hr⟩ := hshort R (hR.trans (Nat.mul_le_mul_left 2 hK))
      exact ⟨x, hx, 1, le_rfl, le_rfl, by simpa using hy, hr⟩)
  have hcovA : Covers A d a K := by simpa using hcov
  have hda : d ∣ a := Nat.modEq_zero_iff_dvd.mp (by simpa [K, Nat.ModEq, mul_assoc] using had)
  let J := d * (u * s ^ 10)
  have hJ : J ≤ u * s ^ 11 := by calc
    J ≤ s * (u * s ^ 10) := Nat.mul_le_mul_right _ hds
    _ = _ := by ring
  have hdiv : n / s ^ 10 ≤ u * s ^ 6 := by
    apply Nat.div_le_of_le_mul
    convert hnU using 1; ring
  have hmed : d * (2 * J + (n / s ^ 10 + 1) * (d * s ^ 6 + 1)) < (S \ A).card := by
    have h₁ : d * (2 * J + (n / s ^ 10 + 1) * (d * s ^ 6 + 1)) ≤
        s * (2 * (u * s ^ 11) + (u * s ^ 6 + 1) * (s * s ^ 6 + 1)) := by gcongr
    have h₂ := card_le_card_sdiff_add_card (s := S) (t := A)
    have h₃ := Nat.mul_le_mul_left 2 hK
    omega
  obtain ⟨r', hmedium⟩ := medium_pairs (hS := sdiff_subset.trans hS) hd0
    (pow_pos hs0 _) hmed
  have hWK : s ^ 10 ≤ K := Nat.le_mul_of_pos_left _ hd0
  obtain ⟨B, hB, hBc, b, hb, hbd, hcovB⟩ := covers_grow (K := J) (g := s ^ 6)
    (by exact disjoint_left.mpr fun _ ha h => (mem_sdiff.mp h).2 ha)
    (sdiff_subset.trans hS) hcovA (by
      intro R _ hc
      obtain ⟨x, hx, e, heg, heW, hxe, hr⟩ := hmedium R hc
      exact ⟨x, hx, e, heg, by omega, hxe, hr⟩)
  have hdb : d ∣ b := Nat.modEq_zero_iff_dvd.mp (by simpa [J, Nat.ModEq, mul_assoc] using hbd)
  have hdm : d ∣ m := (Finset.dvd_lcm (f := id) hd : d ∣ L).trans (dvd_mul_right L _)
  apply finish_cover hS (union_subset hAS (hB.trans sdiff_subset)) hd0 (dvd_add hda hdb) hdm
    _ _ hmSq _ hcovB
  · have hKu : s ^ 11 ≤ u * s ^ 11 := Nat.le_mul_of_pos_left _ hu
    have h₁ := Nat.mul_le_mul_right n (hK.trans hKu)
    have h₂ := Nat.mul_le_mul_right n hJ
    dsimp [H] at hHm; rw [mul_assoc] at hHm; omega
  · have h := Nat.le_mul_of_pos_left (u * s ^ 16) hd0
    have he : J * s ^ 6 = d * (u * s ^ 16) := by dsimp [J]; ring
    omega
  · have h₁ := card_union_le A B
    have h₂ := Nat.mul_le_mul_left 2 hK
    have h₃ := Nat.mul_le_mul_left 2 hJ
    have h₄ := Nat.mul_le_mul hds hds
    omega

private lemma upper_bound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, IsSubsetSumAvoiding n k → (k : ℝ) ≤ (1 / 2 + ε) * (n / Real.log n) := by
  let δ := min (ε / 10) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 10 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  let s (n : ℕ) := ⌊(2 - δ) * Real.log n⌋₊
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hst : Tendsto s atTop atTop := tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop (by linarith : 0 < 2 - δ) hlog)
  have hpnt := Nat.tendsto_log_lcmUpto_div_atTop.comp hst
  have hloglog := (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hlog).eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < δ / 40 by positivity))
  filter_upwards [(tendsto_order.mp hpnt).2 _ (show 1 < 1 + δ / 4 by linarith),
    hloglog, hlog.eventually_gt_atTop (5 / δ), hst.eventually_ge_atTop 100,
    eventually_gt_atTop (1 : ℕ)] with n hP hll hlarge hs hn
  let L := Real.log n
  let t := s n
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := Real.log_pos hn'
  change 5 / δ < L at hlarge
  have hδL := (div_lt_iff₀ hδ).mp hlarge
  change 100 ≤ t at hs
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hsHi : (t : ℝ) ≤ (2 - δ) * L := Nat.floor_le (mul_nonneg (by linarith) hL.le)
  have hsLo : (2 - 2 * δ) * L ≤ t := by
    have h := Nat.lt_floor_add_one ((2 - δ) * L)
    change _ < (t : ℝ) + 1 at h
    linarith
  have hδL' := mul_le_mul_of_nonneg_right hδ1 hL.le
  have hLt : L ≤ t := by linarith
  have ht2 : (t : ℝ) ≤ 2 * L := by nlinarith [mul_nonneg hδ.le hL.le]
  change ‖Real.log (2 * L)‖ ≤ δ / 40 * ‖2 * L‖ at hll
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * L by positivity)] at hll
  have hlt : Real.log t ≤ δ / 20 * L := by
    linarith [Real.log_le_log ht0 ht2, le_abs_self (Real.log (2 * L))]
  change Real.log (t.lcmUpto : ℝ) / t < 1 + δ / 4 at hP
  have hP' := (div_lt_iff₀ ht0).mp hP
  have h16 : t ^ 16 ≤ n := by
    have he : Real.log ((t : ℝ) ^ 16) ≤ Real.log n := by
      rw [Real.log_pow]; change (16 : ℝ) * Real.log t ≤ L; linarith
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp he
  have htLcm : 0 < (t.lcmUpto : ℝ) := by exact_mod_cast Nat.lcmUpto_pos t
  have hlcm : t.lcmUpto * t ^ 5 ≤ n ^ 2 := by
    have he : Real.log ((t.lcmUpto : ℝ) * (t : ℝ) ^ 5) ≤ Real.log ((n : ℝ) ^ 2) := by
      rw [Real.log_mul htLcm.ne' (by positivity), Real.log_pow, Real.log_pow]
      change Real.log (t.lcmUpto : ℝ) + 5 * Real.log t ≤ 2 * L
      nlinarith [mul_le_mul_of_nonneg_left hsHi (show 0 ≤ 1 + δ / 4 by positivity),
        mul_nonneg (sq_nonneg δ) hL.le]
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp he
  obtain ⟨m, hm, hcover⟩ := cover_dense hs h16 hlcm
  intro k hk
  obtain ⟨S, hS, hSk, hno⟩ := hk m hm
  have hk' : k ≤ n / t + 1 + 4 * t ^ 13 := by
    by_contra! h
    obtain ⟨T, hT, ht⟩ := hcover S hS (by simpa [hSk] using h)
    exact hno T hT ht
  have hfrac : (n : ℝ) / t ≤ ((1 / 2 + 2 * δ) * n) / L := by
    apply (div_le_div_iff₀ ht0 hL).mpr
    have hh : L ≤ (1 / 2 + 2 * δ) * t := by
      have hsq := mul_le_mul_of_nonneg_left hδ1 hδ.le
      nlinarith [mul_le_mul_of_nonneg_left hsLo (show 0 ≤ 1 / 2 + 2 * δ by positivity),
        mul_le_mul_of_nonneg_right hsq hL.le, mul_nonneg hδ.le hL.le]
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]
  have herr : (1 + 4 * (t : ℝ) ^ 13) * L ≤ δ * n := by
    calc (1 + 4 * (t : ℝ) ^ 13) * L ≤ (5 * (t : ℝ) ^ 13) * t := by
          gcongr; linarith [show (1 : ℝ) ≤ (t : ℝ) ^ 13 from one_le_pow₀ ht]
      _ = 5 * (t : ℝ) ^ 14 := by ring
      _ ≤ (δ * t) * (t : ℝ) ^ 14 := by
        gcongr; nlinarith [mul_le_mul_of_nonneg_left hLt hδ.le]
      _ = δ * (t : ℝ) ^ 15 := by ring
      _ ≤ δ * (t : ℝ) ^ 16 := by gcongr; norm_num
      _ ≤ δ * n := by gcongr; exact_mod_cast h16
  have hkR : (k : ℝ) ≤ ((n / t : ℕ) : ℝ) + 1 + 4 * (t : ℝ) ^ 13 := by exact_mod_cast hk'
  have hdiv : ((n / t : ℕ) : ℝ) ≤ n / (t : ℝ) := Nat.cast_div_le ..
  rw [← mul_div_assoc, le_div_iff₀ hL]
  nlinarith only [mul_le_mul_of_nonneg_right hkR hL.le, mul_le_mul_of_nonneg_right hdiv hL.le,
    (le_div_iff₀ hL).mp hfrac, herr,
    mul_le_mul_of_nonneg_right (show 3 * δ ≤ ε by linarith) (Nat.cast_nonneg n)]

/--
Resolved true: Erdős and Graham proved `f(n) ≥ (1/2 + o(1)) n / log n` and Alon and Freiman proved
`f(n) ≤ (1/2 + o(1)) n / log n`; erdosproblems.com/771 lists the problem as proved. Source: T. F.
Bloom, Erdős Problems, Problem #771, https://www.erdosproblems.com/771 (status PROVED); resolution:
N. Alon and G. Freiman, On sums of subsets of a set of integers, Combinatorica 8 (1988), 297-306
(upper bound); P. Erdős and R. L. Graham (lower bound, as given on erdosproblems.com/771),
Alon-Freiman, Theorem 1.2: for ε > 0, n > n(ε) and 3 n^{5/3+ε} < m < n²/(20 log² n), the largest
subset of {1, …, n} with no subset summing to m has ⌊n/s⌋ + s - 2 elements, s the least integer not
dividing m, a special case establishing the conjecture of Erdős and Graham; erdosproblems.com/771:
Erdős and Graham proved f(n) ≥ (1/2 + o(1)) n/log n (S the multiples of the least prime not dividing
m), and Alon and Freiman take m = lcm(1, …, s) with s maximal such that m ≤ n²/(20 (log n)²),
https://web.math.princeton.edu/~nalon/PDFS/Publications/On%20sums%20of%20subsets%20of%20a%20set%20of%20integers.pdf.
-/
public theorem subsetSumAvoidingAsymptotic_holds : subsetSumAvoidingAsymptotic := by
  intro ε hε
  exact (lower_bound ε hε).and (upper_bound ε hε)

end MathlibExt.NumberTheory.AvoidedSubsetSumErdosProblem771Wanted
