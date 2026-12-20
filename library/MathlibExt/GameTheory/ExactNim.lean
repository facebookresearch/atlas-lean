/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# Exact k-Nim when every two move supports intersect

Source: Endre Boros, Vladimir Gurvich, Nhan Bao Ho, Kazuhisa Makino and Peter Mursic,
[*On the Sprague–Grundy function of Exact k-Nim*](https://arxiv.org/abs/1508.04484v2),
v2, 17 January 2017, Theorem 1 and Lemma 7, equation (9).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExactNim

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

variable {n : ℕ}

/-- **Legal options in Exact k-Nim.**
With $n$ labelled natural-size heaps and $1\le k\le n$, a turn lowers exactly $k$ coordinates
and keeps the others fixed. Each selected heap may be lowered independently to any smaller
natural size. A board with fewer than $k$ positive entries has no options.

Source: Boros, Gurvich, Ho, Makino and Mursic, [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, p. 3. -/
def moves (k : ℕ) (x : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => Iic (x i)).filter fun y => (univ.filter fun i => y i < x i).card = k

private theorem mem_moves {k : ℕ} {x y : Fin n → ℕ} :
    y ∈ moves k x ↔ y ≤ x ∧ (univ.filter fun i => y i < x i).card = k := by simp [moves, Pi.le_def]

/-- **Token count decreases along every move.**
For $n$ labelled heaps of natural sizes and $k>0$, every legal Exact $k$-Nim successor has
strictly fewer tokens in total than the starting position.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, p. 3; the termination measure for labelled positions is proved here. -/
theorem tokens_lt {k : ℕ} (hk : 0 < k) {x y : Fin n → ℕ} (h : y ∈ moves k x) :
    (∑ i, y i) < ∑ i, x i := by
  obtain ⟨hle, hc⟩ := mem_moves.mp h
  obtain ⟨i, hi⟩ := card_pos.mp (hc ▸ hk)
  exact sum_lt_sum (fun i _ => hle i) ⟨i, mem_univ _, (mem_filter.mp hi).2⟩

/-- **Normal-play exact heap game.**
For $n$ labelled heaps and positive $k$, start at the natural size vector $x$. Both players
use the same moves: reduce exactly $k$ distinct heaps, by an arbitrary positive amount on each.
The player with no legal move loses.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, pp. 1–3. -/
def game (k : ℕ) (hk : 0 < k) (x : Fin n → ℕ) : ImpartialGame where
  Pos := Fin n → ℕ
  eqDec := inferInstance
  moves := moves k
  rank := fun y => ∑ i, y i
  rank_lt := fun _ _ => tokens_lt hk
  start := x

/-- **Feasible legal play length.**
For natural $n,k,g$ and $n$ labelled heaps $x$ of natural sizes, `CanPlay k g x` means there
is a sequence of $g$ consecutive legal moves reducing exactly $k$ heaps apiece. The sequence
may stop before play is exhausted; the empty sequence is always feasible.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, p. 3, definition of the Tetris function. -/
def CanPlay (k : ℕ) : ℕ → (Fin n → ℕ) → Prop
  | 0, _ => True
  | g + 1, x => ∃ y ∈ moves k x, CanPlay k g y

/-- **Capped token count.**
For $n$ labelled natural heap sizes $x_i$ and a proposed length $g\ge0$, add the contributions
$\min(x_i,g)$ over the heaps. Each heap can contribute to at most one selection per turn.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §3, Lemma 7, equation (9), p. 7. -/
def capped (x : Fin n → ℕ) (g : ℕ) := ∑ i, min (x i) g

private theorem indicator_sum (S : Finset (Fin n)) : (∑ i, if i ∈ S then 1 else 0) = S.card := by
  simp

-- Fill to a prescribed total without exceeding any of the individual capacities.
private theorem fill (S : Finset (Fin n)) (f : Fin n → ℕ) {d : ℕ} (h : d ≤ ∑ i ∈ S, f i) :
    ∃ z : Fin n → ℕ, z ≤ f ∧ (∑ i ∈ S, z i) = d := by
  induction S using Finset.induction_on generalizing d with
  | empty => exact ⟨f, le_rfl, h.antisymm' (by simp)⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨z, hz, he⟩ := ih (d := d - f i) (by omega)
    let a := min d (f i)
    refine ⟨Function.update z i a, fun j => ?_, ?_⟩
    · by_cases hji : j = i
      · subst j; simp [a]
      · simpa [Function.update_of_ne hji] using hz j
    · rw [sum_insert hi, Function.update_self]
      have hs : (∑ j ∈ S, Function.update z i a j) = d - f i := by
        refine (sum_congr rfl fun (j : Fin n) (hj : j ∈ S) =>
          Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) a z).trans he
      rw [hs]; dsimp [a]; omega

private theorem extend_capacity {k g : ℕ} {x y : Fin n → ℕ} (hm : y ∈ moves k x) :
    capped y g + k ≤ capped x (g + 1) := by
  let S := univ.filter fun i => y i < x i
  obtain ⟨hxy, hS⟩ := mem_moves.mp hm
  rw [← hS, ← indicator_sum S]; unfold capped; rw [← sum_add_distrib]
  apply sum_le_sum; intro i _; have hi : y i ≤ x i := hxy i
  by_cases hs : i ∈ S
  · have hl : y i < x i := (mem_filter.mp hs).2
    rw [ite_eq_left hs]; omega
  · rw [ite_eq_right hs]; omega

private theorem reduce_capacity {k g : ℕ} {x : Fin n → ℕ} (h : k * (g + 1) ≤ capped x (g + 1)) :
    ∃ y ∈ moves k x, k * g ≤ capped y g := by
  obtain ⟨z, hz, total⟩ := fill univ (fun i => min (x i) (g + 1)) h
  have zx (i) : z i ≤ x i := (hz i).trans (min_le_left ..)
  have zcap (i) : z i ≤ g + 1 := (hz i).trans (min_le_right ..)
  let H := univ.filter fun i => z i = g + 1
  let P := univ.filter fun i => 0 < z i
  have hHP : H ⊆ P := fun i hi => mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; omega⟩
  have hcH : H.card ≤ k := by
    have hh : H.card * (g + 1) ≤ k * (g + 1) := calc
      _ = ∑ i ∈ H, z i := by
        rw [sum_congr rfl (fun i (hi : i ∈ H) => (mem_filter.mp hi).2)]; simp
      _ ≤ ∑ i, z i := sum_le_sum_of_subset (subset_univ _)
      _ = _ := total
    exact Nat.le_of_mul_le_mul_right hh (by omega)
  have hcP : k ≤ P.card := by
    have hh : k * (g + 1) ≤ P.card * (g + 1) := calc
      _ = ∑ i, z i := total.symm
      _ ≤ ∑ i, (if 0 < z i then g + 1 else 0) := sum_le_sum fun i _ => by
        split_ifs with hpos <;> first | exact zcap i | omega
      _ = _ := by rw [← sum_filter]; simp [P]
    exact Nat.le_of_mul_le_mul_right hh (by omega)
  obtain ⟨S, hHS, hSP, hcard⟩ := exists_subsuperset_card_eq hHP hcH hcP
  let y (i : Fin n) := if i ∈ S then z i - 1 else x i
  have hzpos (i) (hi : i ∈ S) : 0 < z i := (mem_filter.mp (hSP hi)).2
  have dec (i) : y i < x i ↔ i ∈ S := by
    by_cases hs : i ∈ S <;> simp [y, hs]; have := zx i; have := hzpos i hs; omega
  have hm : y ∈ moves k x := by
    apply mem_moves.mpr; refine ⟨fun i => ?_, ?_⟩
    · dsimp [y]; split <;> have := zx i <;> omega
    · simpa only [dec, filter_mem_eq_inter, univ_inter] using hcard
  refine ⟨y, hm, ?_⟩
  have hbound : (∑ i, z i) ≤ capped y g + S.card := by
    rw [← indicator_sum S]; unfold capped; rw [← sum_add_distrib]; apply sum_le_sum
    intro i _; have hh := zcap i; have hh' := zx i
    by_cases hs : i ∈ S
    · simp only [y, ite_eq_left hs]; have := hzpos i hs; omega
    · have hne : z i ≠ g + 1 := fun he => hs (hHS (mem_filter.mpr ⟨mem_univ _, he⟩))
      simp only [y, ite_eq_right hs]; omega
  rw [total, hcard, Nat.mul_succ] at hbound; omega

/-- **Capped-sum test for a play of a specified length.**
For $n$ labelled heaps of natural sizes $x_i$, move size $1\le k\le n$, and $g\ge0$, there is
a legal play of $g$ moves exactly when $kg\le\sum_i\min(x_i,g)$. Legal moves reduce exactly
$k$ distinct positive heaps, independently, and both players use the same rule.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §3, Lemma 7, equation (9), pp. 7–8. The single-threshold equivalence is
proved here. -/
theorem canPlay_iff (k g : ℕ) (x : Fin n → ℕ) : CanPlay k g x ↔ k * g ≤ capped x g := by
  induction g generalizing x with
  | zero => simp [CanPlay, capped]
  | succ g ih =>
    constructor
    · rintro ⟨y, hm, hp⟩
      have h := extend_capacity (g := g) hm
      have h' := (ih y).mp hp; rw [Nat.mul_succ]; omega
    · intro h; obtain ⟨y, hm, hf⟩ := reduce_capacity h
      exact ⟨y, hm, (ih y).mpr hf⟩

/-- **Tetris function of a position.**
For $n$ labelled natural heap sizes $x_i$ and $1\le k\le n$, the maximum legal play length is
computed by maximizing $g$ under the capped-sum test, up to the total number of tokens. Every
move must strictly decrease each of the $k$ chosen heaps.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, p. 3 (maximum length) and §3, Lemma 7, equation (9), p. 7. -/
def tetris (k : ℕ) (x : Fin n → ℕ) := Nat.findGreatest (fun g => k * g ≤ capped x g) (∑ i, x i)

/-- **Attained longest play in Exact k-Nim.**
For $n$ labelled heaps of natural sizes and a positive number $k$ of heaps required per move,
the Tetris function is the greatest length of an actual legal move sequence. In particular
the claimed maximum is attained, including at a terminal position.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §1, p. 3, and §3, Lemma 7; attainment for the finite search is proved here. -/
theorem greatest_play {k : ℕ} (hk : 0 < k) (x : Fin n → ℕ) :
    IsGreatest {g | CanPlay k g x} (tetris k x) := by
  have hf := Nat.findGreatest_spec (P := fun g => k * g ≤ capped x g)
    (m := 0) (n := ∑ i, x i) (Nat.zero_le _) (by simp)
  refine ⟨(canPlay_iff ..).mpr hf, ?_⟩
  intro g hg
  have h := (canPlay_iff ..).mp hg
  have hcap : capped x g ≤ ∑ i, x i := sum_le_sum fun i _ => min_le_left ..
  exact Nat.le_findGreatest ((Nat.le_mul_of_pos_left g hk).trans (h.trans hcap)) h

private theorem shorten {k g h : ℕ} {x : Fin n → ℕ} (hle : g ≤ h) (hp : CanPlay k h x) :
    CanPlay k g x := by
  induction h generalizing g x with
  | zero => obtain rfl : g = 0 := by omega
            exact hp
  | succ h ih =>
    cases g with
    | zero => trivial
    | succ g => obtain ⟨y, hm, hs⟩ := hp; exact ⟨y, hm, ih (by omega) hs⟩

private theorem decreases {k : ℕ} (hk : 0 < k) {x y : Fin n → ℕ} (hm : y ∈ moves k x) :
    tetris k y < tetris k x :=
  (greatest_play hk x).2 (show CanPlay k (tetris k y + 1) x from ⟨y, hm, (greatest_play hk y).1⟩)

/-- **Exact numerical certificate for the Tetris function.**
For $n$ natural-size heaps, positive move size $k$ and a natural number $g$, the maximum legal
play length is $g$ exactly when the capped total at $g$ is at least $kg$ but the capped total
at $g+1$ is smaller than $k(g+1)$. Each move reduces exactly $k$ distinct heaps.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §3, Lemma 7, equation (9), pp. 7–8. Both implications for arbitrary positive
move size are proved here. -/
theorem tetris_eq_iff {k : ℕ} (hk : 0 < k) (x : Fin n → ℕ) (g : ℕ) :
    tetris k x = g ↔ k * g ≤ capped x g ∧ capped x (g + 1) < k * (g + 1) := by
  have hg := greatest_play hk x
  constructor
  · rintro rfl
    refine ⟨(canPlay_iff ..).mp hg.1, lt_of_not_ge fun h => ?_⟩
    exact (Nat.not_succ_le_self _) (hg.2 ((canPlay_iff ..).mpr h))
  · rintro ⟨hf, hn⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (hg.2 ((canPlay_iff ..).mpr hf))
    exact hn.not_ge ((canPlay_iff ..).mp (shorten (Nat.succ_le_of_lt h) hg.1))

-- Keep the support of the first move of a play of length g+1. On that support, trim the
-- successor heaps to make the capped total exactly k*g. Only the complement can then grow
-- when the cap increases; it contains fewer than k coordinates.
private theorem reaches {k : ℕ} (hk : 0 < k) (hn : n < 2 * k) {x : Fin n → ℕ} {g : ℕ}
    (hlt : g < tetris k x) : ∃ y ∈ moves k x, tetris k y = g := by
  obtain ⟨u, hu, hplay⟩ := shorten (Nat.succ_le_of_lt hlt) (greatest_play hk x).1
  let S := univ.filter fun i => u i < x i
  have hcard : S.card = k := (mem_moves.mp hu).2
  have strict (i) (hi : i ∈ S) : u i < x i := (mem_filter.mp hi).2
  have unchanged (i) (hi : i ∈ Sᶜ) : u i = x i := by
    apply le_antisymm ((mem_moves.mp hu).1 i)
    exact le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩)
  have small : Sᶜ.card < k := by rw [card_compl, hcard, Fintype.card_fin]; omega
  let outside := ∑ i ∈ Sᶜ, min (x i) g
  have hsmall : outside ≤ k * g := calc
    _ ≤ ∑ _i ∈ Sᶜ, g := sum_le_sum fun _ _ => min_le_right ..
    _ = Sᶜ.card * g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small.le
  have upper := (canPlay_iff ..).mp hplay
  have splitCap : (∑ i ∈ S, min (u i) g) + outside = capped u g := by
    rw [capped, ← S.sum_add_sum_compl (fun i => min (u i) g)]
    congr 1; exact sum_congr rfl fun i hi => congrArg (fun a => min a g) (unchanged i hi).symm
  obtain ⟨z, hz, he⟩ := fill S (fun i => min (u i) g) (d := k * g - outside) (by omega)
  let y (i : Fin n) := if i ∈ S then z i else x i
  have hyS (i) (hi : i ∈ S) : y i < x i := by
    simpa only [y, ite_eq_left hi] using ((hz i).trans (min_le_left ..)).trans_lt (strict i hi)
  have hyC (i) (hi : i ∉ S) : y i = x i := by simp [y, hi]
  have hy : y ∈ moves k x := by
    have dec (i) : y i < x i ↔ i ∈ S := ⟨fun h => by_contra fun hh => h.ne (hyC i hh), hyS i⟩
    apply mem_moves.mpr; refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ S
      · exact (hyS i hi).le
      · exact (hyC i hi).le
    · simpa only [dec, filter_mem_eq_inter, univ_inter] using hcard
  have hycap : capped y g = k * g := by
    change (∑ i, min (y i) g) = _
    rw [← S.sum_add_sum_compl]
    have hs : (∑ i ∈ S, min (y i) g) = ∑ i ∈ S, z i := sum_congr rfl fun i hi => by
      simp only [y, ite_eq_left hi, min_eq_left ((hz i).trans (min_le_right ..))]
    have hc : (∑ i ∈ Sᶜ, min (y i) g) = outside := sum_congr rfl fun i hi => by
      rw [hyC i (mem_compl.mp hi)]
    rw [hs, hc, he, Nat.sub_add_cancel hsmall]
  refine ⟨y, hy, (tetris_eq_iff hk y g).mpr ⟨hycap.ge, ?_⟩⟩
  have bound : capped y (g + 1) ≤ capped y g + Sᶜ.card := by
    rw [← indicator_sum Sᶜ]; unfold capped; rw [← sum_add_distrib]; apply sum_le_sum
    intro i _; by_cases hi : i ∈ S
    · have hh : y i ≤ g := by simpa [y, hi] using ((hz i).trans (min_le_right ..))
      simp [hi, min_eq_left hh, min_eq_left (hh.trans (Nat.le_succ g))]
    · simp only [mem_compl, hi, not_false_eq_true, ite_true]; omega
  rw [hycap] at bound; rw [Nat.mul_succ]; omega

/-- **The legal followers attain every smaller Tetris value.**
On $n$ labelled heaps with natural sizes $x_i$, suppose $1\le k\le n<2k$. Under normal play,
a move must reduce exactly $k$ heaps, with independent positive removals. If the maximum play
length from $x$ is $T$, the set of maximum lengths after one legal turn is exactly the natural
numbers strictly below $T$, empty when $T=0$.

Source: Boros et al., [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2),
17 January 2017, §2, proof of Theorem 1, p. 5. -/
theorem follower_values {k : ℕ} (hk : k ∈ Icc 1 n) (hn : n < 2 * k) (x : Fin n → ℕ) :
    (moves k x).image (tetris k) = range (tetris k x) := by
  ext g; rw [mem_image, mem_range]
  constructor
  · rintro ⟨y, hm, rfl⟩; exact decreases (mem_Icc.mp hk).1 hm
  · exact reaches (mem_Icc.mp hk).1 hn

/-- **Exact k-Nim has nimber equal to its longest play when n is less than twice k.**
For $1\le k\le n<2k$, start with any vector $x$ of $n$ labelled nonnegative heap sizes. Each
player on turn reduces exactly $k$ positive heaps by freely chosen positive amounts, not
necessarily equal. The player unable to move loses. The game from $x$ is equivalent to a Nim
heap whose size is the maximum number of legal moves achievable from $x$: its Sprague–Grundy
value is that maximum, including zero for a terminal board. Equivalence compares outcomes
after adding any impartial game, not only the outcome of $x$ in isolation.

Source: Endre Boros, Vladimir Gurvich, Nhan Bao Ho, Kazuhisa Makino and Peter Mursic,
[arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2), 17 January 2017, Theorem 1, p. 3,
and §2, pp. 4–5. -/
theorem equiv_nimHeap_tetris {k : ℕ} (hk : k ∈ Icc 1 n) (hn : n < 2 * k) (x : Fin n → ℕ) :
    SpragueGrundy.Equiv (game k (mem_Icc.mp hk).1 x) (nimHeap (tetris k x)) := by
  let hpos : 0 < k := (mem_Icc.mp hk).1
  induction x using (measure fun v : Fin n → ℕ => ∑ i, v i).wf.induction with
  | h x ih =>
    obtain ⟨g, hg⟩ := sprague_grundy (game k hpos x)
    have mex := spragueGrundyValue_eq_mex_options _ _ hg
    rcases lt_trichotomy g (tetris k x) with h | he | h
    · obtain ⟨y, hm, he⟩ := reaches hpos hn h
      exact (mex.1 y hm (he ▸ ih y (tokens_lt hpos hm))).elim
    · exact he ▸ hg
    · obtain ⟨y, hm, he⟩ := mex.2 _ h
      have hv := ih y (tokens_lt hpos hm)
      have eq := (equiv_nimHeap_iff_eq_of_equiv_nimHeap hv _).mp he
      exact ((decreases hpos hm).ne eq.symm).elim

end MathlibExt.GameTheory.ExactNim
