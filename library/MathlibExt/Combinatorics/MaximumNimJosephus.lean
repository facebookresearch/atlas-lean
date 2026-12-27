/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Nim and the Josephus problem

This file develops Maximum Nim from the paper of Takahashi, Manabe and Miyadera on Maximum Nim and
the Josephus problem. In Maximum Nim with rule function $f : \mathbb{N} \to \mathbb{N}$, a move from
a pile of $x$ stones removes $u$ stones for some $u$ with $1 \le u \le f(x)$; the paper studies the
rule function $f(x) = \lfloor x/k \rfloor$.

## Main definitions

* `MetaMathlibExt.maximumNimMex`: the minimum excludant (mex) of a finite set of natural numbers.
* `MetaMathlibExt.maximumNimGrundy`: the Grundy number $G_f(x)$ of a pile of $x$ stones in
  Maximum Nim with rule function $f$.

## Main statements

* `MetaMathlibExt.maximumNimMex_eq_iff` and `MetaMathlibExt.maximumNimGrundy_eq`: the
  characterization of the mex and the recursive formula for $G_f$.
* `MetaMathlibExt.maximumNimGrundy_div_two_five`, `MetaMathlibExt.maximumNimGrundy_div_two_four`
  and `MetaMathlibExt.maximumNimGrundy_div_two_three`: for the rule function
  $f(x) = \lfloor x/2 \rfloor$, piles of $5$, $4$ and $3$ stones have Grundy numbers $1$, $2$
  and $0$.
* `MetaMathlibExt.maximumNim_sub_div_sub_one_eq`: for $k \ge 2$ and $x$ not a multiple of $k$,
  $x - \lfloor x/k \rfloor - 1 = \lfloor (k-1)x/k \rfloor$. For the rule function
  $f(x) = \lfloor x/k \rfloor$, which is flat at every such $x$, this identifies the position
  $x - f(x) - 1$ with $\lfloor (k-1)x/k \rfloor$.
* `MetaMathlibExt.maximumNimGrundy_div_eq_of_dvd`: for $k \ge 2$ and the rule function
  $f(y) = \lfloor y/k \rfloor$, every positive multiple $x$ of $k$ has Grundy number $x/k$.
* `MetaMathlibExt.maximumNimGrundy_sub_eq_zero`: for $k \ge 2$ and the same rule, every pile below
  $k$ has Grundy number zero.

## Proof outline

For the floor identity, write $(k-1)x = kx - x$. As $x \ge 1$, the core lemma `Nat.mul_sub_div`
gives $\lfloor (kx - x)/k \rfloor = x - (\lfloor (x-1)/k \rfloor + 1)$, and
$\lfloor (x-1)/k \rfloor = \lfloor x/k \rfloor$ because $k$ does not divide $x$
(`Nat.succ_div_of_not_dvd`).

For the Grundy numbers at multiples of $k$, two facts hold for every rule function $f$: the mex of
a finite set is at most its size, so $G_f(y) \le \min(f(y), y)$; and $G_f(y - v) \ne G_f(y)$
whenever $1 \le v \le \min(f(y), y)$, because the mex is not in the set. Write $x = km$ with
$m \ge 1$, so that the moves from $x$ remove $u$ stones for $1 \le u \le m$. Each option has
$G(km - u) \le \lfloor (km - u)/k \rfloor \le m - 1$. For $1 \le u < u' \le m$ the position
$km - u'$ can be reached from $km - u$, because
$u' - u \le m - u \le \lfloor (km - u)/k \rfloor$, so the $m$ values $G(km - u)$ are pairwise
distinct. They are therefore exactly $0, 1, \dots, m - 1$, and their mex is $m$. The paper
derives the result from the rule $G(x) = f(x)$ at the points where $f(x) > f(x - 1)$; the argument
above proves the case needed here directly.

## Implementation notes

The definitions `maximumNimMex` and `maximumNimGrundy`, their completed results and the theorems
`maximumNim_sub_div_sub_one_eq`, `maximumNimGrundy_div_eq_of_dvd`, `maximumNimH_three_zero` and
`maximumNimH_three_two` keep the full names, statements, definition bodies and docstrings they had
in the former wanted module `WantedExt.Combinatorics.MaximumNimJosephusWanted`. Natural-number
division is the floor, and `¬k ∣ x` says that $x$ is not a multiple of $k$. In the floor identity,
$x \ge 1$, $\lfloor x/k \rfloor + 1 \le x$ and $k - 1 \ge 1$, so every truncated subtraction in the
statement is an ordinary difference. `maximumNimGrundy` allows the moves
$1 \le u \le \min(f(x), x)$, which for the rule function $f(x) = \lfloor x/k \rfloor$ with
$k \ge 1$ are the moves $1 \le u \le f(x)$ of the paper. `maximumNimGrundy_div_eq_of_dvd` keeps
the hypotheses $k \ge 2$ and $1 \le x$ of its wanted statement. Its proof uses the first only
through $k \ge 1$, and the conclusion also holds for $x = 0$, whose Grundy number is $0$.

## References

* Shoei Takahashi, Hikaru Manabe, and Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
  INTEGERS 24 (2024), Article G5, pp. 1–16 (<https://math.colgate.edu/~integers/yg5/yg5.pdf>).
  Lemma 6(ii), p. 11, gives the growth bound `maximumNimH_succ_le`.

* Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and Josephus Problem*,
  arXiv:2403.19308v1 (2024) (<https://arxiv.org/abs/2403.19308>). Definition 2.1 in Section 2
  defines the mex and the Grundy numbers. In Section 3, Lemma 3.1(i) states that $G(x) = x/k$ when
  $x$ is a multiple of $k$; the paper derives it from Lemma 2.3(ii), $G(x) = f(x)$ when
  $f(x) > f(x - 1)$, which it states without proof. Equation (1) in the proof of Lemma 3.1 is the
  floor identity, displayed without proof and without the hypothesis that $k$ does not divide $x$,
  which it needs: at a positive multiple $x$ of $k$ the right side exceeds the left side by one.
  The docstrings cite the published version, *Maximum Nim and the Josephus Problem*, INTEGERS 24
  (2024), Article G5.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Minimum excludant of a finite set.** For a finite set $s$ of natural numbers,
$\operatorname{mex}(s)$ is the least natural number that does not belong to $s$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 2. -/
public def maximumNimMex (s : Finset ℕ) : ℕ :=
  Nat.find (show ∃ m, m ∉ s by
    let M := (insert 0 s).max' (by simp)
    refine ⟨M + 1, ?_⟩
    intro h
    have hle : M + 1 ≤ M := Finset.le_max' (insert 0 s) (M + 1) (by simp [h])
    omega)

/-- **Characterization of the minimum excludant.** Let $s$ be a finite set of natural numbers and
$m$ a natural number. Then $\operatorname{mex}(s)$, the least natural number not in $s$, equals $m$
if and only if $m \notin s$ and every natural number $n < m$ lies in $s$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 2. -/
public theorem maximumNimMex_eq_iff (s : Finset ℕ) (m : ℕ) :
    maximumNimMex s = m ↔ m ∉ s ∧ ∀ n < m, n ∈ s := by
  unfold maximumNimMex
  rw [Nat.find_eq_iff]
  simp

/-- **Grundy numbers of Maximum Nim.** For a rule function $f : \mathbb{N} \to \mathbb{N}$, the
Grundy number $G_f(x)$ of a pile of $x$ stones in Maximum Nim is defined by recursion on $x$ as the
mex (least natural number not in the set) of $\{G_f(x - u) : 1 \le u \le \min(f(x), x)\}$, the
Grundy numbers of the positions reachable from $x$ by removing $u$ stones.

Taking $\min(f(x), x)$ makes the definition total; under the source's hypotheses on $f$, which
include $f(0) = 0$, it does not change the legal moves.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 2. -/
public def maximumNimGrundy (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  maximumNimMex <|
    (Finset.Icc 1 (min (f x) x)).attach.image fun u =>
      maximumNimGrundy f (x - u.1)
termination_by x
decreasing_by
  have hu := u.property
  simp only [Finset.mem_Icc] at hu
  omega

/-- **Recursive formula for Maximum Nim Grundy numbers.** For every rule function
$f : \mathbb{N} \to \mathbb{N}$ and every pile size $x \in \mathbb{N}$, the Grundy number $G_f(x)$
of a pile of $x$ stones in Maximum Nim with rule function $f$ equals the mex (least natural number
not in the set) of $\{G_f(x - u) : 1 \le u \le \min(f(x), x)\}$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 2. -/
public theorem maximumNimGrundy_eq (f : ℕ → ℕ) (x : ℕ) :
    maximumNimGrundy f x =
      maximumNimMex ((Finset.Icc 1 (min (f x) x)).attach.image fun u =>
        maximumNimGrundy f (x - u.1)) := by
  rw [maximumNimGrundy]

/-- The `k=2` Grundy calculation starts with `G(0)=0`; this private computation
supports the requested examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_zero : maximumNimGrundy (· / 2) 0 = 0 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num

/-- For the `k=2` rule, `G(1)=0`; this private computation supports the requested
examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_one : maximumNimGrundy (· / 2) 1 = 0 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num

/-- For the `k=2` rule, `G(2)=1`; this private computation supports the requested
examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_two : maximumNimGrundy (· / 2) 2 = 1 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num [maximumNimGrundy_div_two_one]

/-- For the `k=2` rule, `G(3)=0`; this private computation supports the requested
examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_three_aux :
    maximumNimGrundy (· / 2) 3 = 0 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num [maximumNimGrundy_div_two_two]

/-- For the `k=2` rule, `G(4)=2`; this private computation supports the requested
examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_four_aux :
    maximumNimGrundy (· / 2) 4 = 2 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num
  constructor
  · intro x hx₁ hx₂
    interval_cases x <;>
      norm_num [maximumNimGrundy_div_two_three_aux, maximumNimGrundy_div_two_two]
  · intro n hn
    interval_cases n
    · exact ⟨1, by norm_num, maximumNimGrundy_div_two_three_aux⟩
    · exact ⟨2, by norm_num, maximumNimGrundy_div_two_two⟩

/-- For the `k=2` rule, `G(5)=1`; this private computation supports the requested
examples and introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
private theorem maximumNimGrundy_div_two_five_aux :
    maximumNimGrundy (· / 2) 5 = 1 := by
  rw [maximumNimGrundy, maximumNimMex_eq_iff]
  norm_num
  constructor
  · intro x hx₁ hx₂
    interval_cases x <;>
      norm_num [maximumNimGrundy_div_two_four_aux, maximumNimGrundy_div_two_three_aux]
  · exact ⟨2, by norm_num, maximumNimGrundy_div_two_three_aux⟩

/-- **Grundy number of a pile of five in halving Maximum Nim.** In Maximum Nim with rule
function $f(x) = \lfloor x/2 \rfloor$, a pile of $5$ stones has Grundy number $1$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
public theorem maximumNimGrundy_div_two_five : maximumNimGrundy (· / 2) 5 = 1 := by
  exact maximumNimGrundy_div_two_five_aux

/-- **Grundy number of a pile of four in halving Maximum Nim.** In Maximum Nim with rule
function $f(x) = \lfloor x/2 \rfloor$, a pile of $4$ stones has Grundy number $2$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
public theorem maximumNimGrundy_div_two_four : maximumNimGrundy (· / 2) 4 = 2 := by
  exact maximumNimGrundy_div_two_four_aux

/-- **Grundy number of a pile of three in halving Maximum Nim.** In Maximum Nim with rule
function $f(x) = \lfloor x/2 \rfloor$, a pile of $3$ stones has Grundy number $0$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
public theorem maximumNimGrundy_div_two_three : maximumNimGrundy (· / 2) 3 = 0 := by
  exact maximumNimGrundy_div_two_three_aux

/-- **Floor identity for non-multiples in Maximum Nim.** Let $k \ge 2$ and $x$ be natural numbers
such that $x$ is not a multiple of $k$. Then
$x - \lfloor x/k \rfloor - 1 = \lfloor (k-1)x/k \rfloor$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 2 (`integers-2024-G5-lem-2`). -/
theorem maximumNim_sub_div_sub_one_eq (k x : ℕ) (hk : 2 ≤ k)
    (hxk : ¬k ∣ x) :
    x - x / k - 1 = (k - 1) * x / k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hxk (Nat.dvd_zero k)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hx
  have ha : a < k * (a + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_mul_of_pos_left (a + 1) (by omega))
  rw [Nat.succ_div_of_not_dvd hxk, Nat.sub_one_mul, Nat.mul_sub_div a k (a + 1) ha, Nat.sub_sub]

/-- The mex of a finite set is at most the size of the set, so a Grundy number is at most the
number $\min(f(y), y)$ of moves from its position. -/
private theorem maximumNimGrundy_le_min_rule (f : ℕ → ℕ) (y : ℕ) :
    maximumNimGrundy f y ≤ min (f y) y := by
  have h := (maximumNimMex_eq_iff _ (maximumNimGrundy f y)).mp (maximumNimGrundy_eq f y).symm
  calc maximumNimGrundy f y = (Finset.range (maximumNimGrundy f y)).card :=
        (Finset.card_range _).symm
    _ ≤ ((Finset.Icc 1 (min (f y) y)).attach.image fun u => maximumNimGrundy f (y - u.1)).card :=
        Finset.card_le_card fun n hn => h.2 n (Finset.mem_range.mp hn)
    _ ≤ (Finset.Icc 1 (min (f y) y)).attach.card := Finset.card_image_le
    _ = min (f y) y := by simp

/-- A position reachable in one move has a Grundy number different from the current one, because
the mex of a set is not in the set. -/
private theorem maximumNimGrundy_sub_ne_of_move (f : ℕ → ℕ) (y v : ℕ) (hv : 1 ≤ v)
    (hvy : v ≤ min (f y) y) : maximumNimGrundy f (y - v) ≠ maximumNimGrundy f y := by
  intro heq
  have h := ((maximumNimMex_eq_iff _ (maximumNimGrundy f y)).mp (maximumNimGrundy_eq f y).symm).1
  exact h (Finset.mem_image.mpr ⟨⟨v, Finset.mem_Icc.mpr ⟨hv, hvy⟩⟩, Finset.mem_attach _ _, heq⟩)

/-- Let `W` be a finite set of `N` natural numbers and `g : ℕ → ℕ`. If `g a < N` for every
`a ∈ W` and `g a ≠ g b` for all `a < b` in `W`, then `g` maps `W` onto `Finset.range N`. -/
private theorem image_eq_range_of_lt_of_ne (W : Finset ℕ) (g : ℕ → ℕ) (N : ℕ)
    (hW : W.card = N) (hlt : ∀ a ∈ W, g a < N) (hne : ∀ a ∈ W, ∀ b ∈ W, a < b → g a ≠ g b) :
    W.image g = Finset.range N := by
  have hinj : Set.InjOn g W := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hne a ha b hb h)
    · exact h
    · exact absurd hab.symm (hne b hb a ha h)
  have hmaps : Set.MapsTo g (↑W : Set ℕ) (↑(Finset.range N) : Set ℕ) :=
    fun a ha => Finset.mem_range.mpr (hlt a ha)
  exact Finset.image_eq_iff_surjOn_mapsTo.mpr
    ⟨Finset.surjOn_of_injOn_of_card_le g hmaps hinj (by rw [Finset.card_range, hW]), hmaps⟩

private theorem maximumNim_recurrence_succ (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (step : ∀ n, f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n + 1) (n : ℕ) :
    (f n < f (n + 1) → maximumNimGrundy f (n + 1) = f (n + 1)) ∧
    (f (n + 1) = f n → maximumNimGrundy f (n + 1) = maximumNimGrundy f (n - f n)) := by
  let G := maximumNimGrundy f
  let d (t : ℕ) := t - f t
  have hbound (t : ℕ) : f t ≤ t := by
    induction t with
    | zero => simp [hf0]
    | succ t ih => exact (step t).2.trans (Nat.add_le_add_right ih 1)
  have hfmono : Monotone f := monotone_nat_of_le_succ fun t => (step t).1
  have hdmono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro t
    have ht := (step t).2
    dsimp [d]
    omega
  have hG (t : ℕ) : G t ≤ f t :=
    (maximumNimGrundy_le_min_rule f t).trans (min_le_left _ _)
  have sep (a b : ℕ) (hab : a < b) (ha : d b ≤ a) : G a ≠ G b := by
    change b - f b ≤ a at ha
    have hm : b - a ≤ min (f b) b := le_min (by omega) (by omega)
    have hs : b - (b - a) = a := by omega
    simpa only [hs] using maximumNimGrundy_sub_ne_of_move f b (b - a) (by omega) hm
  -- The window at `n` contains each Grundy value from zero to `f n` exactly once.
  have cover (a : ℕ) (ha : a ≤ f n) : ∃ y, d n ≤ y ∧ y ≤ n ∧ G y = a := by
    let W := Finset.Icc (d n) n
    have hcard : W.card = f n + 1 := by
      rw [Nat.card_Icc]
      dsimp [d]
      have h := hbound n
      omega
    have heq : W.image G = Finset.range (f n + 1) := by
      refine image_eq_range_of_lt_of_ne W G (f n + 1) hcard (fun y hy => ?_)
        (fun u hu v hv h => ?_)
      · exact Nat.lt_succ_of_le ((hG y).trans (hfmono (Finset.mem_Icc.mp hy).2))
      · exact sep u v h ((hdmono (Finset.mem_Icc.mp hv).2).trans (Finset.mem_Icc.mp hu).1)
    have hain : a ∈ W.image G := heq ▸ Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hain
    exact ⟨y, (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2, hey⟩
  have mex (x v : ℕ) : G x = v ↔
      (¬ ∃ y, d x ≤ y ∧ y < x ∧ G y = v) ∧
        (∀ a < v, ∃ y, d x ≤ y ∧ y < x ∧ G y = a) := by
    let T := (Finset.Icc 1 (min (f x) x)).attach.image (fun u => G (x - u.1))
    have mem (a : ℕ) : a ∈ T ↔ ∃ y, d x ≤ y ∧ y < x ∧ G y = a := by
      constructor
      · intro ha
        obtain ⟨⟨u, hu⟩, -, h⟩ := Finset.mem_image.mp ha
        obtain ⟨hu₁, hu₂⟩ := Finset.mem_Icc.mp hu
        have huf := hu₂.trans (min_le_left _ _)
        have hux := hu₂.trans (min_le_right _ _)
        exact ⟨x - u, by dsimp [d]; omega, by omega, h⟩
      · rintro ⟨y, hy₁, hy₂, hy₃⟩
        change x - f x ≤ y at hy₁
        have hm : x - y ∈ Finset.Icc 1 (min (f x) x) :=
          Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (Nat.sub_le _ _)⟩
        refine Finset.mem_image.mpr ⟨⟨x - y, hm⟩, Finset.mem_attach _ _, ?_⟩
        simpa only [show x - (x - y) = y by omega] using hy₃
    have hg : G x = maximumNimMex T := maximumNimGrundy_eq f x
    rw [hg, maximumNimMex_eq_iff, mem v]
    simp only [mem]
  constructor
  · intro hrise
    have hs : f (n + 1) = f n + 1 := by have ht := (step n).2; omega
    have hd : d (n + 1) = d n := by dsimp [d]; omega
    apply (mex _ _).mpr
    constructor
    · rintro ⟨y, -, hy, h⟩
      have hle := (hG y).trans (hfmono (show y ≤ n by omega))
      omega
    · intro a ha
      obtain ⟨y, hy₁, hy₂, hy₃⟩ := cover a (by omega)
      exact ⟨y, hd.symm ▸ hy₁, by omega, hy₃⟩
  · intro hflat
    have hd : d (n + 1) = d n + 1 := by
      have h := hbound n
      dsimp [d]
      omega
    change G (n + 1) = G (d n)
    apply (mex _ _).mpr
    constructor
    · rintro ⟨y, hy₁, hy₂, hy₃⟩
      have hy₃' := hdmono (show y ≤ n by omega)
      exact sep (d n) y (by omega) hy₃' hy₃.symm
    · intro a ha
      have hdn : d n ≤ n := Nat.sub_le _ _
      have hle := (hG (d n)).trans (hfmono hdn)
      obtain ⟨y, hy₁, hy₂, hy₃⟩ := cover a (by omega)
      have hne : y ≠ d n := by
        intro h
        subst y
        omega
      exact ⟨y, by omega, by omega, hy₃⟩

private theorem maximumNim_step (f : ℕ → ℕ)
    (hf : ∀ m, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1) (n : ℕ) :
    f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n + 1 := by
  simpa only [Nat.add_sub_cancel] using hf (n + 1) (by omega)

/-- **Grundy number where the rule function increases.** Let $f : \mathbb{N} \to \mathbb{N}$
satisfy $f(0) = 0$ and $f(m-1) \le f(m) \le f(m-1) + 1$ for every $m \ge 1$, and let $G$ be the
Grundy number of Maximum Nim with rule function $f$. If $x \ge 1$ and $f(x-1) < f(x)$, then
$G(x) = f(x)$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 1(i) (`integers-2024-G5-lem-1`). -/
public theorem maximumNimGrundy_eq_rule_of_lt (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf : ∀ m, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    (x : ℕ) (hx : 1 ≤ x) (hfx : f (x - 1) < f x) :
    maximumNimGrundy f x = f x := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have h := maximumNim_recurrence_succ f hf0 (maximumNim_step f hf) n
  exact h.1 (by simpa only [Nat.add_sub_cancel] using hfx)

/-- **Grundy number where the rule function is flat.** Let $f : \mathbb{N} \to \mathbb{N}$
satisfy $f(0) = 0$ and $f(m-1) \le f(m) \le f(m-1) + 1$ for every $m \ge 1$, and let $G$ be the
Grundy number of Maximum Nim with rule function $f$. If $x \ge 1$ and $f(x) = f(x-1)$, then
$G(x) = G(x - f(x) - 1)$.

Here $x - f(x) - 1 \ge 0$, since the hypotheses give $f(x) = f(x-1) \le x - 1$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 1(ii) (`integers-2024-G5-lem-1`). -/
public theorem maximumNimGrundy_eq_sub_rule_succ (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf : ∀ m, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    (x : ℕ) (hx : 1 ≤ x) (hfx : f x = f (x - 1)) :
    maximumNimGrundy f x = maximumNimGrundy f (x - f x - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hn : f (n + 1) = f n := by simpa only [Nat.add_sub_cancel] using hfx
  have hindex : n + 1 - f (n + 1) - 1 = n - f n := by omega
  rw [hindex]
  exact (maximumNim_recurrence_succ f hf0 (maximumNim_step f hf) n).2 hn

/-- **Maximum Nim Grundy numbers at multiples of the divisor.** Let $k \ge 2$ and let $G$ be
the Grundy number of Maximum Nim with rule function $f(y) = \lfloor y/k \rfloor$. Every positive
multiple $x$ of $k$ satisfies $G(x) = x/k$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 3(i) (`integers-2024-G5-lem-3`). -/
theorem maximumNimGrundy_div_eq_of_dvd (k x : ℕ) (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hkx : k ∣ x) :
    maximumNimGrundy (· / k) x = x / k := by
  obtain ⟨m, rfl⟩ := hkx
  have hk0 : 0 < k := by omega
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h] at hx
  have hmk : k * m / k = m := Nat.mul_div_cancel_left m hk0
  have hmin : min (k * m / k) (k * m) = m := by
    rw [hmk]
    exact min_eq_left (Nat.le_mul_of_pos_left m hk0)
  -- Every option `k * m - u` has Grundy number at most `(k * m - u) / k < m`.
  have hlt : ∀ u, 1 ≤ u → u ≤ m → maximumNimGrundy (· / k) (k * m - u) < m := by
    intro u hu hum
    calc maximumNimGrundy (· / k) (k * m - u) ≤ min ((k * m - u) / k) (k * m - u) :=
          maximumNimGrundy_le_min_rule _ _
      _ ≤ (k * m - u) / k := min_le_left _ _
      _ < m := by
        rw [Nat.div_lt_iff_lt_mul hk0, Nat.mul_comm m k]
        have : k ≤ k * m := Nat.le_mul_of_pos_right k hm
        omega
  -- The options have pairwise distinct Grundy numbers: `k * m - u'` is reachable from
  -- `k * m - u` when `u < u'`.
  have hne : ∀ u u', 1 ≤ u → u < u' → u' ≤ m →
      maximumNimGrundy (· / k) (k * m - u') ≠ maximumNimGrundy (· / k) (k * m - u) := by
    intro u u' hu huu' hu'm
    have hmove : u' - u ≤ min ((k * m - u) / k) (k * m - u) := by
      have h₁ : k * (u + (u' - u)) ≤ k * m := Nat.mul_le_mul_left k (by omega)
      have h₂ : u ≤ k * u := Nat.le_mul_of_pos_left u hk0
      rw [Nat.mul_add] at h₁
      refine le_min ?_ (by omega)
      rw [Nat.le_div_iff_mul_le hk0, Nat.mul_comm (u' - u) k]
      omega
    have h := maximumNimGrundy_sub_ne_of_move (· / k) (k * m - u) (u' - u) (by omega) hmove
    rwa [show k * m - u - (u' - u) = k * m - u' by omega] at h
  rw [hmk, maximumNimGrundy_eq, maximumNimMex_eq_iff]
  have himage : ((Finset.Icc 1 (min (k * m / k) (k * m))).attach.image
      fun u => maximumNimGrundy (· / k) (k * m - u.1)) =
      (Finset.Icc 1 m).image fun u => maximumNimGrundy (· / k) (k * m - u) := by
    ext v
    simp [hmin]
  -- The `m` option values lie in `range m` and are distinct, so they fill `range m`.
  have hfill : ((Finset.Icc 1 m).image fun u => maximumNimGrundy (· / k) (k * m - u)) =
      Finset.range m := by
    refine image_eq_range_of_lt_of_ne (Finset.Icc 1 m) _ m (by simp) (fun u hu => ?_)
      (fun u hu u' hu' h => ?_)
    · exact hlt u (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2
    · exact (hne u u' (Finset.mem_Icc.mp hu).1 h (Finset.mem_Icc.mp hu').2).symm
  rw [himage, hfill]
  exact ⟨Finset.notMem_range_self, fun n hn => Finset.mem_range.mpr hn⟩

-- The hypothesis `2 ≤ k` matches the source statement; the bounds on `j` suffice for the proof.
set_option linter.unusedVariables false in
/-- **Floor-rule Maximum Nim: positions below k have Grundy number zero.** For every natural
number $k \ge 2$ and every natural number $j$ with $1 \le j \le k$, a pile of $k - j$ stones has
Grundy number $0$ in Maximum Nim with rule function $f(y) = \lfloor y/k \rfloor$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 3(iii) (`integers-2024-G5-lem-3`). -/
public theorem maximumNimGrundy_sub_eq_zero (k j : ℕ) (hk : 2 ≤ k)
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    maximumNimGrundy (· / k) (k - j) = 0 := by
  have hdiv : (k - j) / k = 0 := Nat.div_eq_of_lt (by omega)
  have hempty : (Finset.Icc 1 (min ((k - j) / k) (k - j))).attach = ∅ := by
    simp [hdiv]
  rw [maximumNimGrundy_eq, maximumNimMex_eq_iff, hempty, Finset.image_empty]
  simp

/-- **A Maximum Nim non-divisibility lemma for $s < t$.** Let $k, n, t, h, s, i$ be natural
numbers with $h \ge 1$, $k = nt + h$, $h \le n$ and $s < t$. If $1 \le i \le n$, then $k$ does
not divide $n(k - s) - i$.

The hypotheses force $n \ge 1$, $s < k$ and $i \le n(k - s)$, so both subtractions are ordinary
differences of natural numbers.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 4(i) (`integers-2024-G5-lem-4`). -/
public theorem maximumNim_not_dvd_mul_sub_of_lt (k n t h s i : ℕ)
    (hh : 1 ≤ h)
    (hdecomp : k = n * t + h) (hhn : h ≤ n) (hst : s < t)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    ¬k ∣ n * (k - s) - i := by
  have hoffset : n * s + i < k := calc
    n * s + i ≤ n * (s + 1) := by rw [Nat.mul_succ]; exact Nat.add_le_add_left hin _
    _ ≤ n * t := Nat.mul_le_mul_left n hst
    _ < k := by omega
  have hle : n * s + i ≤ n * k :=
    hoffset.le.trans (Nat.le_mul_of_pos_left k (hh.trans hhn))
  rw [Nat.mul_sub, Nat.sub_sub, Nat.dvd_sub_iff_right hle (Nat.dvd_mul_left k n)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hoffset

/-- **A Maximum Nim non-divisibility lemma for $i \ne h$.** Let $k, n, t, h, i$ be natural numbers
with $t \ge 1$, $h \ge 1$, $k = nt + h$ and $h \le n$. If $1 \le i \le n$ and $i \ne h$, then $k$
does not divide $n(k - t) - i$.

The hypotheses force $n \ge 1$, $t \le k$ and $i \le n(k - t)$, so both subtractions are ordinary
differences of natural numbers.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 4(ii) (`integers-2024-G5-lem-4`). -/
public theorem maximumNim_not_dvd_mul_sub_of_ne (k n t h i : ℕ)
    (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hdecomp : k = n * t + h) (hhn : h ≤ n)
    (hi : 1 ≤ i) (hin : i ≤ n) (hih : i ≠ h) :
    ¬k ∣ n * (k - t) - i := by
  have htk : t < k := by
    have htn : t ≤ n * t := Nat.le_mul_of_pos_left t (hh.trans hhn)
    omega
  have hik : i ≤ n * (k - t) :=
    hin.trans (Nat.le_mul_of_pos_right n (Nat.sub_pos_of_lt htk))
  have hnk : n < k := by
    have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n ht
    omega
  have hdecompZ : (k : ℤ) = (n : ℤ) * t + h := by exact_mod_cast hdecomp
  -- Over the integers the offset from the multiple `k * (n - 1)` is `h - i`.
  have hmul : (n : ℤ) * ((k : ℤ) - t) - i = (k : ℤ) * ((n : ℤ) - 1) + ((h : ℤ) - i) := by
    have hnt : (n : ℤ) * t = k - h := by omega
    rw [mul_sub, hnt, mul_sub, mul_one, mul_comm (n : ℤ) (k : ℤ)]
    omega
  intro hdvd
  have hdvdZ := Int.natCast_dvd_natCast.mpr hdvd
  rw [Nat.cast_sub hik, Nat.cast_mul, Nat.cast_sub htk.le, hmul] at hdvdZ
  have hoffset : (k : ℤ) ∣ (h : ℤ) - i := by
    simpa only [add_sub_cancel_left] using
      Int.dvd_sub hdvdZ (dvd_mul_right (k : ℤ) ((n : ℤ) - 1))
  have hsmall : ((h : ℤ) - i).natAbs < (k : ℤ).natAbs := by
    rcases le_or_gt i h with hle | hlt
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
    · rw [← Int.natAbs_neg ((h : ℤ) - i)]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hoffset hsmall
  exact hih (by omega)

/-- **The Maximum Nim map $h_k$.** For natural numbers $k$ and $x$, let
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$. The paper takes $k \ge 2$; for $k \le 1$ the definition
gives $h_k(x) = x + 1$, because $k - 1$ is truncated to $0$ and $\lfloor x/0 \rfloor$ is taken to
be $0$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Definition 3.1. -/
public def maximumNimH (k x : ℕ) : ℕ := x + x / (k - 1) + 1

/-- **The Maximum Nim map $h_k$ is strictly increasing.** Let $k \ge 2$ be a natural number and
let $h_k$ be the map $x \mapsto x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers. For all
natural numbers $x$ and $x'$ with $x < x'$, we have $h_k(x) < h_k(x')$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 6(i) (`integers-2024-G5-lem-6`). -/
public theorem maximumNimH_strictMono (k x x' : ℕ) (hk : 2 ≤ k) (hxx' : x < x') :
    maximumNimH k x < maximumNimH k x' := by
  have hdiv : x / (k - 1) ≤ x' / (k - 1) :=
    Nat.div_le_div hxx'.le le_rfl (by omega)
  exact Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le hxx' hdiv)

-- Keep the source's hypothesis and its binder name even though the bound holds for every `k`.
set_option linter.unusedVariables false in
/-- **The Maximum Nim map $h_k$ exceeds its argument.** Let $k \ge 2$ be a natural number and let
$h_k$ be the map $x \mapsto x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers. Every natural
number $x$ satisfies $x < x + 1 \le h_k(x)$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 6(ii) (`integers-2024-G5-lem-6`). -/
public theorem maximumNimH_succ_le (k x : ℕ) (hk : 2 ≤ k) :
    x < x + 1 ∧ x + 1 ≤ maximumNimH k x := by
  refine ⟨Nat.lt_succ_self x, ?_⟩
  unfold maximumNimH
  generalize x / (k - 1) = q
  omega

/-- **The value $h_3(0) = 1$ of the Maximum Nim map.** For the map
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers, we have $h_3(0) = 1$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Definition 3.1. -/
public theorem maximumNimH_three_zero : maximumNimH 3 0 = 1 := by
  decide

/-- **The value $h_3(2) = 4$ of the Maximum Nim map.** For the map
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers, we have $h_3(2) = 4$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Definition 3.1. -/
public theorem maximumNimH_three_two : maximumNimH 3 2 = 4 := by
  decide

/-- **Linear bounds on h_k and their iterates.** Let $k \ge 2$ be a natural number, let
$h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on natural numbers, and define the real maps
$h_k^-(x) = x + \frac{x}{k-1}$ and $h_k^+(x) = x + \frac{x}{k-1} + 1$. Writing $g^p$ for the
$p$-fold iterate of a map $g$, for all natural numbers $p$ and $x$: (i)
$(h_k^-)^p(x) = \left(\frac{k}{k-1}\right)^p x$, (ii)
$(h_k^+)^p(x) = \left(\frac{k}{k-1}\right)^p (x + k - 1) - (k - 1)$, and (iii)
$h_k^-(x) \le h_k(x) \le h_k^+(x)$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 7 (`integers-2024-G5-lem-7`). -/
public theorem maximumNimH_iterate_bounds (k : ℕ) (hk : 2 ≤ k) :
    let hMinus : ℝ → ℝ := fun x => x + x / ((k : ℝ) - 1)
    let hPlus : ℝ → ℝ := fun x => x + x / ((k : ℝ) - 1) + 1
    (∀ (p x : ℕ), Nat.iterate hMinus p x = ((k : ℝ) / (k - 1)) ^ p * x) ∧
    (∀ (p x : ℕ), Nat.iterate hPlus p x = ((k : ℝ) / (k - 1)) ^ p * (x + k - 1) - (k - 1)) ∧
    (∀ x : ℕ, hMinus x ≤ maximumNimH k x ∧ (maximumNimH k x : ℝ) ≤ hPlus x) := by
  intro hMinus hPlus
  let d : ℝ := (k : ℝ) - 1
  let a : ℝ := (k : ℝ) / d
  have hdNat : 0 < k - 1 := by omega
  have hdCast : ((k - 1 : ℕ) : ℝ) = d := by
    dsimp only [d]
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hd : 0 < d := by
    rw [← hdCast]
    exact_mod_cast hdNat
  have hMinus_mul (y : ℝ) : hMinus y = a * y := by
    change y + y / ((k : ℝ) - 1) = ((k : ℝ) / ((k : ℝ) - 1)) * y
    have hd' : (k : ℝ) - 1 ≠ 0 := ne_of_gt hd
    field_simp [hd']
    ring
  -- Translation by `d` turns the upper map into multiplication by `a`.
  have hPlus_shift (y : ℝ) : hPlus y + d = a * (y + d) := by
    change hMinus y + 1 + d = _
    have had : a * d = (k : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd)
    rw [hMinus_mul, mul_add, had]
    dsimp only [d]
    ring
  have lower (p : ℕ) (y : ℝ) : Nat.iterate hMinus p y = a ^ p * y := by
    induction p with
    | zero => simp
    | succ p ih => rw [Function.iterate_succ_apply', hMinus_mul, ih, pow_succ', mul_assoc]
  have upper (p : ℕ) (y : ℝ) : Nat.iterate hPlus p y + d = a ^ p * (y + d) := by
    induction p with
    | zero => simp
    | succ p ih => rw [Function.iterate_succ_apply', hPlus_shift, ih, pow_succ', mul_assoc]
  refine ⟨fun p x => lower p x, fun p x => ?_, fun x => ?_⟩
  · simpa only [d, add_sub_assoc] using eq_sub_of_add_eq (upper p x)
  · let q : ℝ := (x / (k - 1) : ℕ)
    let r : ℝ := (x % (k - 1) : ℕ)
    have hqr : r + d * q = (x : ℝ) := by
      dsimp only [r, q]
      rw [← hdCast]
      exact_mod_cast Nat.mod_add_div x (k - 1)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hrd : r < d := by
      dsimp only [r]
      rw [← hdCast]
      exact_mod_cast Nat.mod_lt x hdNat
    have hlo : q ≤ (x : ℝ) / d := (le_div_iff₀ hd).2 (by
      rw [mul_comm q d]
      linarith only [hqr, hr0])
    have hhi : (x : ℝ) / d ≤ q + 1 := (div_le_iff₀ hd).2 (by
      rw [add_mul, one_mul, mul_comm q d]
      linarith only [hqr, hrd])
    have hh : (maximumNimH k x : ℝ) = (x : ℝ) + q + 1 := by
      simp [maximumNimH, q]
    change (x : ℝ) + (x : ℝ) / d ≤ (maximumNimH k x : ℝ) ∧
      (maximumNimH k x : ℝ) ≤ (x : ℝ) + (x : ℝ) / d + 1
    rw [hh]
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

end

end MetaMathlibExt
