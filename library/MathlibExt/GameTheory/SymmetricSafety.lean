/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.TwoByTwo
import Mathlib.Tactic

/-!
# Safety and indifference in symmetric two-action games

Equalizing one's own payoffs across opponent actions is different from making the opponent
indifferent. We compare both requirements to the actual expected payoffs of arbitrary lotteries.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.9, p. 96. It gives the symmetric table and asks
to compare optimal safety play and a mixed Nash equilibrium without ordering its entries. The
hypotheses of the comparison are added here, and its conclusions are derived under them; the
classification and the boundary conventions are also proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SymmetricSafety

open Convexity LemkeHowsonWanted TwoByTwo Set

/-- **Symmetric two-action payoff table.**
Both players have the same two actions. With equal choices the two real returns are both $a$
for action zero and both $d$ for action one. When choices differ, the player taking zero gets
$b$ and the player taking one gets $c$. The matrix records a player's own return with own
action first; the other player's matrix is its transpose. No order on the entries is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, specifies this payoff table and asks for a safety and Nash
comparison. The indexing is the convention used here. -/
def table (a b c d : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a, b], ![c, d]]

private abbrev Mix := StdSimplex ℝ (Fin 2)
private abbrev p (x : Mix) := x.weights 0
private noncomputable def coin (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨q, hq⟩
private theorem wt (q : ℝ) (hq) : p (coin q hq) = q := by simp [coin, p]
private theorem bounds (x : Mix) : p x ∈ Icc 0 1 := ⟨x.nonneg 0, x.weights_apply_le_one 0⟩
private def line (u v t : ℝ) := v + (u - v) * t
private def worst (a b c d t : ℝ) := min (line a c t) (line b d t)

private theorem expected (a b c d : ℝ) (x y : Mix) : bilinPayoff (table a b c d) x y =
    p y * line a c (p x) + (1 - p y) * line b d (p x) := by
  have second (z : Mix) : z.weights 1 = 1 - p z := by linarith [z.total_fin_two]
  simp [bilinPayoff, table, Fin.sum_univ_two, second, p, line]; ring

private theorem payoff_swap (a b c d : ℝ) (x y : Mix) :
    bilinPayoff (Function.swap (table a b c d)) x y = bilinPayoff (table a b c d) y x := by
  simp only [bilinPayoff, Function.swap, Fin.sum_univ_two]; ring

private theorem guarantee (a b c d v : ℝ) (x : Mix) :
    (∀ y, v ≤ bilinPayoff (table a b c d) x y) ↔ v ≤ worst a b c d (p x) := by
  rw [worst, le_min_iff]; constructor
  · intro h
    have h₀ := h (coin 0 ⟨le_rfl, zero_le_one⟩); have h₁ := h (coin 1 ⟨zero_le_one, le_rfl⟩)
    simp only [expected, wt] at h₀ h₁; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩ y; rw [expected]; have hy := bounds y
    nlinarith only [mul_nonneg hy.1 (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hr)]

/-- **The common optimal safety level.**
For a symmetric game with real row payoffs $(a,b;c,d)$ and the transposed column matrix, put
$M=\max\{\min(a,b),\min(c,d)\}$. If $(a-b)(c-d)<0$, the level is the larger of $M$ and
$(ad-bc)/(a-b-c+d)$; the strict crossing makes its denominator nonzero. Otherwise it is $M$.
The comparison includes coincident payoff lines and equality at an endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks for optimal safety strategies of the displayed game.
The piecewise level for all real matrices of that form is derived and proved here. -/
noncomputable def level (a b c d : ℝ) :=
  if (a - b) * (c - d) < 0 then max (max (min c d) (min a b)) ((a * d - b * c) / (a - b - c + d))
  else max (min c d) (min a b)

private theorem seg (a b l x u : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    line a b x ≤ max (line a b l) (line a b u) := by
  rcases le_total a b with h | h
  · refine le_trans ?_ (le_max_left (line a b l) (line a b u))
    unfold line; exact add_le_add_right (mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr h)) b
  · refine le_trans ?_ (le_max_right (line a b l) (line a b u))
    unfold line; exact add_le_add_right (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)) b

private theorem root {u v : ℝ} (h : u * v < 0) : u - v ≠ 0 ∧ -v / (u - v) ∈ Ioo (0 : ℝ) 1 := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hd : 0 < u - v := by linarith
    exact ⟨hd.ne', div_pos (by linarith) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : u - v < 0 := by linarith
    exact ⟨hd.ne, div_pos_of_neg_of_neg (by linarith) hd, (div_lt_iff_of_neg hd).mpr (by linarith)⟩

private theorem cross {a b c d : ℝ} (h : (a - b) * (c - d) < 0) :
    a - b - c + d ≠ 0 ∧ (d - c) / (a - b - c + d) ∈ Ioo (0 : ℝ) 1 := by
  have hh := root h; convert hh using 1 <;> ring_nf

private theorem lines_at {a b c d : ℝ} (hd : a - b - c + d ≠ 0) :
    let s := (d - c) / (a - b - c + d)
    let v := (a * d - b * c) / (a - b - c + d)
    line a c s = v ∧ line b d s = v := by
  dsimp [line]; constructor <;> field_simp <;> ring

private theorem maximum_mem {S : Set ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : max x y ∈ S := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem peak (a b c d : ℝ) :
    IsGreatest (Set.range fun x : Mix => worst a b c d (p x)) (level a b c d) := by
  let F := worst a b c d
  have hz : F 0 = min c d := by simp [F, worst, line]
  have ho : F 1 = min a b := by simp [F, worst, line]
  have mem (x : ℝ) (hx : x ∈ Icc 0 1) : F x ∈ Set.range (fun z : Mix => F (p z)) :=
    ⟨coin x hx, congrArg F (wt x hx)⟩
  have ends := maximum_mem (mem 0 ⟨le_rfl, zero_le_one⟩) (mem 1 ⟨zero_le_one, le_rfl⟩)
  rw [hz, ho] at ends
  by_cases h : (a - b) * (c - d) < 0
  · let s := (d - c) / (a - b - c + d); let v := (a * d - b * c) / (a - b - c + d)
    obtain ⟨hd, hs⟩ := cross h
    obtain ⟨hl, hr⟩ := lines_at hd
    change line a c s = v at hl; change line b d s = v at hr
    have hfs : F s = v := by simp [F, worst, hl, hr]
    have hmem := mem s ⟨hs.1.le, hs.2.le⟩; rw [hfs] at hmem
    unfold level; rw [ite_eq_left h]; refine ⟨maximum_mem ends hmem, ?_⟩
    rintro _ ⟨x, rfl⟩; let t := p x; have hx := bounds x
    let M := max (max (min c d) (min a b)) v
    change F t ≤ M
    have h₀ : min c d ≤ M := (le_max_left ..).trans (le_max_left ..)
    have h₁ : min a b ≤ M := (le_max_right ..).trans (le_max_left ..)
    have hv : v ≤ M := le_max_right ..
    rcases le_total t s with hts | hst
    · rcases le_total c d with hc | hc
      · exact (min_le_left ..).trans ((seg a c 0 t s hx.1 hts).trans (max_le
          (by simpa [line, min_eq_left hc] using h₀) (hl ▸ hv)))
      · exact (min_le_right ..).trans ((seg b d 0 t s hx.1 hts).trans (max_le
          (by simpa [line, min_eq_right hc] using h₀) (hr ▸ hv)))
    · rcases le_total a b with ha | ha
      · exact (min_le_left ..).trans ((seg a c s t 1 hst hx.2).trans (max_le (hl ▸ hv)
          (by simpa [line, min_eq_left ha] using h₁)))
      · exact (min_le_right ..).trans ((seg b d s t 1 hst hx.2).trans (max_le (hr ▸ hv)
          (by simpa [line, min_eq_right ha] using h₁)))
  · unfold level; rw [ite_eq_right h]; refine ⟨ends, ?_⟩
    rintro _ ⟨x, rfl⟩; have hx := bounds x
    rcases mul_nonneg_iff.mp (not_lt.mp h) with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · have hab := sub_nonneg.mp ha; have hcd := sub_nonneg.mp hc
      rw [min_eq_right hab, min_eq_right hcd]
      have hh := seg b d 0 (p x) 1 hx.1 hx.2
      rw [show line b d 0 = d by simp [line], show line b d 1 = b by simp [line]] at hh
      exact (min_le_right ..).trans hh
    · have hab := sub_nonpos.mp ha; have hcd := sub_nonpos.mp hc
      rw [min_eq_left hab, min_eq_left hcd]
      have hh := seg a c 0 (p x) 1 hx.1 hx.2
      rw [show line a c 0 = c by simp [line], show line a c 1 = a by simp [line]] at hh
      exact (min_le_left ..).trans hh

/-- **All optimal safety lotteries, including ties.**
For either player in the symmetric real two-action game $(a,b;c,d)$, the greatest return
that one lottery can guarantee against every opposing lottery is the piecewise safety level
$L$ defined above. A proposed lottery with probability $p$ of action zero guarantees $L$ if
and only if both $c+(a-c)p$ and $d+(b-d)p$ are at least $L$. This describes all optimizers
even if whole intervals of probabilities are optimal. Expectations use independent draws.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks for optimal safety play in the symmetric table.
Attainment and all optimizing inequalities for arbitrary entries and mixed opponents are
proved here. -/
theorem safety_solution (a b c d : ℝ) :
    IsGreatest {v : ℝ | ∃ x : StdSimplex ℝ (Fin 2), ∀ y, v ≤ bilinPayoff (table a b c d) x y}
      (level a b c d) ∧ ∀ x : StdSimplex ℝ (Fin 2),
      (∀ y, level a b c d ≤ bilinPayoff (table a b c d) x y) ↔
      level a b c d ≤ c + (a - c) * x.weights 0 ∧ level a b c d ≤ d + (b - d) * x.weights 0 := by
  have H := peak a b c d
  obtain ⟨x, hx⟩ := H.1
  refine ⟨⟨⟨x, (guarantee ..).mpr (le_of_eq hx.symm)⟩, ?_⟩, fun z => ?_⟩
  · rintro v ⟨z, hz⟩; exact ((guarantee ..).mp hz).trans (H.2 ⟨z, rfl⟩)
  · exact (guarantee ..).trans le_min_iff

/-- **Equalizing against all opposing lotteries.**
Let $x$ be any mixed strategy, including a pure one, in the symmetric real game whose row
payoffs are $(a,b;c,d)$, and let $p$ be its weight on the first action. Its expected payoff
is independent of the opposing lottery exactly when $(a-b-c+d)p=d-c$. There is no division
by a possibly zero coefficient. This test alone does not assert optimal safety.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks to compare safety and mixed equilibrium play.
The equalizer equation over all lotteries, including degenerate cases, is proved here. -/
theorem equalizer_iff (a b c d : ℝ) (x : StdSimplex ℝ (Fin 2)) :
    (∀ z w, bilinPayoff (table a b c d) x z = bilinPayoff (table a b c d) x w) ↔
      (a - b - c + d) * x.weights 0 = d - c := by
  constructor
  · intro h; have hh := h (coin 0 ⟨le_rfl, zero_le_one⟩) (coin 1 ⟨zero_le_one, le_rfl⟩)
    simp only [expected, wt, zero_mul, one_mul, sub_zero, sub_self, add_zero, zero_add] at hh
    unfold line at hh; linarith
  · intro h z w; rw [expected, expected]; unfold line; change (a - b - c + d) * p x = d - c at h
    linear_combination (p z - p w) * h

/-- **Indifference test for fully mixed Nash equilibrium.**
In the symmetric real game with row payoffs $(a,b;c,d)$, let both players give their first
action strictly interior probabilities $p,q$. With $D=a-b-c+d$, they form an independent Nash
equilibrium exactly when both $Dp=d-b$ and $Dq=d-b$. The equations still apply when $D=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks for mixed equilibrium play in this game. The
necessary and sufficient conditions, without any ordering of the four entries, are proved here. -/
theorem interior_nash_iff (a b c d : ℝ) (x y : StdSimplex ℝ (Fin 2))
    (hx : x.weights 0 ∈ Ioo (0 : ℝ) 1) (hy : y.weights 0 ∈ Ioo (0 : ℝ) 1) :
    IsBimatrixNash (table a b c d) (Function.swap (table a b c d)) x y ↔
      (a - b - c + d) * x.weights 0 = d - b ∧ (a - b - c + d) * y.weights 0 = d - b := by
  rw [TwoByTwo.isBimatrixNash_iff]; norm_num [rowGap, colGap, table, Function.swap]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have hi := hx.1; have hj := hx.2; have hk := hy.1; have hl := hy.2
    constructor <;> nlinarith
      [show y.weights 0 * (a - c) + (1 - y.weights 0) * (b - d) = 0 by grind,
      show x.weights 0 * (a - c) + (1 - x.weights 0) * (b - d) = 0 by grind]
  · rintro ⟨h, k⟩; have h₁ : y.weights 0 * (a - c) + (1 - y.weights 0) * (b - d) = 0 := by linarith
    have h₂ : x.weights 0 * (a - c) + (1 - x.weights 0) * (b - d) = 0 := by linarith
    simp [h₁, h₂]

private theorem fixed_pay {a b c d : ℝ} (hd : a - b - c + d ≠ 0) (x y : Mix)
    (hx : p x = (d - c) / (a - b - c + d)) (hy : p y = (d - b) / (a - b - c + d)) (z : Mix) :
    let v := (a * d - b * c) / (a - b - c + d)
    bilinPayoff (table a b c d) x z = v ∧ bilinPayoff (table a b c d) z y = v := by
  dsimp only; rw [expected, expected, hx, hy]
  obtain ⟨h₁, h₂⟩ := lines_at hd
  constructor
  · rw [h₁, h₂]; ring
  · unfold line; field_simp; ring

/-- **Existence tests for equalizing safety play and fully mixed Nash play.**
For row payoffs $(a,b;c,d)$ and the transpose for column, let $D=a-b-c+d$ and let $L$ be the
optimal safety level. An optimal safety lottery whose return is constant across all opposing
lotteries exists exactly under the following test. If $D=0$, require $c=d$. Otherwise require
$s=(d-c)/D$ in $[0,1]$ and $(ad-bc)/D\ge L$. A fully mixed independent Nash equilibrium
exists under a different test: if $D=0$, require $b=d$; otherwise require $(d-b)/D$ strictly
between zero and one. No ordering or positivity of the payoffs is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks for a safety and mixed-equilibrium comparison on
a symmetric table; these necessary and sufficient existence tests are proved here. -/
theorem existence_tests (a b c d : ℝ) :
    let D := a - b - c + d
    ((∃ x : StdSimplex ℝ (Fin 2),
      (∀ z w, bilinPayoff (table a b c d) x z = bilinPayoff (table a b c d) x w) ∧
      ∀ y, level a b c d ≤ bilinPayoff (table a b c d) x y) ↔
      if D = 0 then c = d else (d - c) / D ∈ Icc (0 : ℝ) 1 ∧ level a b c d ≤ (a * d - b * c) / D) ∧
    ((∃ x y : StdSimplex ℝ (Fin 2), x.weights 0 ∈ Ioo (0 : ℝ) 1 ∧ y.weights 0 ∈ Ioo (0 : ℝ) 1 ∧
      IsBimatrixNash (table a b c d) (Function.swap (table a b c d)) x y) ↔
      if D = 0 then b = d else (d - b) / D ∈ Ioo (0 : ℝ) 1) := by
  dsimp only; by_cases hd : a - b - c + d = 0
  · simp only [ite_eq_left hd]; constructor
    · constructor
      · rintro ⟨x, he, _⟩; have hh := (equalizer_iff ..).mp he; rw [hd] at hh; linarith
      · intro h; obtain ⟨x, hx⟩ := (safety_solution a b c d).1.1
        exact ⟨x, (equalizer_iff ..).mpr (by rw [hd, h]; ring), hx⟩
    · constructor
      · rintro ⟨x, y, hx, hy, hn⟩; have hh := ((interior_nash_iff _ _ _ _ _ _ hx hy).mp hn).1
        rw [hd] at hh; linarith
      · intro h; let x := coin (1 / 2) (by constructor <;> norm_num)
        have hx : p x ∈ Ioo (0 : ℝ) 1 := by
          rw [show p x = 1 / 2 from wt ..]; constructor <;> norm_num
        exact ⟨x, x, hx, hx,(interior_nash_iff _ _ _ _ _ _ hx hx).mpr (by rw [hd, h]; simp)⟩
  · simp only [ite_eq_right hd]; obtain ⟨hl, hr⟩ := lines_at hd
    constructor
    · constructor
      · rintro ⟨x, he, hx⟩; have h := (equalizer_iff ..).mp he
        have hs : p x = (d - c) / (a - b - c + d) := (eq_div_iff hd).mpr (by linarith)
        have hv := (guarantee ..).mp hx; change level a b c d ≤ worst a b c d (p x) at hv
        rw [hs, worst, hl, hr, min_self] at hv; exact ⟨hs ▸ bounds x, hv⟩
      · rintro ⟨hs, hv⟩; let x := coin _ hs; have hh : p x = _ := wt _ hs
        refine ⟨x, (equalizer_iff ..).mpr ?_, (guarantee ..).mpr ?_⟩
        · change (a - b - c + d) * p x = _; rw [hh]; field_simp
        · rw [hh, worst, hl, hr, min_self]; exact hv
    · constructor
      · rintro ⟨x, y, hx, hy, hn⟩; have h := ((interior_nash_iff _ _ _ _ _ _ hx hy).mp hn).1
        rwa [← (eq_div_iff hd).mpr (show x.weights 0 * (a - b - c + d) = d - b by linarith)]
      · intro hs; let x := coin _ ⟨hs.1.le, hs.2.le⟩
        have hp : p x = (d - b) / (a - b - c + d) := wt ..
        have hx : p x ∈ Ioo (0 : ℝ) 1 := hp ▸ hs
        refine ⟨x, x, hx, hx,(interior_nash_iff _ _ _ _ _ _ hx hx).mpr ?_⟩
        have eq := (eq_div_iff hd).mp hp
        have h : (a - b - c + d) * p x = d - b := by linarith
        exact ⟨h, h⟩

private theorem blend_tight {q l r v : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hl : v ≤ l) (hr : v ≤ r)
    (he : q * l + (1 - q) * r = v) : l = r := by
  suffices l = v ∧ r = v from this.1.trans this.2.symm
  have h₁ := mul_nonneg hq.1.le (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (sub_nonneg.mpr hq.2.le) (sub_nonneg.mpr hr)
  constructor
  · by_contra hn
    nlinarith only [he, h₂, mul_pos hq.1 (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm hn)))]
  · by_contra hn
    nlinarith only [he, h₁, mul_pos (sub_pos.mpr hq.2)
      (sub_pos.mpr (lt_of_le_of_ne hr (Ne.symm hn)))]

/-- **When safety and Nash probabilities differ but the payoffs agree.**
Consider the symmetric real game with row entries $(a,b;c,d)$ and the transpose for column.
Assume $(a-b)(c-d)<0$ and $(a-c)(b-d)<0$. Set $D=a-b-c+d$, $s=(d-c)/D$, $n=(d-b)/D$ and
$v=(ad-bc)/D$. Both probabilities are strictly interior. The safety level is $v$, and the only
lottery securing it puts weight $s$ on action zero. The symmetric profile of weight $n$ is Nash;
the symmetric safety profile is Nash exactly when $b=c$. Against any mixed opponent the safety
lottery earns $v$; against the Nash lottery every mixed deviation also earns $v$. Thus the two
symmetric profiles give each player the same payoff even when their probabilities differ.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.9, p. 96, asks to show non-equilibrium safety play and equality of
payoffs. The exercise states no conditions on the entries. The two strict crossing conditions
are hypotheses added here. Under them, the formulas for $s$, $n$ and $v$, the uniqueness of the
safety lottery, the equivalence of the safety profile being Nash with $b=c$, and the
all-opponent payoff identities are derived here. -/
theorem crossing_comparison (a b c d : ℝ)
    (hs : (a - b) * (c - d) < 0) (hn : (a - c) * (b - d) < 0) :
    let D := a - b - c + d
    let s := (d - c) / D
    let n := (d - b) / D
    let v := (a * d - b * c) / D
    s ∈ Ioo (0 : ℝ) 1 ∧ n ∈ Ioo (0 : ℝ) 1 ∧ level a b c d = v ∧
    (∀ x : StdSimplex ℝ (Fin 2), (∀ z, v ≤ bilinPayoff (table a b c d) x z) ↔ x.weights 0 = s) ∧
    ∀ x y : StdSimplex ℝ (Fin 2), x.weights 0 = s → y.weights 0 = n →
      IsBimatrixNash (table a b c d) (Function.swap (table a b c d)) y y ∧
      (IsBimatrixNash (table a b c d) (Function.swap (table a b c d)) x x ↔ b = c) ∧
      ∀ z, bilinPayoff (table a b c d) x z = v ∧ bilinPayoff (table a b c d) z y = v ∧
        bilinPayoff (Function.swap (table a b c d)) z x = v ∧
        bilinPayoff (Function.swap (table a b c d)) y z = v := by
  dsimp only; obtain ⟨hd, hsi⟩ := cross hs
  have hni : (d - b) / (a - b - c + d) ∈ Ioo (0 : ℝ) 1 := by
    have h := (cross hn).2; convert h using 1; ring_nf
  let xs := coin _ ⟨hsi.1.le, hsi.2.le⟩; let yn := coin _ ⟨hni.1.le, hni.2.le⟩
  have hxs : p xs = (d - c) / (a - b - c + d) := wt ..
  have hyn : p yn = (d - b) / (a - b - c + d) := wt ..
  have H := fixed_pay hd xs yn hxs hyn
  have greatest := (safety_solution a b c d).1
  obtain ⟨leader, bound⟩ := greatest.1
  refine ⟨hsi, hni, le_antisymm ((bound yn).trans_eq (H leader).2)
    (greatest.2 ⟨xs, fun z => (H z).1.ge⟩), ?_, ?_⟩
  · intro x; constructor
    · intro h; have h₀ := (guarantee ..).mp h; change _ ≤ min _ _ at h₀
      have he := (H x).2; rw [expected] at he
      have eq := blend_tight (show p yn ∈ Ioo (0 : ℝ) 1 from hyn ▸ hni)
        (le_min_iff.mp h₀).1 (le_min_iff.mp h₀).2 he
      unfold line at eq; apply (eq_div_iff hd).mpr; change p x * _ = _; linarith
    · intro hx z; exact (fixed_pay hd x yn hx hyn z).1.ge
  · intro x y hx hy
    have hx' : x.weights 0 ∈ Ioo (0 : ℝ) 1 := hx ▸ hsi
    have hy' : y.weights 0 ∈ Ioo (0 : ℝ) 1 := hy ▸ hni
    rw [interior_nash_iff _ _ _ _ _ _ hy' hy', interior_nash_iff _ _ _ _ _ _ hx' hx']
    have h₁ := (eq_div_iff hd).mp hx; have h₂ := (eq_div_iff hd).mp hy
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩,
      fun z => by
        obtain ⟨hu, hv⟩ := fixed_pay hd x y hx hy z
        exact ⟨hu, hv,(payoff_swap ..).trans hu,(payoff_swap ..).trans hv⟩⟩

end MathlibExt.GameTheory.SymmetricSafety
