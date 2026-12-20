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
# Chicken with accidental driving

The players choose intentions. A planned drive is executed, whereas a planned swerve can fail.
In this model the two execution errors are independent, conditional on the intended actions.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 4.2.3 and Remarks 4.2.4, pp. 79–80, give Chicken
and the noiseless mixed payoff. Exercise 4.1, p. 94, asks for a modified matrix with accidental
driving and the effect of increasing the penalty. Independence, boundary regimes and exact
comparative statics are made explicit and proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.NoisyChicken

open Convexity LemkeHowsonWanted TwoByTwo Set

/-- **Payoff on executed moves in Chicken.**
Index zero denotes an actual swerve and one an actual drive. The first player's return is one
when both swerve and minus $M$ when both drive. If their moves differ, the driver gets two
and the player who swerved gets minus one. The second player's table is the transpose. The
real parameter $M$ represents the collision penalty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.2.3, pp. 79–80, gives these four outcomes with a large collision
penalty. The table is defined here for any real parameter. -/
def realized (M : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![2, -M]]

/-- **Independent-error intention game.**
For $0\le p\le1$, an intended swerve is executed with probability $1-p$ and becomes a drive
with probability $p$; an intended drive always succeeds. With zero for swerve and one for
drive, each entry for an intended pair is the expected first-player Chicken payoff over the
independent executed actions, with real collision penalty $M$. The column payoff is obtained
by transposition. Outside the probability interval the formula is only algebraic.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.1, p. 94, asks for the matrix for swerve failure probability
strictly between zero and one. Independence across players and the endpoint conventions are
specified here; the expected entries are derived here. -/
noncomputable def intended (M p : ℝ) (i j : Fin 2) : ℝ :=
  let w (a k : Fin 2) : ℝ := if a = 0 then (if k = 0 then 1 - p else p)
    else if k = 0 then 0 else 1
  ∑ k, ∑ l, w i k * w j l * realized M k l

/-- **Payoff matrix for the intended actions.**
Given failure probability $p\in[0,1]$ independently for each intended swerve, and collision
cost $M$, the row entries in swerve/drive order are $1-p-Mp^2$, $-1+p-Mp$, $2-2p-Mp$, and
$-M$. The identity of matrices holds for arbitrary real $M,p$ as an algebraic identity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.1, p. 94, asks to compute the modified matrix for $0<p<1$;
Example 4.2.3, pp. 79–80, gives the original matrix. The entries under independent errors
and the extension as a polynomial identity are proved here. -/
theorem intended_matrix (M p : ℝ) : intended M p =
    ![![1 - p - M * p^2, -1 + p - M * p], ![2 - 2 * p - M * p, -M]] := by
  funext i j; fin_cases i <;> fin_cases j <;>
    norm_num [intended, realized, Fin.sum_univ_two] <;> ring

private abbrev Mix := StdSimplex ℝ (Fin 2)
private abbrev first (x : Mix) := x.weights 0
private theorem bound (x : Mix) : first x ∈ Icc (0 : ℝ) 1 := ⟨x.nonneg 0, x.weights_apply_le_one 0⟩
private def gap (M p y : ℝ) := M - 1 - M * (1 - p) * y

/-- **Mixed intentions and realized swerve probabilities.**
Let $x,y$ be the two players' independent lotteries over intended moves, with respective
swerve probabilities $s,t$. Independent swerve failures with probability $p$ give realized
swerve probabilities $u=(1-p)s$ and $v=(1-p)t$. The row player's expected payoff is
$(M+2)v-M+u(M-1-Mv)$, and the column player's is the same expression with $u,v$ interchanged.
Here $M$ is a real collision cost; for $p$ outside $[0,1]$ these are polynomial identities only.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.2.3, pp. 79–80, computes pure replies to a noiseless lottery;
Exercise 4.1, p. 94, asks about swerve failure. These independent-noise mixed payoff identities
are proved here. -/
theorem expected_returns (M p : ℝ) (x y : StdSimplex ℝ (Fin 2)) :
    let u := (1 - p) * x.weights 0
    let v := (1 - p) * y.weights 0
    bilinPayoff (intended M p) x y = (M + 2) * v - M + u * (M - 1 - M * v) ∧
    bilinPayoff (Function.swap (intended M p)) x y = (M + 2) * u - M + v * (M - 1 - M * u) := by
  have sec (z : Mix) : z.weights 1 = 1 - first z := by linarith [z.total_fin_two]
  dsimp only; rw [intended_matrix]; simp [bilinPayoff, Fin.sum_univ_two, Function.swap, sec, first]
  constructor <;> ring

private abbrev BR (x s : ℝ) := (0 < s → x = 1) ∧ (s < 0 → x = 0)
private theorem nash_br (M p : ℝ) (x y : Mix) :
    IsBimatrixNash (intended M p) (Function.swap (intended M p)) x y ↔
      BR (first x) ((1 - p) * gap M p (first y)) ∧ BR (first y) ((1 - p) * gap M p (first x)) := by
  rw [TwoByTwo.isBimatrixNash_iff, intended_matrix]
  simp [rowGap, colGap, Function.swap, gap, BR, first]
  ring_nf

private abbrev rule (k s t : ℝ) := (t < k → s = 1) ∧ (k < t → s = 0)

private theorem br_root (M p y x : ℝ) (hM : 0 < M) (hp : p < 1) :
    BR x ((1 - p) * gap M p y) ↔ rule ((M - 1) / (M * (1 - p))) x y := by
  have hd := mul_pos hM (sub_pos.mpr hp)
  have h₁ : 0 < (1 - p) * gap M p y ↔ y < (M - 1) / (M * (1 - p)) := by
    rw [mul_pos_iff_of_pos_left (sub_pos.mpr hp), lt_div_iff₀ hd]; unfold gap
    constructor <;> intro h <;> nlinarith
  have h₂ : (1 - p) * gap M p y < 0 ↔ (M - 1) / (M * (1 - p)) < y := by
    simp only [mul_neg_iff, sub_pos.mpr hp, (sub_pos.mpr hp).not_gt, true_and, false_and, or_false]
    rw [div_lt_iff₀ hd]; unfold gap; constructor <;> intro h <;> nlinarith
  simp only [BR, rule, h₁, h₂]

/-- **Complete classification of noisy Chicken equilibria.**
Take nonnegative collision penalty $M$ and independent swerve failure probability $0\le p\le1$.
Write $x,y$ for the independent probabilities of intending to swerve. At $p=1$ every pair is
Nash. For $p<1$, if $M<1$ only $(0,0)$ is Nash; if $M=1$ at least one probability must be
zero and that suffices. For $M>1$ and $Mp<1$ the equilibria are $(1,0)$, $(0,1)$, and the
symmetric mix with each weight $(M-1)/(M(1-p))$. At $M>1$ and $Mp=1$ exactly the pairs with
at least one weight one are Nash; at $Mp>1$ only $(1,1)$ is Nash. Equilibrium tests all mixed
unilateral deviations. A weight of one is an intended, not a guaranteed, swerve.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.1, p. 94, asks for the changed game and how increasing $M$ affects
it for $0<p<1$. The full classification for independent errors, including all threshold ties,
endpoint noise and small penalties, is proved here. -/
theorem nash_iff (M p : ℝ) (hm : 0 ≤ M) (hp : p ∈ Icc (0 : ℝ) 1)
    (x y : StdSimplex ℝ (Fin 2)) :
    let s := x.weights 0; let t := y.weights 0
    IsBimatrixNash (intended M p) (Function.swap (intended M p)) x y ↔
    if p = 1 then True else if M < 1 then s = 0 ∧ t = 0 else if M = 1 then s = 0 ∨ t = 0 else
    if M * p < 1 then (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨
      (s = (M - 1) / (M * (1 - p)) ∧ t = (M - 1) / (M * (1 - p))) else
    if M * p = 1 then s = 1 ∨ t = 1 else s = 1 ∧ t = 1 := by
  dsimp only; rw [nash_br]; by_cases hp1 : p = 1
  · simp [hp1, BR]
  rw [ite_eq_right hp1]; have hlt := lt_of_le_of_ne hp.2 hp1
  by_cases hm0 : M = 0
  · subst M; simp [BR, gap, hlt, hlt.not_gt]
  rw [br_root _ _ _ _ (lt_of_le_of_ne hm (Ne.symm hm0)) hlt,
    br_root _ _ _ _ (lt_of_le_of_ne hm (Ne.symm hm0)) hlt]
  let k := (M - 1) / (M * (1 - p))
  have hd := mul_pos (lt_of_le_of_ne hm (Ne.symm hm0)) (sub_pos.mpr hlt)
  have hx := bound x; have hy := bound y
  change rule k (first x) (first y) ∧ rule k (first y) (first x) ↔ _
  by_cases h₁ : M < 1
  · rw [ite_eq_left h₁]; have hk : k < 0 := div_neg_of_neg_of_pos (by linarith) hd
    unfold rule; grind
  rw [ite_eq_right h₁]; by_cases h₂ : M = 1
  · rw [ite_eq_left h₂]; have hk : k = 0 := by simp [k, h₂]
    unfold rule; rw [hk]; grind
  rw [ite_eq_right h₂]; have hk : 0 < k := div_pos (by grind) hd
  by_cases h₃ : M * p < 1
  · rw [ite_eq_left h₃]; have hk1 : k < 1 := (div_lt_iff₀ hd).mpr (by nlinarith)
    change _ ↔ (_ ∨ _ ∨ (first x = k ∧ first y = k)); unfold rule
    rcases lt_trichotomy (first x) k with h | h | h <;> grind
  rw [ite_eq_right h₃]; by_cases h₄ : M * p = 1
  · rw [ite_eq_left h₄]; have hk1 : k = 1 := (div_eq_iff hd.ne').mpr (by nlinarith)
    unfold rule; rw [hk1]; grind
  rw [ite_eq_right h₄]; have hpM : 1 < M * p := lt_of_le_of_ne (not_lt.mp h₃) (Ne.symm h₄)
  have hk1 : 1 < k := (lt_div_iff₀ hd).mpr (by nlinarith)
  unfold rule; grind

/-- **Common payoff at symmetric noisy Chicken equilibrium.**
For independent execution errors with probability $0\le p\le1$ and collision penalty $M\ge0$,
the common symmetric-equilibrium payoff is $-M$ if $p=1$ or $M\le1$. Otherwise it is $1-2/M$
if $Mp<1$, and $1-p-Mp^2$ if $Mp\ge1$. In the middle branch $M>1$ in particular. Evaluating
the expression outside the probability or penalty ranges has no game interpretation here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.2.3 and Remarks 4.2.4, pp. 79–80, give the noiseless mixed payoff
and its increase. Exercise 4.1, p. 94, asks for the changed effect under swerve failure. This
piecewise function and its interpretation under independent errors are proved here. -/
noncomputable def symmetricReturn (M p : ℝ) : ℝ :=
  if p = 1 ∨ M ≤ 1 then -M else if M * p < 1 then 1 - 2 / M else 1 - p - M * p^2

private theorem k_range (M p : ℝ) (hm : 1 < M) (hp : p < 1) (hmp : M * p < 1) :
    (M - 1) / (M * (1 - p)) ∈ Ioo (0 : ℝ) 1 := by
  have hd := mul_pos (lt_trans zero_lt_one hm) (sub_pos.mpr hp)
  exact ⟨div_pos (sub_pos.mpr hm) hd, (div_lt_iff₀ hd).mpr (by nlinarith)⟩

private theorem sym_weight (M p : ℝ) (hm : 0 ≤ M) (hp : p ∈ Ico (0 : ℝ) 1) (x : Mix) :
    IsBimatrixNash (intended M p) (Function.swap (intended M p)) x x ↔
      first x = if M ≤ 1 then 0 else if M * p < 1 then (M - 1) / (M * (1 - p)) else 1 := by
  have H := nash_iff _ _ hm ⟨hp.1, hp.2.le⟩ x x
  dsimp only at H; rw [H]; simp only [ite_eq_right hp.2.ne, and_self, or_self]
  split_ifs <;> grind

private noncomputable def coin (z : ℝ) (h : z ∈ Icc (0 : ℝ) 1) := firstProbEquiv.symm ⟨z, h⟩

/-- **The symmetric return is attained and does not depend on selecting an equilibrium.**
For nonnegative penalty $M$ and independent swerve failures with probability $p\in[0,1]$,
there is a symmetric independent Nash profile on intentions. At every such profile both
players earn the stated piecewise return: $-M$ at certain failure or $M\le1$, $1-2/M$ for
$M>1$ and $Mp<1$, and $1-p-Mp^2$ otherwise. In the strictly mixed regime the realized swerve
probability for each player is $(M-1)/M$ rather than its larger intended probability when $p>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.1, p. 94, asks how the payoff comparison changes after introducing
swerve failure. The symmetric-profile existence, the realized frequency and the exact returns
at all boundaries under independent errors are proved here. -/
theorem symmetric_payoff (M p : ℝ) (hm : 0 ≤ M) (hp : p ∈ Icc (0 : ℝ) 1) :
    (∃ x : StdSimplex ℝ (Fin 2), IsBimatrixNash (intended M p) (Function.swap (intended M p)) x x) ∧
    ∀ x : StdSimplex ℝ (Fin 2), IsBimatrixNash (intended M p) (Function.swap (intended M p)) x x →
      bilinPayoff (intended M p) x x = symmetricReturn M p ∧
      bilinPayoff (Function.swap (intended M p)) x x = symmetricReturn M p ∧
      (1 < M → M * p < 1 → (1 - p) * x.weights 0 = (M - 1) / M) := by
  by_cases h1 : p = 1
  · subst p; refine ⟨⟨.single 1, (nash_iff _ _ hm hp ..).mpr (by simp)⟩, fun x _ => ?_⟩
    obtain ⟨h, k⟩ := expected_returns M 1 x x; simp [symmetricReturn, h, k]; grind
  have hlt := lt_of_le_of_ne hp.2 h1
  let t := if M ≤ 1 then 0 else if M * p < 1 then (M - 1) / (M * (1 - p)) else 1
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    dsimp [t]; split_ifs with h k
    · exact ⟨le_rfl, zero_le_one⟩
    · have hh := k_range M p (lt_of_not_ge h) hlt k; exact ⟨hh.1.le, hh.2.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨coin t ht, (sym_weight M p hm ⟨hp.1, hlt⟩ _).mpr (by simp [coin, first, t])⟩, ?_⟩
  intro x hn; have hw := (sym_weight M p hm ⟨hp.1, hlt⟩ x).mp hn
  change x.weights 0 = t at hw
  obtain ⟨u, v⟩ := expected_returns M p x x
  rw [u, v, hw]; dsimp [t, symmetricReturn]; simp only [h1, false_or]
  split_ifs with h k
  · simp only [mul_zero, zero_sub, sub_zero, zero_mul, add_zero, true_and]; intro h'; linarith
  · have hM : M ≠ 0 := by linarith
    have hP : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have he : (1 - p) * ((M - 1) / (M * (1 - p))) = (M - 1) / M := by field_simp
    rw [he]; constructor
    · field_simp; ring
    · constructor
      · field_simp; ring
      · intros; rfl
  · simp only [mul_one, and_self_left]; constructor
    · ring
    · intro _ hk; contradiction

private theorem mid_return {M p : ℝ} (hp : p < 1) (hM : 1 ≤ M) (hk : M * p ≤ 1) :
    symmetricReturn M p = 1 - 2 / M := by
  by_cases hm : M = 1
  · subst M; norm_num [symmetricReturn]
  have hn := lt_of_le_of_ne hM (Ne.symm hm)
  simp only [symmetricReturn, hp.ne, false_or, not_le.mpr hn, ite_false]; split_ifs with h
  · rfl
  · have eq := le_antisymm hk (not_lt.mp h); have hM' : M ≠ 0 := by linarith
    field_simp; linear_combination -(2 + M * p) * eq

/-- **The increase in the symmetric payoff reverses at reciprocal noise.**
Fix an independent swerve failure probability $0<p<1$. As the collision penalty $M$ increases,
the common payoff of a symmetric Nash equilibrium decreases strictly on $[0,1]$, increases
strictly on $[1,1/p]$, and decreases strictly on $[1/p,\infty)$. Both transition points belong
to the adjacent intervals. Thus the increase from noiseless mixed play persists only up to the
point where an intended swerve is already chosen with certainty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remarks 4.2.4(1), p. 80, describes increasing noiseless equilibrium payoffs;
Exercise 4.1, p. 94, asks how increasing the penalty changes the modified game. The independent
error model and its three strict comparisons on the indicated intervals are proved here. -/
theorem penalty_comparison {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun M => symmetricReturn M p) (Icc 0 1) ∧
    StrictMonoOn (fun M => symmetricReturn M p) (Icc 1 (1 / p)) ∧
    StrictAntiOn (fun M => symmetricReturn M p) (Ici (1 / p)) := by
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · simp only [symmetricReturn, ha.2, hb.2, or_true, ite_true]; linarith
  · change symmetricReturn a p < symmetricReturn b p
    rw [mid_return hp.2 ha.1 ((le_div_iff₀ hp.1).mp ha.2),
      mid_return hp.2 hb.1 ((le_div_iff₀ hp.1).mp hb.2)]
    have h := one_div_lt_one_div_of_lt (lt_of_lt_of_le zero_lt_one ha.1) hab
    simp only [div_eq_mul_inv, one_mul] at h ⊢; linarith
  · have high (M : ℝ) (h : M ∈ Ici (1 / p)) : symmetricReturn M p = 1 - p - M * p^2 := by
      have h₁ : 1 < 1 / p := (lt_div_iff₀ hp.1).mpr (by linarith [hp.2])
      have hm : 1 < M := lt_of_lt_of_le h₁ h
      have hk : 1 ≤ M * p := (div_le_iff₀ hp.1).mp h
      simp [symmetricReturn, hp.2.ne, not_le.mpr hm, not_lt.mpr hk]
    change symmetricReturn b p < symmetricReturn a p
    rw [high a ha, high b hb]; nlinarith only [mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hp.1)]

/-- **Returns on the asymmetric split of intentions.**
If row intends to swerve for certain and column intends to drive for certain, their expected
returns under independent swerve failure probability $p$ are $-1+p-pM$ and $2-2p-pM$. Here
$M$ is the collision penalty. These expressions apply to the split regardless of whether it
is an equilibrium. For fixed $0<p<1$ both decrease strictly when $M$ increases; at zero
noise neither depends on $M$. Outside $[0,1]$ the identities have only algebraic meaning.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.2.3, pp. 79–80, gives the noiseless asymmetric outcomes;
Exercise 4.1, p. 94, asks how swerve failure changes the game. These asymmetric payoff
formulas for the independent-error model are proved here. -/
theorem split_returns (M p : ℝ) (x y : StdSimplex ℝ (Fin 2)) (hx : x.weights 0 = 1)
    (hy : y.weights 0 = 0) :
    bilinPayoff (intended M p) x y = -1 + p - p * M ∧
    bilinPayoff (Function.swap (intended M p)) x y = 2 - 2 * p - p * M := by
  obtain ⟨u, v⟩ := expected_returns M p x y
  rw [u, v, hx, hy]; constructor <;> ring

end MathlibExt.GameTheory.NoisyChicken
