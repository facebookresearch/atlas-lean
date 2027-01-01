/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # State claims and founder effort under exact financing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RetainedOutputFinance

/-- **The founder's expected retained payoff.** The venture has safe assets $H$ and
one extra unit on success. The founder chooses a success probability $z$ in $[0,1]$
at private cost $z^2/2$. An investor receives $x$ on failure and $y$ on success. The
founder keeps the remaining assets in both states. Legal claims pay nonnegative,
nondecreasing amounts no larger than realized assets in their respective states.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs
of feasible choices. The state claims and effort cost are specified here. -/
def payoff (H x y z : ℝ) := (1 - z) * (H - x) + z * (H + 1 - y) - z ^ 2 / 2

/-- **Exact outside financing leaves a gap between two attainable effort bands.**
Let safe assets and the exact investment satisfy $0<H<I<1/4$. The issue price must
equal the expected claim payment at the chosen effort. Among strictly interior
efforts the attainable set is two disjoint closed intervals: write $r(t)$ for the
smaller root of $e(1-e)=t$. They run from $r(I-H)$ to $r(I)$ and from $1-r(I)$ to
$1-r(I-H)$. The two intervals have positive width and leave a gap around one half.
At each attainable target $e$, only one legal pair of state payments both finances
the issue and makes that target optimal: $x=I-e(1-e)$ and $y=x+1-e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
payoff comparisons. The financing bands and state payments are derived here. -/
theorem bands (H I : ℝ) (funds : 0 < H ∧ H < I ∧ I < 1 / 4) :
    let r := fun t : ℝ => (1 - Real.sqrt (1 - 4 * t)) / 2
    let law := fun e x y : ℝ => 0 ≤ x ∧ x ≤ H ∧ x ≤ y ∧ y ≤ H + 1 ∧
      (1 - e) * x + e * y=I ∧ ∀ z ∈ Set.Icc (0 : ℝ) 1, payoff H x y z ≤ payoff H x y e
    0 < r (I - H) ∧ r (I - H) < r I ∧ r I < 1 / 2 ∧ ∀ e ∈ Set.Ioo (0 : ℝ) 1,
      let X := I - e * (1 - e)
      (∀ x y, law e x y ↔ x=X ∧ y=X + 1 - e ∧ 0 ≤ X ∧ X ≤ H) ∧
      ((∃ x y, law e x y) ↔ e ∈ Set.Icc (r (I - H)) (r I) ∨
        e ∈ Set.Icc (1 - r I) (1 - r (I - H))) := by
  intro r law
  have small t (ht : 0<t ∧ t<1 / 4) : 0<r t ∧ r t<1 / 2 ∧ r t * (1 - r t)=t := by
    have p : 0<1 - 4 * t := by linarith only [ht.2]
    have z := Real.sq_sqrt p.le; have n := Real.sqrt_pos.2 p
    have l : Real.sqrt (1 - 4 * t)<1 := by
      nlinarith only [z, n, ht.1, sq_nonneg (Real.sqrt (1 - 4 * t) - 1)]
    dsimp [r]; exact ⟨by linarith, by linarith, by nlinarith only [z]⟩
  have a := small (I - H) ⟨by linarith only [funds.2.1], by linarith only [funds.1, funds.2.2]⟩
  have b := small I ⟨funds.1.trans funds.2.1, funds.2.2⟩
  have m : r (I - H)<r I := by
    dsimp [r]; have z := Real.sqrt_lt_sqrt (by linarith only [funds.2.2] : 0≤1 - 4 * I)
      (show 1 - 4 * I<1 - 4 * (I - H) by linarith only [funds.1]); linarith only [z]
  refine ⟨a.1, m, b.2.1, ?_⟩; intro e he X
  have pin x y (h : law e x y) : y=x + 1 - e := by
    have loc : IsLocalMax (payoff H x y) e :=
      Filter.eventually_of_mem (Ioo_mem_nhds he.1 he.2) fun z hz => h.2.2.2.2.2 z ⟨hz.1.le, hz.2.le⟩
    have der : HasDerivAt (payoff H x y) (1 + x - y - e) e := by
      change HasDerivAt (fun z : ℝ => (1 - z) * (H - x) + z * (H + 1 - y) - z ^ 2 / 2) _ e
      have id : HasDerivAt (fun z : ℝ => z) 1 e := hasDerivAt_id e
      have g := (((hasDerivAt_const e (1 : ℝ)).sub id).mul_const (H - x)).add
        (id.mul_const (H + 1 - y))
      convert g.sub ((id.pow 2).div_const 2) using 1; ring
    have zero := loc.deriv_eq_zero; rw [der.deriv] at zero; linarith only [zero]
  have prices x y : law e x y ↔ x=X ∧ y=X + 1 - e ∧ 0≤X ∧ X≤H := by
    constructor
    · intro h; have v := pin x y h; have eq := h.2.2.2.2.1; rw [v] at eq
      have u : x=X := by dsimp [X]; nlinarith only [eq]
      exact ⟨u, u ▸ v, u ▸ h.1, u ▸ h.2.1⟩
    · rintro ⟨rfl, rfl, l, u⟩
      refine ⟨l, u, by linarith only [he.2], by linarith only [u, he.1], ?_, ?_⟩
      · dsimp [X]; ring
      · intro z _; dsimp [payoff]; nlinarith only [sq_nonneg (z - e)]
  refine ⟨prices, ?_⟩
  have mid : (∃ x y, law e x y) ↔ 0≤X ∧ X≤H := by
    constructor
    · rintro ⟨x, y, h⟩; exact ((prices x y).1 h).2.2
    · rintro ⟨l, u⟩; exact ⟨X, X + 1 - e, (prices ..).2 ⟨rfl, rfl, l, u⟩⟩
  have bounds z (hz : z<1 / 2) :
      (z * (1 - z)≤e * (1 - e) ↔ z≤e ∧ e≤1 - z) ∧ (e * (1 - e)≤z * (1 - z) ↔ e≤z ∨ 1 - z≤e) := by
    have eq : e * (1 - e) - z * (1 - z)=(e - z) * (1 - z - e) := by ring
    constructor
    · rw [← sub_nonneg, eq, mul_nonneg_iff]; constructor
      · rintro (h|h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨l, u⟩; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [← sub_nonpos, eq, mul_nonpos_iff]; constructor
      · rintro (h|h); exacts [Or.inr (by linarith [h.2]), Or.inl (by linarith [h.1])]
      · rintro (h|h)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
  rw [mid]; have lo := (bounds _ a.2.1).1; have hi := (bounds _ b.2.1).2
  rw [a.2.2] at lo; rw [b.2.2] at hi; dsimp [X, Set.mem_Icc]; constructor
  · rintro ⟨x, y⟩; have u := lo.1 (by linarith only [y])
    rcases hi.1 (by linarith only [x]) with l|r
    exacts [Or.inl ⟨u.1, l⟩, Or.inr ⟨r, u.2⟩]
  · intro h; have ⟨x, y⟩ : r (I - H)≤e ∧ e≤1 - r (I - H) := by
      rcases h with g|g <;> constructor <;> linarith [g.1, g.2]
    have l := lo.2 ⟨x, y⟩; have u := hi.2 (h.imp And.right And.left); constructor <;> linarith

end MathlibExt.GameTheory.RetainedOutputFinance
