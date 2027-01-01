/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A quorum public good with a fold in symmetric participation -/

@[expose] public section
namespace MathlibExt.GameTheory.QuorumParticipationFold

/-- **Expected payoff at an independently mixed two-of-three quorum.** The public good
is worth one to each participant or nonparticipant if two or more people join. Each
person pays $c$ whenever they join. If the other two join independently with probability
$p$, joining succeeds unless both abstain, whereas abstaining succeeds only if both join.
The focal player chooses a joining probability $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.10, p. 85, describes symmetric
games. The quorum and the payoffs with independent participation are defined here. -/
def payoff (c p x : ℝ) := x * (1 - (1 - p) ^ 2 - c) + (1 - x) * p ^ 2

/-- **A more costly public good can attract more volunteers and be provided more often.**
For cost $c>0$, zero participation is always a symmetric equilibrium. For $0<c<1/2$
two further equilibria have probabilities $(1±\sqrt{1-2c})/2$. At equality they meet
at one half; above one half only zero remains. Equilibrium here includes optimality
against every mixed unilateral deviation. Along the branch below one half, increasing
the equilibrium probability from $r$ to $s$ strictly increases both its associated cost
and the chance of provision. Each higher cost on that branch thus sustains greater
participation, despite being a charge paid whether or not the project succeeds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.10, p. 85, concerns symmetric
play. The fold, its endpoints and the provision comparison are proved here. -/
theorem fold (c : ℝ) (positive : 0 < c) :
    let I := Set.Icc (0 : ℝ) 1
    let eq := fun p => p ∈ I ∧ ∀ x ∈ I, payoff c p x ≤ payoff c p p
    let D := Real.sqrt (1 - 2 * c); let L := (1 - D) / 2; let H := (1 + D) / 2
    let cost := fun p : ℝ => 2 * p * (1 - p)
    let provision := fun p : ℝ => p * (1 - (1 - p) ^ 2) + (1 - p) * p ^ 2
    (c < 1 / 2 → 0<L ∧ L<1 / 2 ∧ 1 / 2<H ∧ H<1 ∧ ∀ p, eq p ↔ p=0 ∨ p=L ∨ p=H) ∧
      (c=1 / 2 → ∀ p, eq p ↔ p=0 ∨ p=1 / 2) ∧ (1 / 2<c → ∀ p, eq p ↔ p=0) ∧
      ∀ r s : ℝ, 0<r → r<s → s<1 / 2 → cost r < cost s ∧ provision r < provision s := by
  intro I eq D L H cost provision
  have z : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have rule p : eq p ↔ p=0 ∨ (p ∈ Set.Ioo 0 1 ∧ cost p=c) := by
    constructor
    · rintro ⟨box, opt⟩; by_cases zero : p=0
      · exact Or.inl zero
      · right; have pp := lt_of_le_of_ne box.1 (Ne.symm zero)
        have at0 := opt 0 z; have at1 := opt 1 one
        have under : p<1 := lt_of_le_of_ne box.2 (by
          rintro rfl; norm_num [payoff] at at0; linarith)
        have e0 : 0 ≤ p * (cost p - c) := by dsimp [cost, payoff] at *; linarith only [at0]
        have e1 : (1 - p) * (cost p - c) ≤ 0 := by dsimp [cost, payoff] at *; linarith only [at1]
        exact ⟨⟨pp, under⟩, le_antisymm
          (sub_nonpos.mp (nonpos_of_mul_nonpos_right e1 (sub_pos.mpr under)))
          (sub_nonneg.mp (nonneg_of_mul_nonneg_right e0 pp))⟩
    · rintro (rfl|⟨box, e⟩)
      · refine ⟨z, ?_⟩; intro x hx; dsimp [payoff]; nlinarith only [mul_nonneg hx.1 positive.le]
      · refine ⟨⟨box.1.le, box.2.le⟩, ?_⟩; intro x _
        dsimp [cost] at e; dsimp [payoff]; rw [← e]; ring_nf; rfl
  have roots (cap : c ≤ 1 / 2) (p : ℝ) : cost p=c ↔ p=L ∨ p=H := by
    have square : D ^ 2=1 - 2 * c := Real.sq_sqrt (by linarith)
    have diff : (p - L) * (p - H)=(c - cost p) / 2 := by dsimp [L, H, cost]; linarith only [square]
    constructor
    · intro e; have zz : (p - L) * (p - H)=0 := by rw [diff, e]; ring
      rcases mul_eq_zero.mp zz with l|h
      · exact Or.inl (sub_eq_zero.mp l)
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl|rfl) <;> nlinarith only [diff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro csmall; have dp : 0 < D := Real.sqrt_pos.2 (by linarith)
    have dsq : D ^ 2=1 - 2 * c := Real.sq_sqrt (by linarith)
    have du : D<1 := by nlinarith only [dsq, positive, dp, sq_nonneg (D - 1)]
    have lbox : L ∈ Set.Ioo 0 (1 / 2 : ℝ) := by dsimp [L]; constructor <;> linarith
    have hbox : H ∈ Set.Ioo (1 / 2 : ℝ) 1 := by dsimp [H]; constructor <;> linarith
    refine ⟨lbox.1, lbox.2, hbox.1, hbox.2, ?_⟩; intro p; rw [rule, roots csmall.le]
    have li : L ∈ Set.Ioo 0 1 := ⟨lbox.1, by linarith only [lbox.2]⟩
    have he : H ∈ Set.Ioo 0 1 := ⟨by linarith only [hbox.1], hbox.2⟩
    aesop
  · intro tie p; rw [rule, roots tie.le]; have d0 : D=0 := by dsimp [D]; rw [tie]; norm_num
    have half : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    simp only [L, H, d0, sub_zero, add_zero, or_self]
    aesop
  · intro high p; rw [rule]; have not : cost p≠c := by
      dsimp [cost]; intro e; nlinarith only [sq_nonneg (p - 1 / 2), e, high]
    simp [not]
  · intro r s rp lt hi; have gap := sub_pos.mpr lt; have sp := rp.trans lt
    have sum : 0 < 1 - r - s := by linarith
    constructor
    · dsimp [cost]; nlinarith only [mul_pos gap sum]
    · have gain : 0 < 3 * (s + r) - 2 * (s ^ 2 + r * s + r ^ 2) := by
        nlinarith only [mul_pos sp (show 0<1 - 2 * s by linarith),
          mul_pos rp (show 0<1 - 2 * r by linarith),
          mul_pos rp (show 0<1 - 2 * s by linarith), sp, rp]
      dsimp [provision]; nlinarith only [mul_pos gap gain]

end MathlibExt.GameTheory.QuorumParticipationFold
