/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reliability under a common single-delivery prize -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingleHitService

/-- **Supplier's net proceeds when the sponsor rewards exactly one delivery.**
Two suppliers choose their success rates independently in the unit interval.
Each receives $b$ if exactly one succeeds, regardless of which one it is. Choosing
own rate $x$ costs $x²/2$; the other supplier's rate is $y$. A double delivery
provides service but earns neither supplier a prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The shared single-delivery reward and supplier costs are specified here. -/
def net (b x y : ℝ) := b * (x * (1 - y) + (1 - x) * y) - x ^ 2 / 2

/-- **Certain supply can coexist with a sharp ceiling on guaranteed coverage.**
For bonus $b≥1$ the two specialized equilibria give certain service, but the
symmetric equilibrium uniquely minimizes reliability. Its common effort is
$q=b/(1+2b)$. No finite bonus in this range guarantees service with probability
three quarters. For a target $1-t²$ with $1/2<t≤2/3$, the least bonus guaranteeing
the target across equilibria is $(1-t)/(2t-1)$. These claims allow every unilateral
change of either supplier's success probability, not just choosing whether to enter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the payoff
comparison. The coverage ceiling and bonus frontier are derived here. -/
theorem service : let I := Set.Icc (0 : ℝ) 1
    let eq := fun b x y => x ∈ I ∧ y ∈ I ∧ (∀ z ∈ I, net b z y≤net b x y) ∧
      ∀ z ∈ I, net b z x≤net b y x
    let R := fun x y : ℝ => 1 - (1 - x) * (1 - y); let Q := fun b : ℝ => b / (1 + 2 * b)
    (∀ b≥1,∀ x y, (eq b x y ↔ (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=Q b ∧ y=Q b))) ∧
      (∀ b≥1, IsLeast {v | ∃ x y, eq b x y ∧ R x y=v} (R (Q b) (Q b)) ∧
        R (Q b) (Q b)<3 / 4 ∧ IsGreatest {v | ∃ x y, eq b x y ∧ R x y=v} 1) ∧
      ∀ t ∈ Set.Ioc (1 / 2 : ℝ) (2 / 3), IsLeast {b : ℝ | 1≤b ∧ ∀ x y, eq b x y → 1 - t ^ 2≤R x y}
        ((1 - t) / (2 * t - 1)) := by
  intro I eq R Q
  let clip := fun a : ℝ => max 0 (min 1 a)
  have best b y (x : ℝ) (inX : x ∈ I) :
      (∀ z ∈ I, net b z y≤net b x y) ↔ x=clip (b * (1 - 2 * y)) := by
    let a := b * (1 - 2 * y); let k := clip a
    have within : k ∈ I := ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
    have projection z (iz : z ∈ I) : (z - k) * (a - k)≤0 := by
      rcases le_total a 0 with neg|pos
      · have e : k=0 := max_eq_left ((min_le_right ..).trans neg); rw [e]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos iz.1 neg]
      · rcases le_total a 1 with low|high
        · have e : k=a := by dsimp [k, clip]; rw [min_eq_right low, max_eq_right pos]
          rw [e]; ring_nf; rfl
        · have e : k=1 := by dsimp [k, clip]; rw [min_eq_left high]; norm_num
          rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr iz.2) (sub_nonneg.mpr high)
    have gap z : 2 * (net b k y - net b z y)=(z - k) ^ 2 - 2 * (z - k) * (a - k) := by
      dsimp [net, a]; ring
    constructor
    · intro h; by_contra ne; have v := h k within
      nlinarith only [v, gap x, projection x inX, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · intro hit z iz; change x=k at hit; rw [hit]
      nlinarith only [gap z, projection z iz, sq_nonneg (z - k)]
  have qi b (hb : (1 : ℝ)≤b) : Q b ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    have d : 0<1 + 2 * b := by linarith
    exact ⟨div_pos (by linarith) d, (div_lt_iff₀ d).2 (by linarith)⟩
  have char b (hb : (1 : ℝ)≤b) x y : eq b x y ↔
      (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=Q b ∧ y=Q b) := by
    have d : 0<1 + 2 * b := by linarith
    have fixed : Q b * (1 + 2 * b)=b := div_mul_cancel₀ _ d.ne'
    have q := qi b hb
    have qt : Q b ∈ I := ⟨q.1.le, by linarith [q.2]⟩
    have c0 : clip (b * (1 - 2 * 0))=1 := by dsimp [clip]; simp [min_eq_left hb]
    have c1 : clip (b * (1 - 2 * 1))=0 := by
      have e : b * (1 - 2 * 1)≤0 := by linarith
      exact max_eq_left ((min_le_right ..).trans e)
    have cq : clip (b * (1 - 2 * Q b))=Q b := by
      rw [show b * (1 - 2 * Q b)=Q b by linarith only [fixed]]
      dsimp only [clip]; rw [min_eq_right qt.2, max_eq_right q.1.le]
    constructor
    · rintro ⟨ix, iy, xx, yy⟩; have ex := (best b y x ix).1 xx; have ey := (best b x y iy).1 yy
      by_cases x0 : x=0
      · exact Or.inr (Or.inl ⟨x0, by rwa [x0, c0] at ey⟩)
      by_cases x1 : x=1
      · exact Or.inl ⟨x1, by rwa [x1, c1] at ey⟩
      by_cases y0 : y=0
      · exact Or.inl ⟨by rwa [y0, c0] at ex, y0⟩
      by_cases y1 : y=1
      · exact Or.inr (Or.inl ⟨by rwa [y1, c1] at ex, y1⟩)
      have mid z a (h : z=clip a) (lo : z≠0) (hi : z≠1) : z=a := by
        dsimp only [clip] at h; simp only [min_def, max_def] at h; split_ifs at h <;> tauto
      have l := mid _ _ ex x0 x1; have r := mid _ _ ey y0 y1
      have prod : (2 * b - 1) * (x - y)=0 := by nlinarith only [l, r]
      have same := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (by linarith))
      rw [← same] at l; have goal : x=Q b := (eq_div_iff d.ne').2 (by nlinarith only [l])
      exact Or.inr (Or.inr ⟨goal, same.symm.trans goal⟩)
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
      · exact ⟨by norm_num [I], by norm_num [I], (best b 0 1 (by norm_num [I])).2 c0.symm,
          (best b 1 0 (by norm_num [I])).2 c1.symm⟩
      · exact ⟨by norm_num [I], by norm_num [I], (best b 1 0 (by norm_num [I])).2 c1.symm,
          (best b 0 1 (by norm_num [I])).2 c0.symm⟩
      · exact ⟨qt, qt, (best b (Q b) (Q b) qt).2 cq.symm, (best b (Q b) (Q b) qt).2 cq.symm⟩
  have extrema b (hb : (1 : ℝ)≤b) : IsLeast {v | ∃ x y, eq b x y ∧ R x y=v} (R (Q b) (Q b)) ∧
      R (Q b) (Q b)<3 / 4 ∧ IsGreatest {v | ∃ x y, eq b x y ∧ R x y=v} 1 := by
    have q := qi b hb; have gap : R (Q b) (Q b)<3 / 4 := by
      dsimp [R]; nlinarith only [mul_pos (show 0<1 / 2 - Q b by linarith [q.2])
        (show 0<3 / 2 - Q b by linarith [q.2])]
    have high : R 1 0=1 := by norm_num [R]
    have other : R 0 1=1 := by norm_num [R]
    refine ⟨⟨⟨_, _, (char b hb _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩, ?_⟩, gap,
      ⟨⟨1, 0, (char b hb _ _).2 (Or.inl ⟨rfl, rfl⟩), high⟩, ?_⟩⟩
    all_goals rintro _ ⟨x, y, xy, rfl⟩; rcases (char _ hb _ _).1 xy with h | h|h <;>
      obtain ⟨rfl, rfl⟩ := h <;> linarith only [high, other, gap]
  refine ⟨char, extrema, ?_⟩; intro t ht
  have den : 0<2 * t - 1 := by linarith [ht.1]
  have f : 1≤(1 - t) / (2 * t - 1) := (le_div_iff₀ den).2 (by linarith [ht.2])
  have iff b (hb : (1 : ℝ)≤b) : (∀ x y, eq b x y → 1 - t ^ 2≤R x y) ↔ (1 - t) / (2 * t - 1)≤b := by
    obtain ⟨⟨⟨x, y, good, e⟩, lower⟩, _, _⟩ := extrema b hb
    have q := qi b hb; have eqb : Q b * (1 + 2 * b)=b := div_mul_cancel₀ _ (by linarith)
    have test : 1 - t ^ 2≤R (Q b) (Q b) ↔ (1 - t) / (2 * t - 1)≤b := by
      dsimp [R]; rw [div_le_iff₀ den]; have tp : 0<t := by linarith [ht.1]
      have linear : 1 - Q b≤t ↔ 1 - t≤b * (2 * t - 1) := by
        have pos : 0<1 + 2 * b := by linarith
        constructor
        · intro k; nlinarith only [eqb, mul_le_mul_of_nonneg_right k pos.le]
        · intro k; by_contra! bad; nlinarith only [eqb, k, mul_lt_mul_of_pos_right bad pos]
      constructor
      · intro k; apply linear.1; by_contra! bad
        nlinarith only [k, mul_pos (sub_pos.mpr bad) (show 0<1 - Q b + t by linarith [q.2])]
      · intro k; have v := linear.2 k; nlinarith only [mul_nonneg (sub_nonneg.mpr v)
          (show 0≤1 - Q b + t by linarith [q.2])]
    constructor
    · intro all; exact test.1 (e ▸ all x y good)
    · intro cap x y good; exact (test.2 cap).trans (lower ⟨x, y, good, rfl⟩)
  exact ⟨⟨f, (iff _ f).2 le_rfl⟩, fun b h => (iff _ h.1).1 h.2⟩

end MathlibExt.GameTheory.SingleHitService
