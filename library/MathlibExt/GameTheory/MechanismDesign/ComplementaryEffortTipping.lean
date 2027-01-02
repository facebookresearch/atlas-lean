/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Equilibrium tipping in a team with complementary efforts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ComplementaryEffortTipping

/-- **An individual joint-success bonus.** Team members independently succeed with
probabilities equal to their efforts $x,y∈[0,1]$. Both successes are required. The first
member receives $f$ only on joint success and incurs $cx^2/2$; the second interchanges
roles, with its own bonus and curvature. The bonus is a face amount, not an unconditional
expected wage. For nonnegative cost curvatures, zero effort from both is always an
equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, asks about joint work.
The complementary probabilities and effort payoff are defined here. -/
def utility (f c x y : ℝ) := f * x * y - c * x ^ 2 / 2

/-- **All equilibria and the least total bonus allowing positive effort.** With positive
curvatures $c,d$ and nonnegative bonuses $f,g$, put $A=f/c$, $B=g/d$. Below $AB=1$ only
zero effort is stable. At equality every feasible point $y=Bx$, $0≤x≤\min(1,A)$ is an
equilibrium. Above equality the only additional profile is $(\min(1,A),\min(1,B))$.
Thus positive effort is possible but never forced. The least total face bonus admitting
such a profile is $2\sqrt{cd}$; only equal bonuses of $\sqrt{cd}$ attain it, irrespective
of how the individual curvatures differ. The result concerns unilateral deviations,
not coalition deviations or transfers between workers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, poses a team-effort
question. The continuous equilibrium correspondence and budget threshold are proved here. -/
theorem tipping (c d : ℝ) (pc : 0 < c) (pd : 0 < d) :
    let I := Set.Icc (0 : ℝ) 1
    let eq := fun f g x y => x ∈ I ∧ y ∈ I ∧
      (∀ z ∈ I, utility f c z y ≤ utility f c x y) ∧ ∀ z ∈ I, utility g d z x ≤ utility g d y x
    let fund := fun f g => 0 ≤ f ∧ 0 ≤ g ∧ ∃ x y, 0 < x ∧ eq f g x y
    let k := Real.sqrt (c * d)
    (∀ f g x y : ℝ, 0 ≤ f → 0 ≤ g → let A := f / c; let B := g / d
      eq f g x y ↔ (x=0 ∧ y=0) ∨ (A * B=1 ∧ x ∈ Set.Icc 0 (min 1 A) ∧ y=B * x) ∨
        (1 < A * B ∧ x=min 1 A ∧ y=min 1 B)) ∧
      IsLeast {z | ∃ f g, fund f g ∧ z=f + g} (2 * k) ∧
      ∀ f g, fund f g → (f + g=2 * k ↔ f=k ∧ g=k) := by
  intro I eq fund k
  have best (f c y : ℝ) (cap : 0 < c) (nf : 0 ≤ f) (ny : 0 ≤ y) x (bx : x ∈ I) :
      (∀ z ∈ I, utility f c z y ≤ utility f c x y) ↔ x=min 1 ((f / c) * y) := by
    let a := (f / c) * y; let t := min 1 a
    have den : a * c=f * y := by dsimp [a]; field_simp [cap.ne']
    have nt : t ∈ I := ⟨le_min zero_le_one (mul_nonneg (div_nonneg nf cap.le) ny), min_le_left ..⟩
    have unique z (bz : z ∈ I) (ne : z ≠ t) : utility f c z y < utility f c t y := by
      have normal : 0 ≤ (a - t) * (t - z) := by
        rcases le_total a 1 with lo|hi
        · dsimp [t]; rw [min_eq_right lo]; simp
        · dsimp [t]; rw [min_eq_left hi]; exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr bz.2)
      dsimp [utility]; nlinarith only [mul_pos cap (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
        mul_nonneg cap.le normal, show (a * c - f * y) * (t - z)=0 by rw [den]; ring]
    constructor
    · intro h; by_contra ne; exact (unique x bx ne).not_ge (h t nt)
    · intro same z bz; rcases eq_or_ne z t with e|ne
      · rw [e, same]
      · rw [same]; exact (unique z bz ne).le
  have rule f g x y (nf : 0 ≤ f) (ng : 0 ≤ g) : let A := f / c; let B := g / d
      eq f g x y ↔ (x=0 ∧ y=0) ∨ (A * B=1 ∧ x ∈ Set.Icc 0 (min 1 A) ∧ y=B * x) ∨
        (1 < A * B ∧ x=min 1 A ∧ y=min 1 B) := by
    intro A B; have na : 0 ≤ A := div_nonneg nf pc.le; have nb : 0 ≤ B := div_nonneg ng pd.le
    have fix : eq f g x y ↔ x ∈ I ∧ y ∈ I ∧ x=min 1 (A * y) ∧ y=min 1 (B * x) := by
      dsimp only [eq]; apply and_congr_right; intro hx; apply and_congr_right; intro hy
      exact and_congr (best _ _ _ pc nf hy.1 _ hx) (best _ _ _ pd ng hx.1 _ hy)
    rw [fix]; constructor
    · rintro ⟨hx, hy, fx, fy⟩; by_cases zero : x=0
      · exact Or.inl ⟨zero, by simpa [zero] using fy⟩
      have pos := lt_of_le_of_ne hx.1 (Ne.symm zero)
      have X := fx.le.trans (min_le_right ..); have Y := fy.le.trans (min_le_right ..)
      have z := mul_le_mul_of_nonneg_left Y na
      have prod : 1 ≤ A * B := (mul_le_mul_iff_left₀ pos).1 (by linarith only [X, z])
      rcases eq_or_lt_of_le prod with e|g
      · right; left; refine ⟨e.symm,⟨hx.1, le_min hx.2 (by
          nlinarith only [X, mul_le_mul_of_nonneg_left hy.2 na])⟩, ?_⟩
        by_contra ne; have ap : 0 < A := lt_of_le_of_ne na (fun no => by rw [← no] at e; linarith)
        have less := mul_lt_mul_of_pos_left (lt_of_le_of_ne Y ne) ap
        nlinarith only [less, X, show (A * B) * x=x by rw [← e, one_mul]]
      · right; right; refine ⟨g, ?_⟩
        have cap : x=1 ∨ y=1 := by
          by_contra! no
          have ex : x=A * y := by rcases min_cases 1 (A * y) with h | h <;> grind
          have ey : y=B * x := by rcases min_cases 1 (B * x) with h | h <;> grind
          have z : (A * B) * x=x := by rw [mul_assoc,← ey,← ex]
          nlinarith only [z, mul_pos (sub_pos.mpr g) pos]
        rcases cap with ex|ey
        · have a1 : 1 ≤ A := by nlinarith only [ex, X, mul_le_mul_of_nonneg_left hy.2 na]
          rw [ex, mul_one] at fy; exact ⟨ex.trans (min_eq_left a1).symm, fy⟩
        · have b1 : 1 ≤ B := by nlinarith only [ey, Y, mul_le_mul_of_nonneg_left hx.2 nb]
          rw [ey, mul_one] at fx; exact ⟨fx, ey.trans (min_eq_left b1).symm⟩
    · rintro (⟨rfl, rfl⟩|⟨prod, hx, rfl⟩|⟨prod, rfl, rfl⟩)
      · simp [I]
      · have x1 := (le_min_iff.mp hx.2).1; have xa := (le_min_iff.mp hx.2).2
        have y1 : B * x ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left xa nb, prod]
        have v : A * (B * x)=x := by rw [← mul_assoc, prod, one_mul]
        exact ⟨⟨hx.1, x1⟩,⟨mul_nonneg nb hx.1, y1⟩, by rw [v, min_eq_right x1],
          (min_eq_right y1).symm⟩
      · refine ⟨⟨le_min zero_le_one na, min_le_left ..⟩,⟨le_min zero_le_one nb, min_le_left ..⟩, ?_⟩
        have red (a b : ℝ) (nn : 0 ≤ a) (pr : 1 ≤ a * b) : min 1 a=min 1 (a * min 1 b) := by
          rw [mul_min_of_nonneg _ _ nn, mul_one, min_left_comm 1 a (a * b),
            min_eq_left pr, min_comm]
        exact ⟨red A B na prod.le, red B A nb (by linarith only [prod])⟩
  have kk : k ^ 2=c * d := Real.sq_sqrt (mul_pos pc pd).le
  have kp : 0 < k := Real.sqrt_pos.2 (mul_pos pc pd)
  have prod (f g : ℝ) : (1 ≤ (f / c) * (g / d)) ↔ c * d ≤ f * g := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos pc pd), one_mul]
  have floor f g (ok : fund f g) : 2 * k ≤ f + g := by
    obtain ⟨nf, ng, x, y, xp, eq⟩ := ok; have r := (rule f g x y nf ng).1 eq
    have ge : 1 ≤ f / c * (g / d) := by rcases r with ⟨z, _⟩|⟨z, _⟩|⟨z, _⟩ <;> grind
    have w := (prod f g).1 ge
    nlinarith only [kk, w, sq_nonneg (f - g), nf, ng, kp]
  have ok : fund k k := by
    have product : k / c * (k / d)=1 := by
      rw [div_mul_div_comm]; apply (div_eq_iff (mul_pos pc pd).ne').2; nlinarith only [kk]
    let x := min 1 (k / c); have xp : 0 < x := lt_min zero_lt_one (div_pos kp pc)
    exact ⟨kp.le, kp.le, x, k / d * x, xp,
      (rule _ _ _ _ kp.le kp.le).2 (Or.inr (Or.inl ⟨product,⟨xp.le, le_rfl⟩, rfl⟩))⟩
  refine ⟨rule,⟨⟨k, k, ok, by ring⟩, by rintro _ ⟨f, g, h, rfl⟩; exact floor f g h⟩, ?_⟩
  intro f g valid; constructor
  · intro eq; obtain ⟨nf, ng, x, y, xp, eqv⟩ := valid; have r := (rule f g x y nf ng).1 eqv
    have ge : 1 ≤ f / c * (g / d) := by rcases r with ⟨z, _⟩|⟨z, _⟩|⟨z, _⟩ <;> grind
    have w := (prod _ _).1 ge
    have same : f=g := by
      by_contra ne
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne), w, kk,
        congrArg (fun a : ℝ => a ^ 2) eq]
    constructor <;> linarith only [same, eq]
  · rintro ⟨rfl, rfl⟩; ring

end MathlibExt.GameTheory.ComplementaryEffortTipping
