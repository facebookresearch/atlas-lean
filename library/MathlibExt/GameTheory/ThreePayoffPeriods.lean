/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Integer periods of three planar stage payoffs -/

@[expose] public section
namespace MathlibExt.GameTheory.ThreePayoffPeriods

/-- **Period word realizing an integer target.** Translate one of three integer stage payoff
vectors to the origin. The other two are $(a,b)$ and $(c,d)$; the requested average after the same
translation is the integer vector $(p,q)$. A word records stage choices: `none` selects the origin,
`some false` the first vector and `some true` the second. Its length and the two coordinate totals
must match the requested period and its target totals. Realization need not be an equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, defines feasible
payoff mixtures via a convex hull. This finite-period realization is defined here. -/
def Realizes (a b c d p q : ℤ) (n : ℕ) (w : List (Option Bool)) :=
  w.length=n ∧ (w.count (some false):ℤ) * a + (w.count (some true):ℤ) * c=n * p ∧
    (w.count (some false):ℤ) * b + (w.count (some true):ℤ) * d=n * q

private theorem counts (w : List (Option Bool)) :
    w.count (some false) + w.count (some true) ≤ w.length := by
  induction w with
  | nil => simp
  | cons h t ih => cases h with
    | none => simp; omega
    | some v => cases v <;> simp <;> omega

/-- **Exact period and forced frequencies.** Orient the two nonzero vectors so their
determinant $D=ad-bc$ is positive, and let the target $(p,q)$ be an integer vector. Write
$U=pd-qc$, $V=aq-bp$. At positive period $n$ there is a word realizing the requested average
precisely when $U,V≥0$, $U+V≤D$, and $D$ divides both $nU$ and $nV$. In every realizing word the two
nonzero stages occur exactly $nU/D$ and $nV/D$ times. This covers edge and vertex targets as well as
interior targets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, gives the payoff
polytope. The divisibility test and finite-word frequencies are proved here. -/
theorem period (a b c d p q : ℤ) (n : ℕ) (pos : 0 < n) : let D := a * d - b * c
    let U := p * d - q * c; let V := a * q - b * p
    0 < D → ((∃ w, Realizes a b c d p q n w) ↔
      0 ≤ U ∧ 0 ≤ V ∧ U + V ≤ D ∧ D ∣ (n:ℤ) * U ∧ D ∣ (n:ℤ) * V) ∧
      ∀ w, Realizes a b c d p q n w → D * (w.count (some false):ℤ)=n * U ∧
        D * (w.count (some true):ℤ)=n * V := by
  intro D U V det
  have identity (w : List (Option Bool)) (ok : Realizes a b c d p q n w) :
      D * (w.count (some false):ℤ)=n * U ∧ D * (w.count (some true):ℤ)=n * V := by
    obtain ⟨_, h, j⟩ := ok; dsimp [D, U, V]; constructor <;>
      nlinarith [congrArg (d * ·) h, congrArg (c * ·) j, congrArg (a * ·) j, congrArg (b * ·) h]
  refine ⟨⟨?_, ?_⟩, identity⟩
  · rintro ⟨w, ok⟩; obtain ⟨i, j⟩ := identity w ok
    have np : (0:ℤ) < n := by exact_mod_cast pos
    have F : 0 ≤ (w.count (some false):ℤ) := by positivity
    have T : 0 ≤ (w.count (some true):ℤ) := by positivity
    have len : (w.count (some false):ℤ) + w.count (some true) ≤ n := by
      exact_mod_cast (counts w).trans (le_of_eq ok.1)
    refine ⟨nonneg_of_mul_nonneg_right (i ▸ mul_nonneg det.le F) np,
      nonneg_of_mul_nonneg_right (j ▸ mul_nonneg det.le T) np, ?_,⟨_, i.symm⟩,⟨_, j.symm⟩⟩
    apply (le_of_mul_le_mul_left (a := (n:ℤ)) _ np)
    nlinarith [mul_le_mul_of_nonneg_left len det.le]
  · rintro ⟨u, v, room,⟨f, F⟩,⟨t, T⟩⟩
    have np : (0:ℤ) ≤ n := by positivity
    have nf := nonneg_of_mul_nonneg_right (F ▸ mul_nonneg np u) det
    have nt := nonneg_of_mul_nonneg_right (T ▸ mul_nonneg np v) det
    have cap : f + t ≤ n := by
      apply le_of_mul_le_mul_left (a := D) _ det; nlinarith [mul_le_mul_of_nonneg_left room np]
    let W := List.replicate f.toNat (some false) ++ List.replicate t.toNat (some true) ++
      List.replicate (n - f.toNat - t.toNat) none
    have fcount : (W.count (some false):ℤ) = f := by simp [W, List.count_replicate, nf]
    have tcount : (W.count (some true):ℤ) = t := by simp [W, List.count_replicate, nt]
    refine ⟨W, ?_, ?_, ?_⟩
    · dsimp [W]; simp only [List.length_append, List.length_replicate]; omega
    all_goals rw [fcount, tcount]
    · dsimp [D, U, V] at F T det; apply mul_left_cancel₀ det.ne' (b := _)
      nlinarith [congrArg (a * ·) F, congrArg (c * ·) T]
    · dsimp [D, U, V] at F T det; apply mul_left_cancel₀ det.ne' (b := _)
      nlinarith [congrArg (b * ·) F, congrArg (d * ·) T]

/-- **All feasible periods have one generator.** When the determinant $D=ad-bc$ is positive and the
integer target $(p,q)$ lies in the closed payoff triangle, some positive period is feasible. There
is a positive integer $g$ such that a positive period has a word realizing the target exactly when
it is divisible by $g$. In particular $g$ is itself feasible and is the least feasible positive
period. This concerns word length, not the least period of each individual word.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, describes the
payoff polytope. The generator property for periodic play is proved here. -/
theorem generator (a b c d p q : ℤ) :
    let D := a * d - b * c; let U := p * d - q * c; let V := a * q - b * p
    0 < D → 0 ≤ U → 0 ≤ V → U + V ≤ D → ∃ g : ℕ, 0 < g ∧ ∀ n : ℕ, 0 < n →
      ((∃ w, Realizes a b c d p q n w) ↔ g ∣ n) := by
  classical
  intro D U V det u v room; let P := fun k : ℕ => D ∣ (k:ℤ) * U ∧ D ∣ (k:ℤ) * V
  have many : ∃ k : ℕ, 0 < k ∧ P k := by
    refine ⟨D.toNat, by omega, ?_⟩; dsimp [P]; rw [Int.toNat_of_nonneg det.le]; simp
  let g := Nat.find many; obtain ⟨gp, good⟩ := Nat.find_spec many
  change 0 < g at gp; change P g at good
  have times (n) (pn : P n) (m : ℕ) : P (m * n) := by
    dsimp [P]; rw [mul_assoc, mul_assoc]
    exact ⟨dvd_mul_of_dvd_right pn.1 _, dvd_mul_of_dvd_right pn.2 _⟩
  refine ⟨g, gp, ?_⟩; intro n pos; rw [(period a b c d p q n pos det).1]
  change (0 ≤ U ∧ 0 ≤ V ∧ U + V ≤ D ∧ P n) ↔ _; simp only [u, v, room, true_and]
  constructor
  · intro pn; apply Nat.dvd_iff_mod_eq_zero.mpr; by_contra h
    have t := times g good (n / g); have decomp := Nat.mod_add_div n g
    have zz : ((n % g : ℕ):ℤ) + ((n / g * g : ℕ):ℤ)=n := by
      rw [Nat.mul_comm (n / g) g]; exact_mod_cast decomp
    have eq := eq_sub_of_add_eq zz
    have left : P (n % g) := by
      change D ∣ ((n % g : ℕ):ℤ) * U ∧ D ∣ ((n % g : ℕ):ℤ) * V
      rw [eq, sub_mul, sub_mul]; exact ⟨dvd_sub pn.1 t.1, dvd_sub pn.2 t.2⟩
    exact (Nat.not_le_of_gt (Nat.mod_lt n gp)) (Nat.find_min' many ⟨by omega, left⟩)
  · rintro ⟨m, rfl⟩; rw [Nat.mul_comm]; exact times g good m

end MathlibExt.GameTheory.ThreePayoffPeriods
