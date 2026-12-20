/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # A single-item return or one bundled return -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingleReturnOrWholeKit

/-- **Physical recovery from a posted return guarantee.** A customer holds two
items with use values $x,y$. Resale recovers the same $s$ per item. Under an
individual return at most one item may be surrendered for refund $r$; the
customer chooses the lower use value and returns it if that is at most $r$.
Under a kit return both or neither are surrendered at refund $2r$. Measure
physical gains versus keeping both, not the monetary refund transferred.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The two return technologies and payoffs are specified here. -/
def gain (kit : Bool) (s r x y : ℝ) := if kit then
  (if x + y≤2 * r then 2 * s - x - y else 0) else (if min x y≤r then s - min x y else 0)

/-- **One return authorization switches from individual to bundled recovery only once.**
In either design a refund equal to salvage maximizes the gain at every pair of use
values. For salvage and refund in $[0,1]$, it is the only refund that does so at every
pair of use values in $[0,1]$. Compare $\mathrm{single}(s)=s²-s³/3$ with
$\mathrm{kit}(s)$, equal to $4s³/3$ up to one half and to $2s-1+4(1-s)³/3$ above.
On $[0,1]$ they tie only at zero and at the root $c$ of $1-6s+9s²-3s³=0$ between
$3/5$ and $5/8$; $\mathrm{single}$ is strictly larger on $(0,c)$ and $\mathrm{kit}$
on $(c,1]$. The theorem does not relate these two formulas to average gains.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the payoff
comparison. The salvage threshold and choice of guarantee are derived here. -/
theorem switch :
    let I := Set.Icc (0 : ℝ) 1
    let single := fun s : ℝ => s ^ 2 - s ^ 3 / 3
    let kit := fun s : ℝ => if s≤1 / 2 then 4 * s ^ 3 / 3 else 2 * s - 1 + 4 * (1 - s) ^ 3 / 3
    let poly := fun s : ℝ => 1 - 6 * s + 9 * s ^ 2 - 3 * s ^ 3
    (∀ b s r x y, gain b s r x y≤gain b s s x y) ∧
    (∀ b s, s ∈ I → ∀ r ∈ I, (∀ x ∈ I,∀ y ∈ I, gain b s s x y≤gain b s r x y) ↔ r=s) ∧
      ∃ c ∈ Set.Ioo (3 / 5 : ℝ) (5 / 8), poly c=0 ∧ ∀ s ∈ I,
        (kit s=single s ↔ s=0 ∨ s=c) ∧ (kit s<single s ↔ 0<s ∧ s<c) ∧
          (single s<kit s ↔ c<s) := by
  intro I single kit poly
  have mono : StrictMonoOn poly (Set.Icc (1 / 2 : ℝ) 1) := by
    intro x hx y hy xy
    have coeff : 0< -2 + 3 * (x + y) - (x ^ 2 + x * y + y ^ 2) := by
      have h₁ := mul_nonneg (show 0≤x - 1 / 2 by linarith [hx.1])
        (show 0≤3 / 2 - x by linarith [hx.2])
      have h₂ := mul_nonneg (show 0≤y - 1 / 2 by linarith [hy.1])
        (show 0≤5 / 2 - x - y by linarith [hx.2, hy.2])
      nlinarith only [h₁, h₂, hx.1, hy.1]
    dsimp [poly]; nlinarith only [mul_pos (sub_pos.mpr xy) coeff]
  refine ⟨?_, ?_, ?_⟩
  · intro b s r x y
    cases b <;> simp only [gain, Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> linarith
  · intro b s hs r hr; constructor
    · intro all; by_contra ne; let v := (r + s) / 2
      have vi : v ∈ I := ⟨by dsimp [v]; linarith [hs.1, hr.1], by dsimp [v]; linarith [hs.2, hr.2]⟩
      have e := all v vi v vi
      cases b <;> simp only [gain, Bool.false_eq_true,↓reduceIte, min_self] at e
      all_goals dsimp only [v] at e; split_ifs at e <;> exact ne (by linarith)
    · rintro rfl x _ y _; rfl
  · have lo : poly (3 / 5)<0 := by norm_num [poly]
    have hi : 0<poly (5 / 8) := by norm_num [poly]
    obtain ⟨c, hc, zero⟩ := intermediate_value_Icc (by norm_num : (3 / 5 : ℝ)≤5 / 8)
      (show ContinuousOn poly _ by dsimp [poly]; fun_prop) ⟨lo.le, hi.le⟩
    have cl : 3 / 5<c := lt_of_le_of_ne hc.1 (by intro eq; rw [← eq] at zero; linarith)
    have cu : c<5 / 8 := lt_of_le_of_ne hc.2 (by intro eq; rw [eq] at zero; linarith)
    have ci : c ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨c,⟨cl, cu⟩, zero, ?_⟩; intro s hs
    by_cases small : s≤1 / 2
    · dsimp only [kit, single]; rw [ite_eq_left small]
      have sc : s<c := by linarith
      rcases eq_or_lt_of_le hs.1 with eq|pos
      · rw [← eq]; norm_num; linarith
      · have d := mul_pos (sq_pos_of_pos pos) (show 0<3 - 5 * s by linarith)
        constructor
        · exact iff_of_false (by intro e; nlinarith only [d, e]) (by rintro (e|e) <;> linarith)
        · exact ⟨⟨fun _ => ⟨pos, sc⟩, fun _ => by nlinarith only [d]⟩,
            iff_of_false (by intro e; nlinarith only [d, e]) (not_lt_of_ge sc.le)⟩
    · have si : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge small, hs.2⟩
      have diff : 3 * (kit s - single s)=poly s := by
        dsimp [kit, single, poly]; rw [ite_eq_right small]; ring
      have pos : 0<s := by linarith [si.1]
      rcases lt_trichotomy s c with l|e|r
      · have h := mono si ci l; rw [zero] at h
        constructor
        · exact iff_of_false (by intro eq; linarith) (by rintro (z|z) <;> linarith)
        · exact ⟨⟨fun _ => ⟨pos, l⟩, fun _ => by linarith⟩, iff_of_false (by linarith) l.not_gt⟩
      · rw [e, zero] at diff; rw [e]; exact ⟨iff_of_true (by linarith) (Or.inr rfl),
          iff_of_false (by linarith) (fun bad => (lt_irrefl _ bad.2)),
          iff_of_false (by linarith) (lt_irrefl _)⟩
      · have h := mono ci si r; rw [zero] at h
        constructor
        · exact iff_of_false (by intro eq; linarith) (by rintro (z|z) <;> linarith)
        · exact ⟨iff_of_false (by linarith) (fun bad => r.not_gt bad.2),
            iff_of_true (by linarith) r⟩

end MathlibExt.GameTheory.SingleReturnOrWholeKit
