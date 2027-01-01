/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Queue entry with a single paid transfer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OneSwitchQueueEntry

/-- **Continuation bill at two queues.** For real $a, b, f, A, B$, the bill of starting at
the first desk (`true`) is
$(b\min(A - a, B + f) + a\min(A, B - b + f))/(a + b)$, and that of starting at the second
desk (`false`) is $(b\min(B, A - a + f) + a\min(B - b, A + f))/(a + b)$. Both are $0$ when
$a + b = 0$.

When $a, b \ge 0$, $a + b > 0$, $A \ge a$, $B \ge b$ and $f \ge 0$, the bill is the expected
remaining wait plus any fee paid. The quoted waits at the first and second desks are $A$ and
$B$. After the quotes,
subtract $a$ from the first wait with probability $b/(a+b)$, and otherwise subtract $b$
from the second; the selected decrement may be zero. The customer then either stays or
pays $f$ to switch once, whichever costs
less. Elapsed time common to both choices is omitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares continuation
values. The queue updates and the one-transfer tariff are specified here. -/
def bill (a b f A B : ℝ) (first : Bool) :=
  (if first then b * min (A - a) (B + f) + a * min A (B - b + f)
   else b * min B (A - a + f) + a * min (B - b) (A + f)) / (a + b)

/-- **The shorter quoted wait need not be the best initial choice.** Let $a$ and $b$ be
the advances of the first and second queues, with $0 < a < b$. Let $f > 0$ be the transfer
fee, and let $A$ and $B$ be the quoted waits at the first and second desks, as in `bill`.
The bill of the first desk is `bill a b f A B true`, and that of the second is
`bill a b f A B false`. A desk is uniquely best when its bill is strictly smaller than the
other's. Let $T = \max(0, a - af/b)$. For all real $A$ and $B$:
- the first desk is uniquely best exactly when $A - B < T$;
- the two bills are equal exactly when $A - B = T$;
- the second desk is uniquely best exactly when $A - B > T$.

Now restrict to quotes with $A \ge a$ and $B \ge b$. The equivalence "the first desk is
uniquely best if and only if $A < B$" holds for all such quotes exactly when $f \ge b$.
Some such quotes with $B < A$ make the first desk uniquely best exactly when $f < b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, supplies backward
comparison. The queue threshold and its strict reversal window are derived here. -/
theorem entry (a b f : ℝ) (ap : 0 < a) (ab : a < b) (fp : 0 < f) :
    let T := max 0 (a - a * f / b)
    (∀ A B : ℝ,
      (bill a b f A B true < bill a b f A B false ↔ A - B < T) ∧
      (bill a b f A B true = bill a b f A B false ↔ A - B = T) ∧
      (bill a b f A B false < bill a b f A B true ↔ T < A - B)) ∧
      ((∀ A B : ℝ, a≤A → b≤B → (bill a b f A B true<bill a b f A B false ↔ A<B)) ↔ b≤f) ∧
      ((∃ A B : ℝ, a≤A ∧ b≤B ∧ B<A ∧ bill a b f A B true<bill a b f A B false) ↔ f<b) := by
  intro T; have bp := ap.trans ab; have den : 0<a + b := by linarith
  let clip := fun z : ℝ => max (-f) (min f z)
  have clamp u v : min u (v + f) - min v (u + f)=clip (u - v) := by
    dsimp [clip]; simp only [min_def, max_def]; split_ifs <;> linarith
  let F := fun z => b * clip (z - a) + a * clip (z + b)
  have delta A B : (bill a b f A B true - bill a b f A B false) * (a + b)=F (A - B) := by
    dsimp [bill, F]; field_simp
    rw [show A - B - a=A - a - B by ring, show A - B + b=A - (B - b) by ring]
    rw [← clamp,← clamp]; ring
  have ratio := div_mul_cancel₀ (a * f) bp.ne'; have pos := mul_pos ap fp
  have tn : 0≤T := le_max_left ..
  have t0 : T=0 ↔ b≤f := by
    dsimp [T]; rw [max_eq_left_iff]; constructor <;> intro h
    · by_contra! bad; nlinarith only [ratio, mul_le_mul_of_nonneg_right h bp.le,
        mul_lt_mul_of_pos_left bad ap]
    · apply sub_nonpos.mpr; apply (le_div_iff₀ bp).2; exact mul_le_mul_of_nonneg_left h ap.le
  have center : -f<T - a ∧ T - a<f ∧ F T=0 := by
    by_cases high : b≤f
    · rw [(t0.mpr high)]; dsimp [F, clip]; simp only [zero_sub, zero_add]; grind
    · have g : 0<a - a * f / b := by
        apply sub_pos.mpr; apply (div_lt_iff₀ bp).2
        nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge high) ap]
      have e : T=a - a * f / b := max_eq_right g.le
      have low : -f<T - a := by
        rw [e]; by_contra! h
        nlinarith only [ratio, mul_lt_mul_of_pos_right ab fp, mul_le_mul_of_nonneg_right h bp.le]
      have mid : T - a<f := by rw [e]; linarith [div_pos pos bp]
      have up : f≤T + b := by linarith
      refine ⟨low, mid, ?_⟩; dsimp [F, clip]
      rw [min_eq_right mid.le, max_eq_right low.le, min_eq_left up, max_eq_right (by linarith), e]
      nlinarith only [ratio]
  have monotone : Monotone clip := by intro x y le; exact max_le_max_left _ (min_le_min_left _ le)
  have left z (lt : z<T) : F z<0 := by
    have strict : clip (z - a)<clip (T - a) := by dsimp [clip]; grind [center.1, center.2.1]
    have w := monotone (show z + b≤T + b by linarith)
    have e := center.2.2; dsimp only [F] at e ⊢
    linarith only [e, mul_lt_mul_of_pos_left strict bp, mul_le_mul_of_nonneg_left w ap.le]
  have right z (gt : T<z) : 0<F z := by
    have strict : clip (T - a)<clip (z - a) := by dsimp [clip]; grind [center.1, center.2.1]
    have w := monotone (show T + b≤z + b by linarith)
    have e := center.2.2; dsimp only [F] at e ⊢
    linarith only [e, mul_lt_mul_of_pos_left strict bp, mul_le_mul_of_nonneg_left w ap.le]
  have eqs A B : (bill a b f A B true<bill a b f A B false ↔ A - B<T) ∧
      (bill a b f A B true=bill a b f A B false ↔ A - B=T) ∧
      (bill a b f A B false<bill a b f A B true ↔ T<A - B) := by
    have d := delta A B; rcases lt_trichotomy (A - B) T with l|e|r
    · have s : bill a b f A B true<bill a b f A B false := by
        by_contra! h; nlinarith only [mul_nonneg (sub_nonneg.mpr h) den.le, d, left _ l]
      grind
    · rw [e, center.2.2] at d
      have v := (mul_eq_zero.mp d).resolve_right den.ne'; grind
    · have s : bill a b f A B false<bill a b f A B true := by
        by_contra! h
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) den.le, d, right _ r]
      grind
  have rev : f<b → ∃ A B : ℝ, a≤A ∧ b≤B ∧ B<A ∧ bill a b f A B true<bill a b f A B false := by
    intro l; have p : 0<T := lt_of_le_of_ne tn (fun e => (not_le_of_gt l) (t0.mp e.symm))
    exact ⟨b + T / 2, b, by linarith, le_rfl, by linarith, (eqs _ _).1.mpr (by linarith)⟩
  refine ⟨fun A B => eqs A B,⟨?_, ?_⟩,⟨?_, rev⟩⟩
  · intro all; by_contra! low; obtain ⟨A, B, aa, bb, c, s⟩ := rev low
    exact (not_lt_of_ge c.le) ((all A B aa bb).1 s)
  · intro high A B _ _; rw [(eqs _ _).1, t0.mpr high]; exact sub_neg
  · rintro ⟨A, B, _, _, c, s⟩; by_contra! high; have v := (eqs A B).1.mp s
    rw [t0.mpr high] at v; linarith

end MathlibExt.GameTheory.OneSwitchQueueEntry
