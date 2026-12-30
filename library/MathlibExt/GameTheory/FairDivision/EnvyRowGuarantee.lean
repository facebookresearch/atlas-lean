/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Sharp guarantees from a single row of envy comparisons -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EnvyRowGuarantee

open Finset

/-- **Normalized values allowed by individual envy bounds.** A player values its own piece
at $a$ and other pieces at $x_i$ for finitely many indices. All values are nonnegative and
sum to one. The player tolerates up to $e_i$ more value on piece $i$ than on its own piece.
These are constraints on one player's valuation, not other players' reports.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, compares all pieces
using a common tolerance. A separate allowance for each comparison is defined here. -/
def Row {I : Type*} [Fintype I] (e : I → ℝ) (a : ℝ) (x : I → ℝ) :=
  0 ≤ a ∧ (∀ i, 0 ≤ x i ∧ x i ≤ a + e i) ∧ a + (∑ i, x i)=1

/-- **Least own share under nonuniform envy allowances.** Let $m$ be the number of other
pieces and $E$ the sum of their nonnegative allowances. The least possible own value is
$\max(0,(1-E)/(m+1))$. If $E≤1$, every competing value equals the own value plus its
allowance at the constructed extremizer. If $E>1$, scaling the allowances by $1/E$ realizes
zero own value. These are actual nonnegative normalized piece values, including $m=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, defines additive envy.
The exact minimum over rows and its two attaining constructions are proved here. -/
theorem minimum {I : Type*} [Fintype I] (e : I → ℝ) (he : ∀ i, 0 ≤ e i) :
    let E := ∑ i, e i; let N := (Fintype.card I : ℝ) + 1
    IsLeast {a : ℝ | ∃ x, Row e a x} (max 0 ((1 - E) / N)) := by
  intro E N; have den : 0 < N := by dsimp [N]; positivity
  constructor
  · by_cases low : E ≤ 1
    · let a := (1 - E) / N; have pos : 0 ≤ a := div_nonneg (sub_nonneg.mpr low) den.le
      change ∃ x, Row e (max 0 a) x; rw [max_eq_right pos]
      refine ⟨fun i => a + e i, pos, fun i => ⟨add_nonneg pos (he i), le_rfl⟩, ?_⟩
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      change a + ((Fintype.card I : ℝ) * a + E)=1
      have h : a * N=1 - E := div_mul_cancel₀ _ den.ne'; dsimp [N] at h; linarith
    · have pos : 0 < E := by linarith
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) den.le)]
      refine ⟨fun i => e i / E, le_rfl, fun i => ⟨div_nonneg (he i) pos.le, ?_⟩, ?_⟩
      · rw [zero_add, div_le_iff₀ pos]; nlinarith [mul_nonneg (he i) (show 0 ≤ E - 1 by linarith)]
      · rw [← sum_div]; change 0 + E / E=1; rw [div_self pos.ne', zero_add]
  · rintro a ⟨x, ha, hx, tot⟩; apply max_le ha; apply (div_le_iff₀ den).2
    have h := sum_le_sum (s := univ) (fun i _ => (hx i).2)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h; dsimp [E, N]; linarith

/-- **Rigidity of the lower-share bound.** Let the real allowances $e_i$ (not required to be
nonnegative) total $E\le 1$, let $m$ be the number of other pieces, and let
$L=\max(0,(1-E)/(m+1))$. Every feasible normalized row satisfies an identity: the sum of
unused allowances equals $m+1$ times $a-L$. So $L$ is a lower bound for the own value $a$, with
equality if and only if every comparison is tight, $x_i=a+e_i$ for all $i$; this includes an
empty family of other pieces. When every allowance is nonnegative, `minimum` shows that $L$ is
the least own value, so then the minimum is attained exactly when every comparison is tight.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, gives the comparison
inequalities. The slack identity and equality criterion for a normalized row are proved here. -/
theorem rigidity {I : Type*} [Fintype I] (e x : I → ℝ) (a : ℝ) (feas : Row e a x)
    (small : (∑ i, e i) ≤ 1) : let N := (Fintype.card I : ℝ) + 1
    let L := max 0 ((1-∑ i, e i) / N)
    (∑ i, (a + e i - x i)) = N * (a - L) ∧ (a=L ↔ ∀ i, x i=a + e i) := by
  intro N L; have den : 0 < N := by dsimp [N]; positivity
  have l : L=(1-∑ i, e i) / N := max_eq_right (div_nonneg (sub_nonneg.mpr small) den.le)
  have nl : L * N = 1-∑ i, e i := by rw [l, div_mul_cancel₀ _ den.ne']
  have sum : (∑ i, (a + e i - x i)) = N * (a - L) := by
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have tot := feas.2.2; dsimp [N] at nl ⊢; linarith
  refine ⟨sum,⟨?_, ?_⟩⟩
  · intro eq i; have n (j : I) : 0 ≤ a + e j - x j := sub_nonneg.mpr (feas.2.1 j).2
    have le := single_le_sum (fun j _ => n j) (mem_univ i); rw [sum, eq, sub_self, mul_zero] at le
    linarith [n i]
  · intro h; have z : (∑ i, (a + e i - x i))=0 := sum_eq_zero fun i _ => by rw [h i, sub_self]
    rw [sum] at z; exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left den.ne')

end MathlibExt.GameTheory.EnvyRowGuarantee
