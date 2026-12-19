/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPSymmetry
public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPPositionReversal
public import MathlibExt.Combinatorics.Enumerative.KingPermutationPatterns
public import MathlibExt.Combinatorics.Enumerative.PermutationStatistics
public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPAboveFourSymmetry
public import MathlibExt.Combinatorics.Enumerative.KingPermutationsKingPermutationNotSeparable
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating functions and symmetries for king permutations avoiding flat patterns

This module completes the formalization of Li and Kitaev's results on king permutations avoiding
flat partially ordered patterns of size $4$, proving the rational generating functions for
$P_1$-avoiding and $P_2$-avoiding king permutations (Theorems 3 and 4) as well as the
complement and reverse-complement symmetries for $Q_2$ and $Q_3$ (Corollaries 5 and 6).

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, pp. 1–18, Theorems 3–4 and Corollaries 5–6.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Basic statistics and length bounds -/

/-- **Statistics of the permutation $123$.** The identity permutation of $\{0, 1, 2\}$, written
$012$ in one-line notation and $123$ after shifting every value up by one, has two ascents, no
descents, three left-to-right maxima, one right-to-left maximum, one left-to-right minimum and
three right-to-left minima.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1 (statistics). -/
theorem permStats_one_fin_three :
    permAscentCount (1 : Equiv.Perm (Fin 3)) = 2 ∧ permDescentCount (1 : Equiv.Perm (Fin 3)) = 0 ∧
      permLeftToRightMaxCount (1 : Equiv.Perm (Fin 3)) = 3 ∧
      permRightToLeftMaxCount (1 : Equiv.Perm (Fin 3)) = 1 ∧
      permLeftToRightMinCount (1 : Equiv.Perm (Fin 3)) = 1 ∧
      permRightToLeftMinCount (1 : Equiv.Perm (Fin 3)) = 3 := by
  decide

/-- **Statistics of the permutation $321$.** The reversal permutation $i \mapsto 2 - i$ of
$\{0, 1, 2\}$, written $210$ in one-line notation and $321$ after shifting every value up by
one, has no ascents, two descents, one left-to-right maximum, three right-to-left maxima, three
left-to-right minima and one right-to-left minimum.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1 (statistics). -/
theorem permStats_revPerm_fin_three :
    permAscentCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 0 ∧
      permDescentCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 2 ∧
      permLeftToRightMaxCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 1 ∧
      permRightToLeftMaxCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 ∧
      permLeftToRightMinCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 ∧
      permRightToLeftMinCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 1 := by
  decide

/-- **Containing $P_{j+1}$ forces length at least $4$.** Let $\sigma$ be a permutation of
$\{0, 1, \dots, n - 1\}$ and let $j \in \{0, 1, 2, 3\}$. If $\sigma$ contains the flat partially
ordered pattern $P_{j+1}$ of size $4$, in which label $j + 1$ lies below the other three labels,
then $n \ge 4$.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1.1. -/
theorem four_le_of_containsFlatPOPBelow {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin 4}
    (h : ContainsFlatPOPBelow σ j) : 4 ≤ n := by
  obtain ⟨f, -⟩ := h
  simpa using Fintype.card_le_of_embedding f.toEmbedding

/-- **Containing $Q_{j+1}$ forces length at least $4$.** Let $\sigma$ be a permutation of
$\{0, 1, \dots, n - 1\}$ and let $j \in \{0, 1, 2, 3\}$. If $\sigma$ contains the flat partially
ordered pattern $Q_{j+1}$ of size $4$, in which label $j + 1$ lies above the other three labels,
then $n \ge 4$.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1.1. -/
theorem four_le_of_containsFlatPOPAbove {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin 4}
    (h : ContainsFlatPOPAbove σ j) : 4 ≤ n := by
  obtain ⟨f, -⟩ := h
  simpa using Fintype.card_le_of_embedding f.toEmbedding

/-- **Constant term of $A_{P_{j+1}}$.** For every $j \in \{0, 1, 2, 3\}$, the coefficient of $x^0$
in the generating function $A_{P_{j+1}}(x; p, q, u, v)$ of king permutations avoiding the flat
partially ordered pattern $P_{j+1}$ is the constant polynomial $1$.

The empty permutation is the only permutation of length $0$; it is a king permutation, it avoids
$P_{j+1}$, and it has no ascents, descents, left-to-right maxima or right-to-left maxima.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1.4 and proof of Theorem 3. -/
theorem constantCoeff_kingFlatPOPBelowGF (j : Fin 4) :
    PowerSeries.constantCoeff (kingFlatPOPBelowGF j) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, kingFlatPOPBelowGF, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin 0))]
  · simp [permAscentCount, permDescentCount, permLeftToRightMaxCount, permRightToLeftMaxCount]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i => i.elim0, fun h => by simpa using four_le_of_containsFlatPOPBelow h⟩
  · intro b _ hb
    exact absurd (Subsingleton.elim b 1) hb

/-- **Constant term of $\bar A_{Q_{j+1}}$.** For every $j \in \{0, 1, 2, 3\}$, the coefficient of
$x^0$ in the generating function $\bar A_{Q_{j+1}}(x; p, q, s, t)$ of king permutations avoiding
the flat partially ordered pattern $Q_{j+1}$ is the constant polynomial $1$.

The empty permutation is the only permutation of length $0$; it is a king permutation, it avoids
$Q_{j+1}$, and it has no ascents, descents, left-to-right minima or right-to-left minima.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Section 1.4 and proof of Theorem 3. -/
theorem constantCoeff_kingFlatPOPAboveGF (j : Fin 4) :
    PowerSeries.constantCoeff (kingFlatPOPAboveGF j) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, kingFlatPOPAboveGF, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin 0))]
  · simp [permAscentCount, permDescentCount, permLeftToRightMinCount, permRightToLeftMinCount]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i => i.elim0, fun h => by simpa using four_le_of_containsFlatPOPAbove h⟩
  · intro b _ hb
    exact absurd (Subsingleton.elim b 1) hb

/-! ### Symmetries for $Q_2$ and $Q_3$ (Corollaries 5 and 6) -/

private def compPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.trans Fin.revPerm

private theorem compPerm_involutive {n : ℕ} : Function.Involutive (compPerm (n := n)) := by
  intro σ; apply Equiv.ext; intro i; exact Fin.rev_rev (σ i)

private theorem rev_succ_iff' {n : ℕ} (i j : Fin n) :
    (i.rev : ℕ) + 1 = j.rev ↔ (j : ℕ) + 1 = i := by
  simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega

private theorem isKingPerm_compPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsKingPerm (compPerm σ) ↔ IsKingPerm σ := by
  simp only [IsKingPerm, compPerm, Equiv.trans_apply, Fin.revPerm_apply, ne_eq, rev_succ_iff',
    and_comm]

private theorem containsFlatPOPAbove_compPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin 4) :
    ContainsFlatPOPAbove (compPerm σ) j ↔ ContainsFlatPOPBelow σ j := by
  simp only [ContainsFlatPOPAbove, ContainsFlatPOPBelow, compPerm, Equiv.trans_apply,
    Fin.revPerm_apply, Fin.rev_lt_rev]

/-- **The king generating function avoiding $Q_2$.** Let $A_{P_2}(x, p, q, u, v)$ be the
generating function of king permutations avoiding the flat pattern $P_2$ (label $2$ below labels
$1, 3, 4$), where $x, p, q, u, v$ mark length, ascents, descents, left-to-right maxima and
right-to-left maxima, and let $\bar A_{Q_2}(x, p, q, s, t)$ be the generating function of king
permutations avoiding the flat pattern $Q_2$ (label $2$ above labels $1, 3, 4$), where
$x, p, q, s, t$ mark length, ascents, descents, left-to-right minima and right-to-left minima.
Then $\bar A_{Q_2}(x, p, q, s, t) = A_{P_2}(x, q, p, s, t)$: the coefficient of each power of $x$
in $\bar A_{Q_2}$ is obtained from the corresponding coefficient of $A_{P_2}$ by exchanging $p$
and $q$.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Corollary 5. -/
theorem kingFlatPOPAboveGF_one_eq_rename :
    kingFlatPOPAboveGF 1 =
      PowerSeries.map (MvPolynomial.rename ⇑(Equiv.swap (0 : Fin 4) 1)).toRingHom
        (kingFlatPOPBelowGF 1) := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [kingFlatPOPAboveGF, kingFlatPOPBelowGF, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    map_sum]
  symm
  refine Finset.sum_bij (fun σ _ => compPerm σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, isKingPerm_compPerm,
      containsFlatPOPAbove_compPerm] using hσ
  · intro σ _ τ _ h
    exact compPerm_involutive.injective h
  · intro τ hτ
    refine ⟨compPerm τ, ?_, compPerm_involutive τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [← isKingPerm_compPerm (compPerm τ), ← containsFlatPOPAbove_compPerm (compPerm τ),
      compPerm_involutive τ]
    exact hτ
  · intro σ _
    have h₂ : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have h₃ : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    have rename_X (i : Fin 4) :
        (MvPolynomial.rename ⇑(Equiv.swap (0 : Fin 4) 1)).toRingHom (MvPolynomial.X i) =
          (MvPolynomial.X (Equiv.swap 0 1 i) : MvPolynomial (Fin 4) ℤ) :=
      MvPolynomial.rename_X _ _
    have hasc : permAscentCount (compPerm σ) = permDescentCount σ := by
      simp only [permAscentCount, permDescentCount, compPerm, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.rev_lt_rev]
    have hdes : permDescentCount (compPerm σ) = permAscentCount σ := by
      simp only [permDescentCount, permAscentCount, compPerm, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.rev_lt_rev]
    have hl : permLeftToRightMinCount (compPerm σ) = permLeftToRightMaxCount σ := by
      simp only [permLeftToRightMinCount, permLeftToRightMaxCount, compPerm, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.rev_lt_rev]
    have hr : permRightToLeftMinCount (compPerm σ) = permRightToLeftMaxCount σ := by
      simp only [permRightToLeftMinCount, permRightToLeftMaxCount, compPerm, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.rev_lt_rev]
    simp only [map_mul, map_pow, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, h₂, h₃,
      hasc, hdes, hl, hr]
    rw [mul_comm (MvPolynomial.X 1 ^ permAscentCount σ)]

private def revCompPerm {n : ℕ} : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Fin.revPerm.permCongr

private theorem revCompPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    revCompPerm σ i = (σ i.rev).rev := rfl

private theorem revCompPerm_involutive {n : ℕ} :
    Function.Involutive (revCompPerm (n := n)) := by
  intro σ; ext i; simp only [revCompPerm_apply, Fin.rev_rev]

private theorem isKingPerm_revCompPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsKingPerm (revCompPerm σ) ↔ IsKingPerm σ := by
  have forward (τ : Equiv.Perm (Fin n)) (h : IsKingPerm τ) : IsKingPerm (revCompPerm τ) := by
    rw [isKingPerm_iff] at h ⊢
    intro i j hij
    obtain ⟨h₁, h₂⟩ := h j.rev i.rev (rev_adjacent hij)
    constructor
    · intro he; apply h₁
      simpa only [revCompPerm_apply, Fin.rev_rev] using (rev_adjacent he.symm).symm
    · intro he; apply h₂
      simpa only [revCompPerm_apply, Fin.rev_rev] using (rev_adjacent he.symm).symm
  exact ⟨fun h => revCompPerm_involutive σ ▸ forward _ h, forward σ⟩

private theorem containsFlatPOPAbove_revCompPerm_two {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsFlatPOPAbove (revCompPerm σ) 2 ↔ ContainsFlatPOPBelow σ 1 := by
  rw [ContainsFlatPOPAbove, containsFlatPOPBelow_iff]
  let reflect (f : Fin 4 ↪o Fin n) : Fin 4 ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i.rev).rev) (fun _ _ hij =>
      Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij)))
  have reflect_apply (f : Fin 4 ↪o Fin n) (i : Fin 4) : reflect f i = (f i.rev).rev := rfl
  have h₁ : (1 : Fin 4).rev = 2 := by decide
  have h₂ : (2 : Fin 4).rev = 1 := by decide
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨reflect f, fun m hm => ?_⟩
    have hm' : m.rev ≠ 2 := fun e => hm (by simpa only [Fin.rev_rev, h₂] using congrArg Fin.rev e)
    simpa only [revCompPerm_apply, Fin.rev_lt_rev, reflect_apply, h₁] using hf m.rev hm'
  · rintro ⟨f, hf⟩
    refine ⟨reflect f, fun m hm => ?_⟩
    have hm' : m.rev ≠ 1 := fun e => hm (by simpa only [Fin.rev_rev, h₁] using congrArg Fin.rev e)
    simpa only [revCompPerm_apply, Fin.rev_lt_rev, reflect_apply, Fin.rev_rev, h₂]
      using hf m.rev hm'

/-- **The king generating function avoiding $Q_3$.** Let $A_{P_2}(x, p, q, u, v)$ be the
generating function of king permutations avoiding the flat pattern $P_2$ (label $2$ below labels
$1, 3, 4$), where $x, p, q, u, v$ mark length, ascents, descents, left-to-right maxima and
right-to-left maxima, and let $\bar A_{Q_3}(x, p, q, s, t)$ be the generating function of king
permutations avoiding the flat pattern $Q_3$ (label $3$ above labels $1, 2, 4$), where
$x, p, q, s, t$ mark length, ascents, descents, left-to-right minima and right-to-left minima.
Then $\bar A_{Q_3}(x, p, q, s, t) = A_{P_2}(x, p, q, t, s)$: the coefficient of each power of $x$
in $\bar A_{Q_3}$ is obtained from the corresponding coefficient of $A_{P_2}$ by exchanging the
last two variables.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Corollary 6. -/
theorem kingFlatPOPAboveGF_two_eq_rename :
    kingFlatPOPAboveGF 2 =
      PowerSeries.map (MvPolynomial.rename ⇑(Equiv.swap (2 : Fin 4) 3)).toRingHom
        (kingFlatPOPBelowGF 1) := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [kingFlatPOPAboveGF, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    coeff_kingFlatPOPBelowGF, map_sum]
  symm
  refine Finset.sum_equiv revCompPerm ?_ ?_
  · intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ IsKingPerm (revCompPerm σ) ∧ ¬ ContainsFlatPOPAbove (revCompPerm σ) 2
    rw [isKingPerm_revCompPerm, containsFlatPOPAbove_revCompPerm_two]
  · intro σ _
    have unreverse : Fin.revPerm.trans (revCompPerm σ) = σ.trans Fin.revPerm := by
      ext i; simp only [Equiv.trans_apply, Fin.revPerm_apply, revCompPerm_apply, Fin.rev_rev]
    have undoPos : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by
      ext i; simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    have hasc : permAscentCount (revCompPerm σ) = permAscentCount σ := by
      change permAscentCount (Fin.revPerm.trans (σ.trans Fin.revPerm)) = _
      rw [permAscentCount_rev]
      simp only [permDescentCount, permAscentCount, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev]
    have hdes : permDescentCount (revCompPerm σ) = permDescentCount σ := by
      rw [← permAscentCount_rev, unreverse]
      simp only [permAscentCount, permDescentCount, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev]
    have hl : permLeftToRightMinCount (revCompPerm σ) = permRightToLeftMaxCount σ := by
      rw [← permLeftToRightMaxCount_rev]
      simp only [permLeftToRightMinCount, permLeftToRightMaxCount, revCompPerm_apply,
        Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    have hr : permRightToLeftMinCount (revCompPerm σ) = permLeftToRightMaxCount σ := by
      have h := permLeftToRightMaxCount_rev (Fin.revPerm.trans σ)
      rw [undoPos] at h
      rw [h]
      simp only [permRightToLeftMinCount, permRightToLeftMaxCount, revCompPerm_apply,
        Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    let e : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have h₀ : e 0 = 0 := by decide
    have h₁ : e 1 = 1 := by decide
    have h₂ : e 2 = 3 := Equiv.swap_apply_left _ _
    have h₃ : e 3 = 2 := Equiv.swap_apply_right _ _
    have rename_X (i : Fin 4) :
        (MvPolynomial.rename ⇑e).toRingHom (MvPolynomial.X i) =
          (MvPolynomial.X (e i) : MvPolynomial (Fin 4) ℤ) :=
      MvPolynomial.rename_X _ _
    change (MvPolynomial.rename ⇑e).toRingHom _ =
      MvPolynomial.X 0 ^ permAscentCount (revCompPerm σ) *
        MvPolynomial.X 1 ^ permDescentCount (revCompPerm σ) *
        MvPolynomial.X 2 ^ permLeftToRightMinCount (revCompPerm σ) *
        MvPolynomial.X 3 ^ permRightToLeftMinCount (revCompPerm σ)
    simp only [map_mul, map_pow, rename_X, h₀, h₁, h₂, h₃, hasc, hdes, hl, hr]
    ac_rfl

/-! ### Power series coefficient helpers -/

private theorem coeff_X_pow_mul_series {R : Type*} [Semiring R] (k : ℕ) (S : PowerSeries R)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * S) =
      if k ≤ n then PowerSeries.coeff (n - k) S else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, ih n]
      simp
private theorem coeff_C_mul_X_pow_mul {R : Type*} [Semiring R] (a : R) (k : ℕ) (S : PowerSeries R)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ k * S) =
      if k ≤ n then a * PowerSeries.coeff (n - k) S else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_series]
  split_ifs <;> simp

private theorem coeff_C_mul_X {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X) = if n = 1 then a else 0 := by
  have h := coeff_C_mul_X_pow_mul a 1 (1 : PowerSeries R) n
  simp only [pow_one, mul_one, PowerSeries.coeff_one] at h
  rw [h]
  rcases n with _ | _ | n <;> simp

private theorem coeff_C_mul_X_mul {R : Type*} [Semiring R] (a : R) (S : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * S) =
      if 1 ≤ n then a * PowerSeries.coeff (n - 1) S else 0 := by
  simpa using coeff_C_mul_X_pow_mul a 1 S n

/-! ### Rational generating function for $P_1$-avoiding king permutations (Theorem 3) -/

/-- A permutation of `Fin n` is gap-king if adjacent entries never differ by `1`, except possibly
the top two values `n - 2` and `n - 1`. -/
private def IsGapKingPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = i + 1 →
    ((σ i : ℕ) + 1 = σ j → (σ j : ℕ) + 1 = n) ∧
    ((σ j : ℕ) + 1 = σ i → (σ i : ℕ) + 1 = n)

private theorem IsKingPerm.isGapKingPerm {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : IsKingPerm σ) :
    IsGapKingPerm σ :=
  fun i j hij => ⟨fun e => absurd e (h i j hij).1, fun e => absurd e (h i j hij).2⟩

private theorem containsFlatPOPBelow_zero_of_three {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {i a b c : Fin n} (ha : i < a) (hb : i < b) (hc : i < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsa : σ i < σ a) (hsb : σ i < σ b) (hsc : σ i < σ c) :
    ContainsFlatPOPBelow σ 0 := by
  have mkWitness {x y z : Fin n} (hix : i < x) (hxy : x < y) (hyz : y < z)
      (hsx : σ i < σ x) (hsy : σ i < σ y) (hsz : σ i < σ z) :
      ContainsFlatPOPBelow σ 0 := by
    refine ⟨OrderEmbedding.ofStrictMono ![i, x, y, z] ?_, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;>
        first
          | exact hix
          | exact hxy
          | exact hyz
          | exact hix.trans hxy
          | exact hxy.trans hyz
          | exact (hix.trans hxy).trans hyz
          | exact absurd huv (by decide)
    · intro m hm
      fin_cases m
      · exact absurd rfl hm
      · exact hsx
      · exact hsy
      · exact hsz
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact mkWitness ha h1 h3 hsa hsb hsc
  · exact mkWitness ha h2 h3 hsa hsc hsb
  · exact absurd (h1.trans h3) h2.not_gt
  · exact mkWitness hc h2 h1 hsc hsa hsb
  · exact mkWitness hb h1 h2 hsb hsa hsc
  · exact absurd (h1.trans h2) h3.not_gt
  · exact mkWitness hb h3 h2 hsb hsc hsa
  · exact mkWitness hc h3 h1 hsc hsb hsa

private theorem p1_first_ge {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hno : ¬ ContainsFlatPOPBelow σ 0) (h0 : 0 < n) :
    n ≤ (σ ⟨0, h0⟩ : ℕ) + 3 := by
  by_contra hlt
  push Not at hlt
  let v1 : Fin n := ⟨n - 1, by omega⟩
  let v2 : Fin n := ⟨n - 2, by omega⟩
  let v3 : Fin n := ⟨n - 3, by omega⟩
  have hpos (v : Fin n) (hv : σ ⟨0, h0⟩ < v) : (⟨0, h0⟩ : Fin n) < σ.symm v := by
    have hne : σ.symm v ≠ ⟨0, h0⟩ := fun e => by
      have := congrArg σ e; simp at this; exact hv.ne this.symm
    exact Nat.pos_of_ne_zero (fun e => hne (Fin.ext e))
  have hv1 : σ ⟨0, h0⟩ < v1 := by change (σ ⟨0, h0⟩ : ℕ) < n - 1; omega
  have hv2 : σ ⟨0, h0⟩ < v2 := by change (σ ⟨0, h0⟩ : ℕ) < n - 2; omega
  have hv3 : σ ⟨0, h0⟩ < v3 := by change (σ ⟨0, h0⟩ : ℕ) < n - 3; omega
  refine hno (containsFlatPOPBelow_zero_of_three (hpos v1 hv1) (hpos v2 hv2) (hpos v3 hv3)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v2] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v3] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v2, v3] at this; omega)
    (by simpa using hv1) (by simpa using hv2) (by simpa using hv3))

private theorem p1_second_of_sub_three {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hgap : IsGapKingPerm σ) (hno : ¬ ContainsFlatPOPBelow σ 0) (h1 : 1 < n)
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) + 3 = n) :
    (σ ⟨1, h1⟩ : ℕ) + 1 = n := by
  have hadj := hgap ⟨0, by omega⟩ ⟨1, h1⟩ rfl
  have hne0 : (σ ⟨1, h1⟩ : ℕ) ≠ n - 3 := fun e => by
    have := σ.injective (Fin.ext (show (σ ⟨1, h1⟩ : ℕ) = σ ⟨0, by omega⟩ by omega))
    simp at this
  have hne1 : (σ ⟨1, h1⟩ : ℕ) ≠ n - 2 := fun e => by
    have := hadj.1 (by omega); omega
  have hne2 : (σ ⟨1, h1⟩ : ℕ) ≠ n - 4 := fun e => by
    have := hadj.2 (by omega); omega
  by_contra htop
  have hle : (σ ⟨1, h1⟩ : ℕ) + 5 ≤ n := by have := (σ ⟨1, h1⟩).isLt; omega
  let v1 : Fin n := ⟨n - 1, by omega⟩
  let v2 : Fin n := ⟨n - 2, by omega⟩
  let v3 : Fin n := ⟨n - 4, by omega⟩
  have hpos (v : Fin n) (hv : σ ⟨1, h1⟩ < v) (hv0 : (v : ℕ) ≠ n - 3) :
      (⟨1, h1⟩ : Fin n) < σ.symm v := by
    have h0' : (σ.symm v : ℕ) ≠ 0 := fun e => by
      have : σ ⟨0, by omega⟩ = v := by
        simpa [show σ.symm v = ⟨0, by omega⟩ from Fin.ext e] using σ.apply_symm_apply v
      have := congrArg Fin.val this; omega
    have h1' : (σ.symm v : ℕ) ≠ 1 := fun e => by
      have : σ ⟨1, h1⟩ = v := by
        simpa [show σ.symm v = ⟨1, h1⟩ from Fin.ext e] using σ.apply_symm_apply v
      exact hv.ne this
    change 1 < (σ.symm v : ℕ); omega
  have hv1 : σ ⟨1, h1⟩ < v1 := by change (σ ⟨1, h1⟩ : ℕ) < n - 1; omega
  have hv2 : σ ⟨1, h1⟩ < v2 := by change (σ ⟨1, h1⟩ : ℕ) < n - 2; omega
  have hv3 : σ ⟨1, h1⟩ < v3 := by change (σ ⟨1, h1⟩ : ℕ) < n - 4; omega
  refine hno (containsFlatPOPBelow_zero_of_three
    (hpos v1 hv1 (by simp [v1]; omega)) (hpos v2 hv2 (by simp [v2]; omega))
    (hpos v3 hv3 (by simp [v3]; omega))
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v2] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v3] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v2, v3] at this; omega)
    (by simpa using hv1) (by simpa using hv2) (by simpa using hv3))

private theorem p1_second_third_of_sub_two {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hgap : IsGapKingPerm σ) (hno : ¬ ContainsFlatPOPBelow σ 0) (h1 : 1 < n)
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) + 2 = n) (hs1 : (σ ⟨1, h1⟩ : ℕ) + 1 ≠ n) :
    (σ ⟨1, h1⟩ : ℕ) + 4 = n ∧ ∃ h2 : 2 < n, (σ ⟨2, h2⟩ : ℕ) + 1 = n := by
  have hadj01 := hgap ⟨0, by omega⟩ ⟨1, h1⟩ rfl
  have h1ne0 : (σ ⟨1, h1⟩ : ℕ) ≠ n - 2 := fun e => by
    have := σ.injective (Fin.ext (show (σ ⟨1, h1⟩ : ℕ) = σ ⟨0, by omega⟩ by omega))
    simp at this
  have h1ne3 : (σ ⟨1, h1⟩ : ℕ) ≠ n - 3 := fun e => by
    have := hadj01.2 (by omega); omega
  have hs1eq : (σ ⟨1, h1⟩ : ℕ) + 4 = n := by
    by_contra hne4
    have hle : (σ ⟨1, h1⟩ : ℕ) + 5 ≤ n := by have := (σ ⟨1, h1⟩).isLt; omega
    let v1 : Fin n := ⟨n - 1, by omega⟩
    let v2 : Fin n := ⟨n - 3, by omega⟩
    let v3 : Fin n := ⟨n - 4, by omega⟩
    have hpos (v : Fin n) (hv : σ ⟨1, h1⟩ < v) (hv0 : (v : ℕ) ≠ n - 2) :
        (⟨1, h1⟩ : Fin n) < σ.symm v := by
      have h0' : (σ.symm v : ℕ) ≠ 0 := fun e => by
        have : σ ⟨0, by omega⟩ = v := by
          simpa [show σ.symm v = ⟨0, by omega⟩ from Fin.ext e] using σ.apply_symm_apply v
        have := congrArg Fin.val this; omega
      have h1' : (σ.symm v : ℕ) ≠ 1 := fun e => by
        have : σ ⟨1, h1⟩ = v := by
          simpa [show σ.symm v = ⟨1, h1⟩ from Fin.ext e] using σ.apply_symm_apply v
        exact hv.ne this
      change 1 < (σ.symm v : ℕ); omega
    have hv1 : σ ⟨1, h1⟩ < v1 := by change (σ ⟨1, h1⟩ : ℕ) < n - 1; omega
    have hv2 : σ ⟨1, h1⟩ < v2 := by change (σ ⟨1, h1⟩ : ℕ) < n - 3; omega
    have hv3 : σ ⟨1, h1⟩ < v3 := by change (σ ⟨1, h1⟩ : ℕ) < n - 4; omega
    refine hno (containsFlatPOPBelow_zero_of_three
      (hpos v1 hv1 (by simp [v1]; omega)) (hpos v2 hv2 (by simp [v2]; omega))
      (hpos v3 hv3 (by simp [v3]; omega))
      (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v2] at this; omega)
      (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v3] at this; omega)
      (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v2, v3] at this; omega)
      (by simpa using hv1) (by simpa using hv2) (by simpa using hv3))
  have h2 : 2 < n := by omega
  refine ⟨hs1eq, h2, ?_⟩
  have hadj12 := hgap ⟨1, h1⟩ ⟨2, h2⟩ rfl
  have h2ne0 : (σ ⟨2, h2⟩ : ℕ) ≠ n - 2 := fun e => by
    have := σ.injective (Fin.ext (show (σ ⟨2, h2⟩ : ℕ) = σ ⟨0, by omega⟩ by omega))
    simp at this
  have h2ne1 : (σ ⟨2, h2⟩ : ℕ) ≠ n - 4 := fun e => by
    have := σ.injective (Fin.ext (show (σ ⟨2, h2⟩ : ℕ) = σ ⟨1, h1⟩ by omega))
    simp at this
  have h2ne3 : (σ ⟨2, h2⟩ : ℕ) ≠ n - 3 := fun e => by
    have := hadj12.1 (by omega); omega
  have h2ne5 : (σ ⟨2, h2⟩ : ℕ) ≠ n - 5 := fun e => by
    have := hadj12.2 (by omega); omega
  by_contra htop
  have hle : (σ ⟨2, h2⟩ : ℕ) + 6 ≤ n := by have := (σ ⟨2, h2⟩).isLt; omega
  let v1 : Fin n := ⟨n - 1, by omega⟩
  let v2 : Fin n := ⟨n - 3, by omega⟩
  let v3 : Fin n := ⟨n - 5, by omega⟩
  have hpos (v : Fin n) (hv : σ ⟨2, h2⟩ < v) (hv0 : (v : ℕ) ≠ n - 2) (hv1' : (v : ℕ) ≠ n - 4) :
      (⟨2, h2⟩ : Fin n) < σ.symm v := by
    have h0' : (σ.symm v : ℕ) ≠ 0 := fun e => by
      have : σ ⟨0, by omega⟩ = v := by
        simpa [show σ.symm v = ⟨0, by omega⟩ from Fin.ext e] using σ.apply_symm_apply v
      have := congrArg Fin.val this; omega
    have h1' : (σ.symm v : ℕ) ≠ 1 := fun e => by
      have : σ ⟨1, h1⟩ = v := by
        simpa [show σ.symm v = ⟨1, h1⟩ from Fin.ext e] using σ.apply_symm_apply v
      have := congrArg Fin.val this; omega
    have h2' : (σ.symm v : ℕ) ≠ 2 := fun e => by
      have : σ ⟨2, h2⟩ = v := by
        simpa [show σ.symm v = ⟨2, h2⟩ from Fin.ext e] using σ.apply_symm_apply v
      exact hv.ne this
    change 2 < (σ.symm v : ℕ); omega
  have hv1 : σ ⟨2, h2⟩ < v1 := by change (σ ⟨2, h2⟩ : ℕ) < n - 1; omega
  have hv2 : σ ⟨2, h2⟩ < v2 := by change (σ ⟨2, h2⟩ : ℕ) < n - 3; omega
  have hv3 : σ ⟨2, h2⟩ < v3 := by change (σ ⟨2, h2⟩ : ℕ) < n - 5; omega
  refine hno (containsFlatPOPBelow_zero_of_three
    (hpos v1 hv1 (by simp [v1]; omega) (by simp [v1]; omega))
    (hpos v2 hv2 (by simp [v2]; omega) (by simp [v2]; omega))
    (hpos v3 hv3 (by simp [v3]; omega) (by simp [v3]; omega))
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v2] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v1, v3] at this; omega)
    (fun e => by have := congrArg (fun x => (σ x : ℕ)) e; simp [v2, v3] at this; omega)
    (by simpa using hv1) (by simpa using hv2) (by simpa using hv3))

/-! #### Unified prefix-suffix statistic lemmas for $P_1$ -/

private theorem rmax_prefix_max {m k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin (m + k)))
    (τ : Equiv.Perm (Fin m)) (lift : Fin m ↪o Fin (m + k))
    (hlast : (σ ⟨k - 1, by omega⟩ : ℕ) + 1 = m + k)
    (hsuf : ∀ i : Fin m, σ ⟨i.val + k, by omega⟩ = lift (τ i)) :
    permRightToLeftMaxCount σ = permRightToLeftMaxCount τ + 1 := by
  classical
  unfold permRightToLeftMaxCount
  let S := Finset.univ.filter fun i : Fin (m + k) => ∀ j : Fin (m + k), i < j → σ j < σ i
  let T := Finset.univ.filter fun i : Fin m => ∀ j : Fin m, i < j → τ j < τ i
  have hmemLast : (⟨k - 1, by omega⟩ : Fin (m + k)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have hne : σ j ≠ σ ⟨k - 1, by omega⟩ := fun e => hj.ne' (σ.injective e)
    have hlt := (σ j).isLt
    change (σ j : ℕ) < (σ ⟨k - 1, by omega⟩ : ℕ)
    have : (σ j : ℕ) ≠ (σ ⟨k - 1, by omega⟩ : ℕ) := fun e => hne (Fin.ext e)
    omega
  rw [show S.card = (S.erase ⟨k - 1, by omega⟩).card + 1 from
    (Finset.card_erase_add_one hmemLast).symm]
  congr 1
  refine Finset.card_bij (fun (i : Fin (m + k)) hi =>
      ⟨i.val - k, by
        have hmem := (Finset.mem_erase.mp hi).2
        have hne := (Finset.mem_erase.mp hi).1
        have hge : k ≤ i.val := by
          by_contra hlt
          push Not at hlt
          have hi' : i < ⟨k - 1, by omega⟩ := by
            change i.val < k - 1
            have : i.val ≠ k - 1 := fun e => hne (Fin.ext e)
            omega
          dsimp only [S] at hmem
          have hσlt := (Finset.mem_filter.mp hmem).2 ⟨k - 1, by omega⟩ hi'
          rw [Fin.lt_def] at hσlt
          have hisLt := (σ i).isLt
          omega
        omega⟩) ?_ ?_ ?_
  · intro i hi
    have hmem := (Finset.mem_erase.mp hi).2
    have hne := (Finset.mem_erase.mp hi).1
    dsimp only [S] at hmem
    have hge : k ≤ i.val := by
      by_contra hlt; push Not at hlt
      have hi' : i < ⟨k - 1, by omega⟩ := by
        change i.val < k - 1
        have : i.val ≠ k - 1 := fun e => hne (Fin.ext e)
        omega
      have hσlt := (Finset.mem_filter.mp hmem).2 ⟨k - 1, by omega⟩ hi'
      rw [Fin.lt_def] at hσlt
      have hisLt := (σ i).isLt
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have hlt : i < ⟨j.val + k, by omega⟩ := by
      change i.val < j.val + k; change i.val - k < j.val at hj; omega
    have hσ := (Finset.mem_filter.mp hmem).2 ⟨j.val + k, by omega⟩ hlt
    have hi_eq : σ i = lift (τ ⟨i.val - k, by omega⟩) := by
      rw [← hsuf ⟨i.val - k, by omega⟩]
      congr 1; apply Fin.ext; simp; omega
    rw [hsuf j, hi_eq] at hσ
    exact lift.lt_iff_lt.mp hσ
  · intro i₁ hi₁ i₂ hi₂ heq
    have hge (i : Fin (m + k)) (hi : i ∈ S.erase ⟨k - 1, by omega⟩) : k ≤ i.val := by
      have hmem := (Finset.mem_erase.mp hi).2
      have hne := (Finset.mem_erase.mp hi).1
      dsimp only [S] at hmem
      by_contra hlt; push Not at hlt
      have hi' : i < ⟨k - 1, by omega⟩ := by
        change i.val < k - 1
        have : i.val ≠ k - 1 := fun e => hne (Fin.ext e)
        omega
      have hσlt := (Finset.mem_filter.mp hmem).2 ⟨k - 1, by omega⟩ hi'
      rw [Fin.lt_def] at hσlt
      have hisLt := (σ i).isLt
      omega
    have h1 := hge i₁ hi₁
    have h2 := hge i₂ hi₂
    have hv := congrArg Fin.val heq
    simp at hv
    exact Fin.ext (by omega)
  · intro j hj
    refine ⟨⟨j.val + k, by omega⟩, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hr
      have hrk : k ≤ r.val := by change j.val + k < r.val at hr; omega
      have hjr : j < ⟨r.val - k, by omega⟩ := by
        change j.val < r.val - k; change j.val + k < r.val at hr; omega
      have hτ := (Finset.mem_filter.mp hj).2 ⟨r.val - k, by omega⟩ hjr
      have hr_eq : σ r = lift (τ ⟨r.val - k, by omega⟩) := by
        rw [← hsuf ⟨r.val - k, by omega⟩]
        congr 1; apply Fin.ext; simp; omega
      rw [hr_eq, hsuf j]
      exact lift.lt_iff_lt.mpr hτ
    · apply Fin.ext; simp

private theorem asc_des_prefix_max {m k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin (m + k)))
    (τ : Equiv.Perm (Fin m)) (lift : Fin m ↪o Fin (m + k))
    (hlast : (σ ⟨k - 1, by omega⟩ : ℕ) + 1 = m + k)
    (hsuf : ∀ i : Fin m, σ ⟨i.val + k, by omega⟩ = lift (τ i)) :
    permAscentCount σ =
      (Finset.univ.filter fun i : Fin (k - 1) =>
        σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩).card + permAscentCount τ ∧
    permDescentCount σ =
      (Finset.univ.filter fun i : Fin (k - 1) =>
        σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩).card +
      (if m = 0 then 0 else 1) + permDescentCount τ := by
  classical
  have splitCard (P : Fin (m + k) → Fin (m + k) → Prop) (Q : Prop)
      (hbdry : (∃ j : Fin (m + k), (j : ℕ) = (k - 1) + 1 ∧ P ⟨k - 1, by omega⟩ j) ↔ Q) :
      (Finset.univ.filter fun i : Fin (m + k) => ∃ j : Fin (m + k), (j : ℕ) = i + 1 ∧ P i j).card =
        (Finset.univ.filter fun i : Fin (k - 1) =>
          P ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩).card +
        (if Q then 1 else 0) +
        (Finset.univ.filter fun i : Fin m => ∃ j : Fin m, (j : ℕ) = i + 1 ∧
          P ⟨i.val + k, by omega⟩ ⟨j.val + k, by omega⟩).card := by
    let F := Finset.univ.filter fun i : Fin (m + k) => ∃ j : Fin (m + k), (j : ℕ) = i + 1 ∧ P i j
    let F1 := F.filter fun i : Fin (m + k) => i.val < k - 1
    let F2 := F.filter fun i : Fin (m + k) => i.val = k - 1
    let F3 := F.filter fun i : Fin (m + k) => k ≤ i.val
    have hdisj12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj123 : Disjoint (F1 ∪ F2) F3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega),
        Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)⟩
    have hunion : F = (F1 ∪ F2) ∪ F3 := by
      ext i; simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi; by_cases h1 : i.val < k - 1
        · exact Or.inl (Or.inl ⟨hi, h1⟩)
        · by_cases h2 : i.val = k - 1
          · exact Or.inl (Or.inr ⟨hi, h2⟩)
          · exact Or.inr ⟨hi, by omega⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    rw [show F.card = F1.card + F2.card + F3.card by
      rw [hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]]
    congr 1
    · congr 1
      · refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k - 1)))
          ?_ ?_ ?_
        · intro i hi
          obtain ⟨hF, hlt⟩ := Finset.mem_filter.mp hi
          obtain ⟨j, hj, hp⟩ := (Finset.mem_filter.mp hF).2
          have hjeq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hj
          rw [hjeq] at hp
          simpa using hp
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi
          refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [F1, F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨⟨i.val + 1, by omega⟩, rfl, (Finset.mem_filter.mp hi).2⟩, i.isLt⟩
      · by_cases h : Q
        · simp only [h, ↓reduceIte]
          have : F2 = {⟨k - 1, by omega⟩} := by
            ext i; simp only [F2, F, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨_, hi⟩; exact Fin.ext hi
            · rintro rfl; exact ⟨hbdry.mpr h, rfl⟩
          rw [this, Finset.card_singleton]
        · simp only [h, ↓reduceIte]
          have : F2 = ∅ := by
            ext i; simp only [F2, F, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hF hi
            have hieq : i = ⟨k - 1, by omega⟩ := Fin.ext hi
            rw [hieq] at hF
            exact h (hbdry.mp hF)
          rw [this, Finset.card_empty]
    · refine Finset.card_bij
        (fun i hi => (⟨i.val - k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin m)) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hF, hge⟩ := Finset.mem_filter.mp hi
        obtain ⟨j, hj, hp⟩ := (Finset.mem_filter.mp hF).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨j.val - k, by omega⟩, by simp; omega, ?_⟩
        convert hp using 1 <;> (apply Fin.ext; simp; omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; simp at hv
        exact Fin.ext (by omega)
      · intro i hi
        obtain ⟨j, hj, hp⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val + k, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [F3, F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨j.val + k, by omega⟩, by simp; omega, hp⟩, by omega⟩
  constructor
  · unfold permAscentCount
    have hbdry : (∃ j : Fin (m + k), (j : ℕ) = (k - 1) + 1 ∧ σ ⟨k - 1,
      by omega⟩ < σ j) ↔ False := by
      simp only [iff_false, not_exists, not_and]
      intro j _ hlt
      rw [Fin.lt_def] at hlt
      have hjlt := (σ j).isLt
      omega
    have hsp := splitCard (fun i j => σ i < σ j) False hbdry
    simp only [↓reduceIte, add_zero] at hsp
    have h1 : (Finset.univ.filter fun i : Fin (m + k) =>
        ∃ j : Fin (m + k), (j : ℕ) = i + 1 ∧ σ i < σ j).card =
        (Finset.univ.filter fun i : Fin (k - 1) =>
          σ ⟨i.val, by omega⟩ < σ ⟨i.val + 1, by omega⟩).card +
        (Finset.univ.filter fun i : Fin m =>
          ∃ j : Fin m, (j : ℕ) = i + 1 ∧
            σ ⟨i.val + k, by omega⟩ < σ ⟨j.val + k, by omega⟩).card := by
      convert hsp
    rw [h1]
    congr 1; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsuf, lift.lt_iff_lt]
  · unfold permDescentCount
    have hdesc (hm : m ≠ 0) : σ ⟨k, by omega⟩ < σ ⟨k - 1, by omega⟩ := by
      have hne : σ ⟨k, by omega⟩ ≠ σ ⟨k - 1, by omega⟩ := fun e => by
        have := congrArg Fin.val (σ.injective e); simp at this; omega
      have hlt := (σ ⟨k, by omega⟩).isLt
      have : (σ ⟨k, by omega⟩ : ℕ) ≠ (σ ⟨k - 1, by omega⟩ : ℕ) := fun e => hne (Fin.ext e)
      rw [Fin.lt_def]; omega
    have hbdry : (∃ j : Fin (m + k), (j : ℕ) = (k - 1) + 1 ∧ σ j < σ ⟨k - 1, by omega⟩) ↔
        m ≠ 0 := by
      constructor
      · rintro ⟨j, hj, _⟩; have := j.isLt; omega
      · intro hm; exact ⟨⟨k, by omega⟩, by simp; omega, hdesc hm⟩
    have hsp := splitCard (fun i j => σ j < σ i) (m ≠ 0) hbdry
    have hite : (if m ≠ 0 then 1 else 0) = (if m = 0 then 0 else 1) := by
      by_cases hm : m = 0 <;> simp [hm]
    have h1 : (Finset.univ.filter fun i : Fin (m + k) =>
        ∃ j : Fin (m + k), (j : ℕ) = i + 1 ∧ σ j < σ i).card =
        (Finset.univ.filter fun i : Fin (k - 1) =>
          σ ⟨i.val + 1, by omega⟩ < σ ⟨i.val, by omega⟩).card +
        (if m = 0 then 0 else 1) +
        (Finset.univ.filter fun i : Fin m =>
          ∃ j : Fin m, (j : ℕ) = i + 1 ∧
            σ ⟨j.val + k, by omega⟩ < σ ⟨i.val + k, by omega⟩).card := by
      rw [← hite]; convert hsp
    rw [h1]
    congr 1; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsuf, lift.lt_iff_lt]

private theorem noP1_prefix_iff {m k : ℕ} (σ : Equiv.Perm (Fin (m + k)))
    (τ : Equiv.Perm (Fin m)) (lift : Fin m ↪o Fin (m + k))
    (hsuf : ∀ i : Fin m, σ ⟨i.val + k, by omega⟩ = lift (τ i))
    (hpre : ∀ f : Fin 4 ↪o Fin (m + k), (f 0 : ℕ) < k →
      ¬ ∀ r : Fin 4, r ≠ 0 → σ (f 0) < σ (f r)) :
    ¬ ContainsFlatPOPBelow σ 0 ↔ ¬ ContainsFlatPOPBelow τ 0 := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hf0 : k ≤ (f 0 : ℕ) := by
      by_contra hlt; push Not at hlt; exact hpre f hlt hf
    have hfk (r : Fin 4) : k ≤ (f r : ℕ) :=
      le_trans hf0 (f.monotone (Fin.zero_le r))
    refine ⟨OrderEmbedding.ofStrictMono (fun r => ⟨(f r : ℕ) - k, by omega⟩) (fun a b hab => by
      change (f a : ℕ) - k < (f b : ℕ) - k
      have : (f a : ℕ) < (f b : ℕ) := f.strictMono hab
      have := hfk a; omega), fun r hr => ?_⟩
    have hstep (s : Fin 4) : σ (f s) = lift (τ ⟨(f s : ℕ) - k, by omega⟩) := by
      rw [← hsuf ⟨(f s : ℕ) - k, by omega⟩]
      congr 1; apply Fin.ext; simp; have := hfk s; omega
    have hlt := hf r hr
    rw [hstep 0, hstep r] at hlt
    exact lift.lt_iff_lt.mp hlt
  · rintro ⟨f, hf⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun r => ⟨(f r : ℕ) + k, by omega⟩) (fun a b hab => by
      change (f a : ℕ) + k < (f b : ℕ) + k
      have : (f a : ℕ) < (f b : ℕ) := f.strictMono hab; omega), fun r hr => ?_⟩
    change σ ⟨(f 0 : ℕ) + k, by omega⟩ < σ ⟨(f r : ℕ) + k, by omega⟩
    rw [hsuf (f 0), hsuf (f r)]
    exact lift.lt_iff_lt.mpr (hf r hr)

/-! #### The four prefix-prepending maps for $P_1$ -/

private def liftId (m k : ℕ) : Fin m ↪o Fin (m + k) :=
  OrderEmbedding.ofStrictMono (fun x => ⟨x.val, by omega⟩) (fun _ _ h => h)

@[simp] private theorem liftId_val (m k : ℕ) (x : Fin m) : (liftId m k x : ℕ) = x.val := rfl

private def liftGap (m k : ℕ) (_hm : 1 ≤ m) (hk : 2 ≤ k) : Fin m ↪o Fin (m + k) :=
  OrderEmbedding.ofStrictMono
    (fun x => ⟨if x.val + 1 = m then m else x.val, by split_ifs <;> omega⟩)
    (fun a b hab => by
      change (if a.val + 1 = m then m else a.val) < (if b.val + 1 = m then m else b.val)
      have ha := a.isLt; have hb := b.isLt; change a.val < b.val at hab
      split_ifs <;> omega)

@[simp] private theorem liftGap_val (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) (x : Fin m) :
    (liftGap m k hm hk x : ℕ) = if x.val + 1 = m then m else x.val := rfl

private noncomputable def prepend1 {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun i => if h : i.val = 0 then ⟨m, by omega⟩
      else liftId m 1 (τ ⟨i.val - 1, by omega⟩))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hv := congrArg Fin.val hij; simp at hv
        have := (τ ⟨j.val - 1, by omega⟩).isLt; omega
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hv := congrArg Fin.val hij; simp at hv
        have := (τ ⟨i.val - 1, by omega⟩).isLt; omega
      · simp only [hi, hj, ↓reduceDIte] at hij
        have := τ.injective ((liftId m 1).injective hij)
        have hv := congrArg Fin.val this; simp at hv
        exact Fin.ext (by omega))

private noncomputable def prepend2Adj {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun i => if h0 : i.val = 0 then ⟨m, by omega⟩
      else if h1 : i.val = 1 then ⟨m + 1, by omega⟩
      else liftId m 2 (τ ⟨i.val - 2, by omega⟩))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · by_cases hj1 : j.val = 1 <;>
          simp only [hi0, hj0, hj1, ↓reduceDIte] at hij
        · have hv := congrArg Fin.val hij; simp at hv
        · have hv := congrArg Fin.val hij; simp at hv
          have := (τ ⟨j.val - 2, by omega⟩).isLt; omega
      · by_cases hi1 : i.val = 1 <;>
          simp only [hi0, hj0, hi1, ↓reduceDIte] at hij
        · have hv := congrArg Fin.val hij; simp at hv
        · have hv := congrArg Fin.val hij; simp at hv
          have := (τ ⟨i.val - 2, by omega⟩).isLt; omega
      · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · simp only [hj0, hi1, hj1, ↓reduceDIte] at hij
          have hv := congrArg Fin.val hij; simp at hv
          have := (τ ⟨j.val - 2, by omega⟩).isLt; omega
        · simp only [hi0, hi1, hj1, ↓reduceDIte] at hij
          have hv := congrArg Fin.val hij; simp at hv
          have := (τ ⟨i.val - 2, by omega⟩).isLt; omega
        · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hij
          have := τ.injective ((liftId m 2).injective hij)
          have hv := congrArg Fin.val this; simp at hv
          exact Fin.ext (by omega))

private noncomputable def prepend2Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun i => if h0 : i.val = 0 then ⟨m - 1, by omega⟩
      else if h1 : i.val = 1 then ⟨m + 1, by omega⟩
      else liftGap m 2 hm (by omega) (τ ⟨i.val - 2, by omega⟩))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hne_m1 (x : Fin m) : (liftGap m 2 hm (by omega) x : ℕ) ≠ m - 1 := by
        rw [liftGap_val]; have := x.isLt; split_ifs <;> omega
      have hne_mp1 (x : Fin m) : (liftGap m 2 hm (by omega) x : ℕ) ≠ m + 1 := by
        rw [liftGap_val]; have := x.isLt; split_ifs <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · by_cases hj1 : j.val = 1 <;> simp only [hi0, hj0, hj1, ↓reduceDIte] at hij
        · have hv := congrArg Fin.val hij; simp at hv
        · exact absurd (congrArg Fin.val hij).symm (hne_m1 _)
      · by_cases hi1 : i.val = 1 <;> simp only [hi0, hj0, hi1, ↓reduceDIte] at hij
        · have hv := congrArg Fin.val hij; simp at hv; omega
        · exact absurd (congrArg Fin.val hij) (hne_m1 _)
      · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · simp only [hj0, hi1, hj1, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij).symm (hne_mp1 _)
        · simp only [hi0, hi1, hj1, ↓reduceDIte] at hij
          exact absurd (congrArg Fin.val hij) (hne_mp1 _)
        · simp only [hi0, hj0, hi1, hj1, ↓reduceDIte] at hij
          have := τ.injective ((liftGap m 2 hm (by omega)).injective hij)
          have hv := congrArg Fin.val this; simp at hv
          exact Fin.ext (by omega))

private noncomputable def prepend3Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 3)) :=
  Equiv.ofBijective
    (fun i => if h0 : i.val = 0 then ⟨m + 1, by omega⟩
      else if h1 : i.val = 1 then ⟨m - 1, by omega⟩
      else if h2 : i.val = 2 then ⟨m + 2, by omega⟩
      else liftGap m 3 hm (by omega) (τ ⟨i.val - 3, by omega⟩))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hne (x : Fin m) :
          (liftGap m 3 hm (by omega) x : ℕ) ≠ m + 1 ∧
          (liftGap m 3 hm (by omega) x : ℕ) ≠ m - 1 ∧
          (liftGap m 3 hm (by omega) x : ℕ) ≠ m + 2 := by
        rw [liftGap_val]; have := x.isLt; split_ifs <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · by_cases hj1 : j.val = 1
        · simp only [hi0, hj1, ↓reduceDIte] at hij
          have hv := congrArg Fin.val hij; simp at hv; omega
        · by_cases hj2 : j.val = 2 <;> simp only [hi0, hj0, hj1, hj2, ↓reduceDIte] at hij
          · have hv := congrArg Fin.val hij; simp at hv
          · exact absurd (congrArg Fin.val hij).symm (hne _).1
      · by_cases hi1 : i.val = 1
        · simp only [hj0, hi1, ↓reduceDIte] at hij
          have hv := congrArg Fin.val hij; simp at hv
        · by_cases hi2 : i.val = 2 <;> simp only [hi0, hj0, hi1, hi2, ↓reduceDIte] at hij
          · have hv := congrArg Fin.val hij; simp at hv
          · exact absurd (congrArg Fin.val hij) (hne _).1
      · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · by_cases hj2 : j.val = 2 <;> simp only [hj0, hi1, hj1, hj2, ↓reduceDIte] at hij
          · have hv := congrArg Fin.val hij; simp at hv; omega
          · exact absurd (congrArg Fin.val hij).symm (hne _).2.1
        · by_cases hi2 : i.val = 2 <;> simp only [hi0, hi1, hj1, hi2, ↓reduceDIte] at hij
          · have hv := congrArg Fin.val hij; simp at hv; omega
          · exact absurd (congrArg Fin.val hij) (hne _).2.1
        · by_cases hi2 : i.val = 2 <;> by_cases hj2 : j.val = 2
          · exact Fin.ext (by omega)
          · simp only [hj0, hj1, hi2, hj2, ↓reduceDIte] at hij
            exact absurd (congrArg Fin.val hij).symm (hne _).2.2
          · simp only [hi0, hi1, hi2, hj2, ↓reduceDIte] at hij
            exact absurd (congrArg Fin.val hij) (hne _).2.2
          · simp only [hi0, hj0, hi1, hj1, hi2, hj2, ↓reduceDIte] at hij
            have := τ.injective ((liftGap m 3 hm (by omega)).injective hij)
            have hv := congrArg Fin.val this; simp at hv
            exact Fin.ext (by omega))

private theorem prepend1_val {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    (prepend1 τ i : ℕ) = if h : i.val = 0 then m else (τ ⟨i.val - 1, by omega⟩ : ℕ) := by
  simp only [prepend1, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem prepend2Adj_val {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : Fin (m + 2)) :
    (prepend2Adj τ i : ℕ) =
      if h0 : i.val = 0 then m else if h1 : i.val = 1 then m + 1
      else (τ ⟨i.val - 2, by omega⟩ : ℕ) := by
  simp only [prepend2Adj, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem prepend2Gap_val {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) (i : Fin (m + 2)) :
    (prepend2Gap hm τ i : ℕ) =
      if h0 : i.val = 0 then m - 1 else if h1 : i.val = 1 then m + 1
      else (liftGap m 2 hm (by omega) (τ ⟨i.val - 2, by omega⟩) : ℕ) := by
  simp only [prepend2Gap, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem prepend3Gap_val {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) (i : Fin (m + 3)) :
    (prepend3Gap hm τ i : ℕ) =
      if h0 : i.val = 0 then m + 1 else if h1 : i.val = 1 then m - 1
      else if h2 : i.val = 2 then m + 2
      else (liftGap m 3 hm (by omega) (τ ⟨i.val - 3, by omega⟩) : ℕ) := by
  simp only [prepend3Gap, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem prepend1_injective {m : ℕ} : Function.Injective (prepend1 (m := m)) := by
  intro τ₁ τ₂ h
  apply Equiv.ext; intro i
  have := congrFun (congrArg DFunLike.coe h) ⟨i.val + 1, by omega⟩
  simp only [prepend1, Equiv.ofBijective_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte, Nat.add_sub_cancel] at this
  exact (liftId m 1).injective this

private theorem prepend2Adj_injective {m : ℕ} : Function.Injective (prepend2Adj (m := m)) := by
  intro τ₁ τ₂ h
  apply Equiv.ext; intro i
  have := congrFun (congrArg DFunLike.coe h) ⟨i.val + 2, by omega⟩
  simp only [prepend2Adj, Equiv.ofBijective_apply] at this
  have h0 : i.val + 2 ≠ 0 := by omega
  have h1 : i.val + 2 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel] at this
  exact (liftId m 2).injective this

private theorem prepend2Gap_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (prepend2Gap (m := m) hm) := by
  intro τ₁ τ₂ h
  apply Equiv.ext; intro i
  have := congrFun (congrArg DFunLike.coe h) ⟨i.val + 2, by omega⟩
  simp only [prepend2Gap, Equiv.ofBijective_apply] at this
  have h0 : i.val + 2 ≠ 0 := by omega
  have h1 : i.val + 2 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel] at this
  exact (liftGap m 2 hm (by omega)).injective this

private theorem prepend3Gap_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (prepend3Gap (m := m) hm) := by
  intro τ₁ τ₂ h
  apply Equiv.ext; intro i
  have := congrFun (congrArg DFunLike.coe h) ⟨i.val + 3, by omega⟩
  simp only [prepend3Gap, Equiv.ofBijective_apply] at this
  have h0 : i.val + 3 ≠ 0 := by omega
  have h1 : i.val + 3 ≠ 1 := by omega
  have h2 : i.val + 3 ≠ 2 := by omega
  simp only [h0, h1, h2, ↓reduceDIte, Nat.add_sub_cancel] at this
  exact (liftGap m 3 hm (by omega)).injective this

/-! #### Power series definitions for $P_1$ -/

private noncomputable def wP1 {n : ℕ} (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 ^ permAscentCount σ * MvPolynomial.X 1 ^ permDescentCount σ *
    MvPolynomial.X 3 ^ permRightToLeftMaxCount σ

open Classical in
private noncomputable def p1F : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0), wP1 σ

open Classical in
private noncomputable def p1Fnt : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun n =>
    if h : n = 0 then 0
    else ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ n), wP1 σ

open Classical in
private noncomputable def p1G : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0), wP1 σ

open Classical in
private noncomputable def p1Gnt : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun n =>
    if h : n = 0 then 0
    else ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) =>
          IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ n), wP1 σ

/-! #### Properties of the four prepending maps on weights and constraints -/

private theorem wP1_prepend1 {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    wP1 (prepend1 τ) = MvPolynomial.X 1 * MvPolynomial.X 3 * wP1 τ := by
  have hlast : (prepend1 τ ⟨0, by omega⟩ : ℕ) + 1 = m + 1 := by
    rw [prepend1_val]; rfl
  have hsuf : ∀ i : Fin m, prepend1 τ ⟨i.val + 1, by omega⟩ = liftId m 1 (τ i) := fun i => by
    apply Fin.ext
    rw [prepend1_val, liftId_val]
    have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)).val ≠ 0 := by simp
    simp 
  have hrm := rmax_prefix_max (by omega) (prepend1 τ) τ (liftId m 1) hlast hsuf
  obtain ⟨hasc, hdes⟩ := asc_des_prefix_max (by omega) (prepend1 τ) τ (liftId m 1) hlast hsuf
  have h0 : ∀ (P : Fin (1 - 1) → Prop) [DecidablePred P], (Finset.univ.filter P).card = 0 :=
    fun P _ => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i; exact Fin.elim0 i
  simp only [h0, zero_add, show m ≠ 0 by omega, ↓reduceIte] at hasc hdes
  simp only [wP1, hasc, hdes, hrm, pow_succ]
  ring

private theorem wP1_prepend2Adj {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    wP1 (prepend2Adj τ) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 * wP1 τ := by
  have hsuf : ∀ i : Fin m, prepend2Adj τ ⟨i.val + 2, by omega⟩ = liftId m 2 (τ i) := fun i => by
    simp [prepend2Adj]
  have hlast : (prepend2Adj τ ⟨1, by omega⟩ : ℕ) + 1 = m + 2 := by simp [prepend2Adj]
  have hrm := rmax_prefix_max (by omega) (prepend2Adj τ) τ (liftId m 2) hlast hsuf
  obtain ⟨hasc, hdes⟩ := asc_des_prefix_max (by omega) (prepend2Adj τ) τ (liftId m 2) hlast hsuf
  have h1 : (Finset.univ.filter fun i : Fin 1 =>
      prepend2Adj τ ⟨i.val, by omega⟩ < prepend2Adj τ ⟨i.val + 1, by omega⟩).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨0, ?_⟩
    ext i; fin_cases i; simp [prepend2Adj]
  have h2 : (Finset.univ.filter fun i : Fin 1 =>
      prepend2Adj τ ⟨i.val + 1, by omega⟩ < prepend2Adj τ ⟨i.val, by omega⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i; simp [prepend2Adj]
  simp only [h1, h2, show m ≠ 0 by omega, ↓reduceIte, zero_add] at hasc hdes
  simp only [wP1, hasc, hdes, hrm, pow_add, pow_one]
  ring

private theorem wP1_prepend2Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    wP1 (prepend2Gap hm τ) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 * wP1 τ := by
  have hsuf : ∀ i : Fin m,
      prepend2Gap hm τ ⟨i.val + 2, by omega⟩ = liftGap m 2 hm (by omega) (τ i) := fun i => by
    simp [prepend2Gap]
  have hlast : (prepend2Gap hm τ ⟨1, by omega⟩ : ℕ) + 1 = m + 2 := by simp [prepend2Gap]
  have hrm := rmax_prefix_max (by omega) (prepend2Gap hm τ) τ (liftGap m 2 hm (by omega)) hlast hsuf
  obtain ⟨hasc, hdes⟩ :=
    asc_des_prefix_max (by omega) (prepend2Gap hm τ) τ (liftGap m 2 hm (by omega)) hlast hsuf
  have h1 : (Finset.univ.filter fun i : Fin 1 =>
      prepend2Gap hm τ ⟨i.val, by omega⟩ < prepend2Gap hm τ ⟨i.val + 1, by omega⟩).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨0, ?_⟩
    ext i; fin_cases i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.lt_def, prepend2Gap, Equiv.ofBijective_apply,
      ↓reduceDIte, zero_add, one_ne_zero]
    omega
  have h2 : (Finset.univ.filter fun i : Fin 1 =>
      prepend2Gap hm τ ⟨i.val + 1, by omega⟩ < prepend2Gap hm τ ⟨i.val, by omega⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i; simp only [Fin.lt_def, prepend2Gap, Equiv.ofBijective_apply,
      zero_add, one_ne_zero, ↓reduceDIte]
    omega
  simp only [h1, h2, show m ≠ 0 by omega, ↓reduceIte, zero_add] at hasc hdes
  simp only [wP1, hasc, hdes, hrm, pow_add, pow_one]
  ring

private theorem wP1_prepend3Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    wP1 (prepend3Gap hm τ) =
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 * wP1 τ := by
  have hsuf : ∀ i : Fin m,
      prepend3Gap hm τ ⟨i.val + 3, by omega⟩ = liftGap m 3 hm (by omega) (τ i) := fun i => by
    simp [prepend3Gap]
  have hlast : (prepend3Gap hm τ ⟨2, by omega⟩ : ℕ) + 1 = m + 3 := by simp [prepend3Gap]
  have hrm := rmax_prefix_max (by omega) (prepend3Gap hm τ) τ (liftGap m 3 hm (by omega)) hlast hsuf
  obtain ⟨hasc, hdes⟩ :=
    asc_des_prefix_max (by omega) (prepend3Gap hm τ) τ (liftGap m 3 hm (by omega)) hlast hsuf
  have hv0 : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
  have hv1 : (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) = m - 1 := by rw [prepend3Gap_val]; rfl
  have hv2 : (prepend3Gap hm τ ⟨2, by omega⟩ : ℕ) = m + 2 := by rw [prepend3Gap_val]; rfl
  have h1 : (Finset.univ.filter fun i : Fin 2 =>
      prepend3Gap hm τ ⟨i.val, by omega⟩ < prepend3Gap hm τ ⟨i.val + 1, by omega⟩).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨1, ?_⟩
    ext i; fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def]
      constructor
      · intro hlt; exfalso
        have hlt' : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) < (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) :=
          hlt
        rw [hv0, hv1] at hlt'; omega
      · intro h; exact absurd h (by decide)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def]
      constructor
      · intro _; decide
      · intro _
        have hlt : (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) < (prepend3Gap hm τ ⟨2, by omega⟩ : ℕ) := by
          rw [hv1, hv2]; omega
        exact hlt
  have h2 : (Finset.univ.filter fun i : Fin 2 =>
      prepend3Gap hm τ ⟨i.val + 1, by omega⟩ < prepend3Gap hm τ ⟨i.val, by omega⟩).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨0, ?_⟩
    ext i; fin_cases i
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def]
      constructor
      · intro _; decide
      · intro _
        have hlt : (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) < (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) := by
          rw [hv0, hv1]; omega
        exact hlt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def]
      constructor
      · intro hlt; exfalso
        have hlt' : (prepend3Gap hm τ ⟨2, by omega⟩ : ℕ) < (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) :=
          hlt
        rw [hv1, hv2] at hlt'; omega
      · intro h; exact absurd h (by decide)
  simp only [h1, h2, show m ≠ 0 by omega, ↓reduceIte] at hasc hdes
  simp only [wP1, hasc, hdes, hrm, pow_add, pow_one]
  ring

private theorem noP1_prepend1 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ¬ ContainsFlatPOPBelow (prepend1 τ) 0 ↔ ¬ ContainsFlatPOPBelow τ 0 := by
  refine noP1_prefix_iff (prepend1 τ) τ (liftId m 1) (fun i => by simp [prepend1]) ?_
  intro f hf0 hgt
  have h0 : f 0 = ⟨0, by omega⟩ := Fin.ext (by change (f 0 : ℕ) = 0; omega)
  have hlt := hgt 1 (by decide)
  have hv0 : (prepend1 τ ⟨0, by omega⟩ : ℕ) = m := by rw [prepend1_val]; rfl
  rw [h0, Fin.lt_def, hv0] at hlt
  have h1lt := (prepend1 τ (f 1)).isLt
  omega

private theorem noP1_prepend2Adj {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ¬ ContainsFlatPOPBelow (prepend2Adj τ) 0 ↔ ¬ ContainsFlatPOPBelow τ 0 := by
  refine noP1_prefix_iff (prepend2Adj τ) τ (liftId m 2) (fun i => by simp [prepend2Adj]) ?_
  intro f hf0 hgt
  have h1 := hgt 1 (by decide); have h2 := hgt 2 (by decide); have h3 := hgt 3 (by decide)
  have hv1 := (prepend2Adj τ (f 1)).isLt; have hv2 := (prepend2Adj τ (f 2)).isLt
  have hv3 := (prepend2Adj τ (f 3)).isLt
  have hne12 : (prepend2Adj τ (f 1) : ℕ) ≠ prepend2Adj τ (f 2) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 2)).ne ((prepend2Adj τ).injective (Fin.ext e))
  have hne13 : (prepend2Adj τ (f 1) : ℕ) ≠ prepend2Adj τ (f 3) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 3)).ne ((prepend2Adj τ).injective (Fin.ext e))
  have hne23 : (prepend2Adj τ (f 2) : ℕ) ≠ prepend2Adj τ (f 3) := fun e =>
    (f.strictMono (by decide : (2 : Fin 4) < 3)).ne ((prepend2Adj τ).injective (Fin.ext e))
  have hv0' : (prepend2Adj τ ⟨0, by omega⟩ : ℕ) = m := by rw [prepend2Adj_val]; rfl
  have hv1' : (prepend2Adj τ ⟨1, by omega⟩ : ℕ) = m + 1 := by rw [prepend2Adj_val]; rfl
  rcases (show (f 0 : ℕ) = 0 ∨ (f 0 : ℕ) = 1 by omega) with h0 | h0
  · have : f 0 = ⟨0, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv0'] at h1 h2 h3
    omega
  · have : f 0 = ⟨1, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv1'] at h1
    omega

private theorem noP1_prepend2Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    ¬ ContainsFlatPOPBelow (prepend2Gap hm τ) 0 ↔ ¬ ContainsFlatPOPBelow τ 0 := by
  refine noP1_prefix_iff (prepend2Gap hm τ) τ (liftGap m 2 hm (by omega))
    (fun i => by simp [prepend2Gap]) ?_
  intro f hf0 hgt
  have h1 := hgt 1 (by decide); have h2 := hgt 2 (by decide); have h3 := hgt 3 (by decide)
  have hv1 := (prepend2Gap hm τ (f 1)).isLt; have hv2 := (prepend2Gap hm τ (f 2)).isLt
  have hv3 := (prepend2Gap hm τ (f 3)).isLt
  have hne12 : (prepend2Gap hm τ (f 1) : ℕ) ≠ prepend2Gap hm τ (f 2) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 2)).ne ((prepend2Gap hm τ).injective (Fin.ext e))
  have hne13 : (prepend2Gap hm τ (f 1) : ℕ) ≠ prepend2Gap hm τ (f 3) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 3)).ne ((prepend2Gap hm τ).injective (Fin.ext e))
  have hne23 : (prepend2Gap hm τ (f 2) : ℕ) ≠ prepend2Gap hm τ (f 3) := fun e =>
    (f.strictMono (by decide : (2 : Fin 4) < 3)).ne ((prepend2Gap hm τ).injective (Fin.ext e))
  have hv0' : (prepend2Gap hm τ ⟨0, by omega⟩ : ℕ) = m - 1 := by rw [prepend2Gap_val]; rfl
  have hv1' : (prepend2Gap hm τ ⟨1, by omega⟩ : ℕ) = m + 1 := by rw [prepend2Gap_val]; rfl
  rcases (show (f 0 : ℕ) = 0 ∨ (f 0 : ℕ) = 1 by omega) with h0 | h0
  · have : f 0 = ⟨0, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv0'] at h1 h2 h3
    omega
  · have : f 0 = ⟨1, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv1'] at h1
    omega

private theorem noP1_prepend3Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    ¬ ContainsFlatPOPBelow (prepend3Gap hm τ) 0 ↔ ¬ ContainsFlatPOPBelow τ 0 := by
  refine noP1_prefix_iff (prepend3Gap hm τ) τ (liftGap m 3 hm (by omega))
    (fun i => by simp [prepend3Gap]) ?_
  intro f hf0 hgt
  have h1 := hgt 1 (by decide); have h2 := hgt 2 (by decide); have h3 := hgt 3 (by decide)
  have hv1 := (prepend3Gap hm τ (f 1)).isLt; have hv2 := (prepend3Gap hm τ (f 2)).isLt
  have hv3 := (prepend3Gap hm τ (f 3)).isLt
  have hne12 : (prepend3Gap hm τ (f 1) : ℕ) ≠ prepend3Gap hm τ (f 2) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 2)).ne ((prepend3Gap hm τ).injective (Fin.ext e))
  have hne13 : (prepend3Gap hm τ (f 1) : ℕ) ≠ prepend3Gap hm τ (f 3) := fun e =>
    (f.strictMono (by decide : (1 : Fin 4) < 3)).ne ((prepend3Gap hm τ).injective (Fin.ext e))
  have hne23 : (prepend3Gap hm τ (f 2) : ℕ) ≠ prepend3Gap hm τ (f 3) := fun e =>
    (f.strictMono (by decide : (2 : Fin 4) < 3)).ne ((prepend3Gap hm τ).injective (Fin.ext e))
  have hcases : (f 0 : ℕ) = 0 ∨ (f 0 : ℕ) = 1 ∨ (f 0 : ℕ) = 2 := by omega
  have hv0' : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
  have hv1' : (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) = m - 1 := by rw [prepend3Gap_val]; rfl
  have hv2' : (prepend3Gap hm τ ⟨2, by omega⟩ : ℕ) = m + 2 := by rw [prepend3Gap_val]; rfl
  rcases hcases with h0 | h0 | h0
  · have : f 0 = ⟨0, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv0'] at h1 h2 h3
    omega
  · have hf0eq : f 0 = ⟨1, by omega⟩ := Fin.ext h0
    rw [hf0eq, Fin.lt_def, hv1'] at h1 h2 h3
    have hnot (r : Fin 4) (hr : 0 < r) : (prepend3Gap hm τ (f r) : ℕ) ≠ m + 1 := fun e => by
      have hfr : f r = ⟨0, by omega⟩ := (prepend3Gap hm τ).injective (Fin.ext (by rw [e, hv0']))
      have hlt := f.strictMono hr
      rw [hf0eq, hfr] at hlt
      simp  at hlt
    have hn1 := hnot 1 (by decide)
    have hn2 := hnot 2 (by decide)
    have hn3 := hnot 3 (by decide)
    omega
  · have : f 0 = ⟨2, by omega⟩ := Fin.ext h0
    rw [this, Fin.lt_def, hv2'] at h1
    omega

/-! #### King / gap-king preservation for the four prepending maps -/

private theorem isKingPerm_prepend1 {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    IsKingPerm (prepend1 τ) ↔ IsKingPerm τ ∧ (τ ⟨0, by omega⟩ : ℕ) + 1 ≠ m := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun e => ?_⟩
    · have := h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp; omega)
      simpa [prepend1] using this
    · have := (h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).2
      simp only [prepend1, Equiv.ofBijective_apply, ↓reduceDIte, 
        one_ne_zero, Nat.sub_self, liftId_val] at this
      exact this e
  · rintro ⟨hτ, h0⟩ i j hij
    by_cases hi : i.val = 0
    · have hj : j.val = 1 := by omega
      have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
      have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj
      rw [hieq, hjeq]
      simp only [prepend1, Equiv.ofBijective_apply, ↓reduceDIte, 
        one_ne_zero, Nat.sub_self, liftId_val]
      exact ⟨by have := (τ ⟨0, by omega⟩).isLt; omega, h0⟩
    · have hj : j.val ≠ 0 := by omega
      have hsub := hτ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega)
      simp only [prepend1, Equiv.ofBijective_apply, hi, hj, ↓reduceDIte, liftId_val]
      exact hsub

private theorem isGapKingPerm_prepend1 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    IsGapKingPerm (prepend1 τ) ↔ IsKingPerm τ := by
  constructor
  · intro h i j hij
    have := h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp; omega)
    simp only [prepend1, Equiv.ofBijective_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, liftId_val] at this
    have hi := (τ i).isLt; have hj := (τ j).isLt
    exact ⟨fun e => by have := this.1 e; omega, fun e => by have := this.2 e; omega⟩
  · intro hτ i j hij
    by_cases hi : i.val = 0
    · have hj : j.val = 1 := by omega
      have h1 : (prepend1 τ i : ℕ) = m := by rw [prepend1_val, dite_eq_left_of_eq_true (eq_true hi)]
      have h2 : (prepend1 τ j : ℕ) = (τ ⟨0, by omega⟩ : ℕ) := by
        rw [prepend1_val, dite_eq_right_of_eq_false (eq_false (by omega))]; congr 2
        apply Fin.ext; simp; omega
      rw [h1, h2]
      exact ⟨fun e => by have := (τ ⟨0, by omega⟩).isLt; omega, fun _ => rfl⟩
    · have hj : j.val ≠ 0 := by omega
      have hsub := hτ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega)
      simp only [prepend1, Equiv.ofBijective_apply, hi, hj, ↓reduceDIte, liftId_val]
      exact ⟨fun e => absurd e hsub.1, fun e => absurd e hsub.2⟩

private theorem isGapKingPerm_prepend2Adj {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    IsGapKingPerm (prepend2Adj τ) ↔ IsKingPerm τ := by
  constructor
  · intro h i j hij
    have := h ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ (by simp; omega)
    have h0i : i.val + 2 ≠ 0 := by omega
    have h1i : i.val + 2 ≠ 1 := by omega
    have h0j : j.val + 2 ≠ 0 := by omega
    have h1j : j.val + 2 ≠ 1 := by omega
    simp only [prepend2Adj, Equiv.ofBijective_apply, h0i, h1i, h0j, h1j, ↓reduceDIte,
      Nat.add_sub_cancel, liftId_val] at this
    have hi := (τ i).isLt; have hj := (τ j).isLt
    exact ⟨fun e => by have := this.1 e; omega, fun e => by have := this.2 e; omega⟩
  · intro hτ i j hij
    by_cases hi0 : i.val = 0
    · have hj1 : j.val = 1 := by omega
      rw [prepend2Adj_val, prepend2Adj_val, dite_eq_left_of_eq_true (eq_true hi0),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hj1)]
      exact ⟨fun _ => rfl, fun e => by omega⟩
    · by_cases hi1 : i.val = 1
      · have hj2 : j.val = 2 := by omega
        rw [prepend2Adj_val, prepend2Adj_val, dite_eq_right_of_eq_false (eq_false hi0),
          dite_eq_left_of_eq_true (eq_true hi1),
          dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega))]
        have := (τ ⟨j.val - 2, by omega⟩).isLt
        exact ⟨fun e => by omega, fun e => by omega⟩
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hsub := hτ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ (by simp; omega)
        simp only [prepend2Adj, Equiv.ofBijective_apply, hi0, hi1, hj0, hj1, ↓reduceDIte,
          liftId_val]
        exact ⟨fun e => absurd e hsub.1, fun e => absurd e hsub.2⟩

private theorem liftGap_adj_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (a b : Fin m) :
    ((liftGap m k hm hk a : ℕ) + 1 = liftGap m k hm hk b → False) ↔
      ((a : ℕ) + 1 = b → (b : ℕ) + 1 = m) := by
  simp only [liftGap_val]
  have ha := a.isLt; have hb := b.isLt
  split_ifs <;> constructor <;> intro h h' <;> (try exact absurd h' h) <;> (try have := h h') <;>
    omega

private theorem isKingPerm_prepend2Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    IsKingPerm (prepend2Gap hm τ) ↔ IsGapKingPerm τ ∧ (τ ⟨0, by omega⟩ : ℕ) + 1 ≠ m := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun e => ?_⟩
    · have := h ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ (by simp; omega)
      have h0i : i.val + 2 ≠ 0 := by omega
      have h1i : i.val + 2 ≠ 1 := by omega
      have h0j : j.val + 2 ≠ 0 := by omega
      have h1j : j.val + 2 ≠ 1 := by omega
      simp only [prepend2Gap, Equiv.ofBijective_apply, h0i, h1i, h0j, h1j, ↓reduceDIte,
        Nat.add_sub_cancel] at this
      exact ⟨(liftGap_adj_iff hm (by omega) (τ i) (τ j)).mp this.1,
        (liftGap_adj_iff hm (by omega) (τ j) (τ i)).mp this.2⟩
    · have := (h ⟨1, by omega⟩ ⟨2, by omega⟩ rfl).2
      simp only [prepend2Gap, Equiv.ofBijective_apply, one_ne_zero, ↓reduceDIte,
        OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.sub_self, liftGap_val] at this
      simp only [e, ↓reduceIte] at this
      exact this rfl
  · rintro ⟨hτ, h0⟩ i j hij
    by_cases hi0 : i.val = 0
    · have hj1 : j.val = 1 := by omega
      simp only [prepend2Gap, Equiv.ofBijective_apply, hi0, hj1, ↓reduceDIte, one_ne_zero]
      dsimp; omega
    · by_cases hi1 : i.val = 1
      · have hj2 : j.val = 2 := by omega
        have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        simp only [prepend2Gap, Equiv.ofBijective_apply, hi1, hj0, hj1, ↓reduceDIte,
          liftGap_val]
        have hjeq : (⟨j.val - 2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        rw [hjeq]
        have := (τ ⟨0, by omega⟩).isLt
        dsimp; split_ifs <;> omega
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hsub := hτ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ (by simp; omega)
        simp only [prepend2Gap, Equiv.ofBijective_apply, hi0, hi1, hj0, hj1, ↓reduceDIte]
        exact ⟨(liftGap_adj_iff hm (by omega) _ _).mpr hsub.1,
          (liftGap_adj_iff hm (by omega) _ _).mpr hsub.2⟩

private theorem isGapKingPerm_prepend2Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    IsGapKingPerm (prepend2Gap hm τ) ↔ IsGapKingPerm τ := by
  constructor
  · intro h i j hij
    have := h ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ (by simp; omega)
    have h0i : i.val + 2 ≠ 0 := by omega
    have h1i : i.val + 2 ≠ 1 := by omega
    have h0j : j.val + 2 ≠ 0 := by omega
    have h1j : j.val + 2 ≠ 1 := by omega
    simp only [prepend2Gap, Equiv.ofBijective_apply, h0i, h1i, h0j, h1j, ↓reduceDIte,
      Nat.add_sub_cancel] at this
    have hlt1 : (liftGap m 2 hm (by omega) (τ i) : ℕ) + 1 ≠ m + 2 := by
      simp only [liftGap_val]; have := (τ i).isLt; split_ifs <;> omega
    have hlt2 : (liftGap m 2 hm (by omega) (τ j) : ℕ) + 1 ≠ m + 2 := by
      simp only [liftGap_val]; have := (τ j).isLt; split_ifs <;> omega
    exact ⟨(liftGap_adj_iff hm (by omega) (τ i) (τ j)).mp (fun e => hlt2 (this.1 e)),
      (liftGap_adj_iff hm (by omega) (τ j) (τ i)).mp (fun e => hlt1 (this.2 e))⟩
  · intro hτ i j hij
    by_cases hi0 : i.val = 0
    · have hj1 : j.val = 1 := by omega
      simp only [prepend2Gap, Equiv.ofBijective_apply, hi0, hj1, ↓reduceDIte, one_ne_zero]
      exact ⟨fun e => by omega, fun e => by omega⟩
    · by_cases hi1 : i.val = 1
      · rw [prepend2Gap_val, prepend2Gap_val, dite_eq_right_of_eq_false (eq_false hi0),
          dite_eq_left_of_eq_true (eq_true hi1),
          dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false (by omega)), liftGap_val]
        have := (τ ⟨j.val - 2, by omega⟩).isLt
        exact ⟨fun e => by split_ifs at e <;> omega, fun _ => rfl⟩
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val ≠ 1 := by omega
        have hsub := hτ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ (by simp; omega)
        simp only [prepend2Gap, Equiv.ofBijective_apply, hi0, hi1, hj0, hj1, ↓reduceDIte]
        exact ⟨fun e => absurd e ((liftGap_adj_iff hm (by omega) _ _).mpr hsub.1),
          fun e => absurd e ((liftGap_adj_iff hm (by omega) _ _).mpr hsub.2)⟩

private theorem isKingPerm_prepend3Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    IsKingPerm (prepend3Gap hm τ) ↔ IsGapKingPerm τ := by
  constructor
  · intro h i j hij
    have := h ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩ (by simp; omega)
    have h0i : i.val + 3 ≠ 0 := by omega
    have h1i : i.val + 3 ≠ 1 := by omega
    have h2i : i.val + 3 ≠ 2 := by omega
    have h0j : j.val + 3 ≠ 0 := by omega
    have h1j : j.val + 3 ≠ 1 := by omega
    have h2j : j.val + 3 ≠ 2 := by omega
    simp only [prepend3Gap, Equiv.ofBijective_apply, h0i, h1i, h2i, h0j, h1j, h2j, ↓reduceDIte,
      Nat.add_sub_cancel] at this
    exact ⟨(liftGap_adj_iff hm (by omega) (τ i) (τ j)).mp this.1,
      (liftGap_adj_iff hm (by omega) (τ j) (τ i)).mp this.2⟩
  · intro hτ i j hij
    by_cases hi0 : i.val = 0
    · have hj1 : j.val = 1 := by omega
      simp only [prepend3Gap, Equiv.ofBijective_apply, hi0, hj1, ↓reduceDIte, one_ne_zero]
      dsimp; omega
    · by_cases hi1 : i.val = 1
      · have hj2 : j.val = 2 := by omega
        simp only [prepend3Gap, Equiv.ofBijective_apply, hi1, hj2, ↓reduceDIte,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        dsimp; omega
      · by_cases hi2 : i.val = 2
        · have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          have hj2 : j.val ≠ 2 := by omega
          simp only [prepend3Gap, Equiv.ofBijective_apply, hi2, hj0, hj1, hj2,
            ↓reduceDIte, liftGap_val]
          have := (τ ⟨j.val - 3, by omega⟩).isLt
          dsimp; split_ifs <;> omega
        · have hj0 : j.val ≠ 0 := by omega
          have hj1 : j.val ≠ 1 := by omega
          have hj2 : j.val ≠ 2 := by omega
          have hsub := hτ ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ (by simp; omega)
          simp only [prepend3Gap, Equiv.ofBijective_apply, hi0, hi1, hi2, hj0, hj1, hj2,
            ↓reduceDIte]
          exact ⟨(liftGap_adj_iff hm (by omega) _ _).mpr hsub.1,
            (liftGap_adj_iff hm (by omega) _ _).mpr hsub.2⟩

private theorem isGapKingPerm_prepend3Gap {m : ℕ} (hm : 1 ≤ m) (τ : Equiv.Perm (Fin m)) :
    IsGapKingPerm (prepend3Gap hm τ) ↔ IsGapKingPerm τ := by
  constructor
  · intro h i j hij
    have := h ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩ (by simp; omega)
    have h0i : i.val + 3 ≠ 0 := by omega
    have h1i : i.val + 3 ≠ 1 := by omega
    have h2i : i.val + 3 ≠ 2 := by omega
    have h0j : j.val + 3 ≠ 0 := by omega
    have h1j : j.val + 3 ≠ 1 := by omega
    have h2j : j.val + 3 ≠ 2 := by omega
    simp only [prepend3Gap, Equiv.ofBijective_apply, h0i, h1i, h2i, h0j, h1j, h2j, ↓reduceDIte,
      Nat.add_sub_cancel] at this
    have hlt1 : (liftGap m 3 hm (by omega) (τ i) : ℕ) + 1 ≠ m + 3 := by
      simp only [liftGap_val]; have := (τ i).isLt; split_ifs <;> omega
    have hlt2 : (liftGap m 3 hm (by omega) (τ j) : ℕ) + 1 ≠ m + 3 := by
      simp only [liftGap_val]; have := (τ j).isLt; split_ifs <;> omega
    exact ⟨(liftGap_adj_iff hm (by omega) (τ i) (τ j)).mp (fun e => hlt2 (this.1 e)),
      (liftGap_adj_iff hm (by omega) (τ j) (τ i)).mp (fun e => hlt1 (this.2 e))⟩
  · intro hτ
    exact ((isKingPerm_prepend3Gap hm τ).mpr hτ).isGapKingPerm

/-! #### Surjectivity (unprepending) lemmas for $P_1$ -/

private theorem exists_prepend1 {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) = m) :
    ∃ τ : Equiv.Perm (Fin m), prepend1 τ = σ := by
  have hlt (i : Fin m) : (σ ⟨i.val + 1, by omega⟩ : ℕ) < m := by
    have hne : σ ⟨i.val + 1, by omega⟩ ≠ σ ⟨0, by omega⟩ := fun e => by
      have := congrArg Fin.val (σ.injective e); simp at this
    have : (σ ⟨i.val + 1, by omega⟩ : ℕ) ≠ m := fun e => hne (Fin.ext (by omega))
    have := (σ ⟨i.val + 1, by omega⟩).isLt; omega
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective
    (fun i => ⟨(σ ⟨i.val + 1, by omega⟩ : ℕ), hlt i⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij; dsimp only at hv
      have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this
      exact Fin.ext (by omega))
  refine ⟨τ, ?_⟩
  apply Equiv.ext; intro i
  by_cases hi : i.val = 0
  · apply Fin.ext
    rw [prepend1_val, dite_eq_left_of_eq_true (eq_true hi)]
    have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hieq, hs0]
  · apply Fin.ext
    rw [prepend1_val, dite_eq_right_of_eq_false (eq_false hi)]
    dsimp [τ]
    congr 2; apply Fin.ext; dsimp; omega

private theorem exists_prepend2Adj {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) = m) (hs1 : (σ ⟨1, by omega⟩ : ℕ) = m + 1) :
    ∃ τ : Equiv.Perm (Fin m), prepend2Adj τ = σ := by
  have hlt (i : Fin m) : (σ ⟨i.val + 2, by omega⟩ : ℕ) < m := by
    have hne0 : (σ ⟨i.val + 2, by omega⟩ : ℕ) ≠ m := fun e => by
      have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 2, by omega⟩ : ℕ) =
        σ ⟨0, by omega⟩))); simp at this
    have hne1 : (σ ⟨i.val + 2, by omega⟩ : ℕ) ≠ m + 1 := fun e => by
      have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 2, by omega⟩ : ℕ) =
        σ ⟨1, by omega⟩))); simp at this
    have := (σ ⟨i.val + 2, by omega⟩).isLt; omega
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective
    (fun i => ⟨(σ ⟨i.val + 2, by omega⟩ : ℕ), hlt i⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij; dsimp only at hv
      have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this
      exact Fin.ext (by omega))
  refine ⟨τ, ?_⟩
  apply Equiv.ext; intro i
  by_cases hi0 : i.val = 0
  · apply Fin.ext
    rw [prepend2Adj_val, dite_eq_left_of_eq_true (eq_true hi0)]
    have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, hs0]
  · by_cases hi1 : i.val = 1
    · apply Fin.ext
      rw [prepend2Adj_val, dite_eq_right_of_eq_false (eq_false hi0),
        dite_eq_left_of_eq_true (eq_true hi1)]
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hieq, hs1]
    · apply Fin.ext
      rw [prepend2Adj_val, dite_eq_right_of_eq_false (eq_false hi0),
        dite_eq_right_of_eq_false (eq_false hi1)]
      dsimp [τ]
      congr 2; apply Fin.ext; dsimp; omega

private theorem exists_prepend2Gap {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 2)))
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) = m - 1) (hs1 : (σ ⟨1, by omega⟩ : ℕ) = m + 1) :
    ∃ τ : Equiv.Perm (Fin m), prepend2Gap hm τ = σ := by
  have hval (i : Fin m) :
      (σ ⟨i.val + 2, by omega⟩ : ℕ) ≠ m - 1 ∧ (σ ⟨i.val + 2, by omega⟩ : ℕ) ≠ m + 1 := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 2, by omega⟩ : ℕ) =
        σ ⟨0, by omega⟩))); simp at this
    · have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 2, by omega⟩ : ℕ) =
        σ ⟨1, by omega⟩))); simp at this
  let unlift (x : Fin (m + 2)) (hx0 : (x : ℕ) ≠ m - 1) (hx1 : (x : ℕ) ≠ m + 1) : Fin m :=
    ⟨if (x : ℕ) = m then m - 1 else (x : ℕ), by have := x.isLt; split_ifs <;> omega⟩
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective
    (fun i => unlift (σ ⟨i.val + 2, by omega⟩) (hval i).1 (hval i).2)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      simp only [unlift] at hv
      have h1 := (hval i).1; have h2 := (hval j).1
      have h1' := (σ ⟨i.val + 2, by omega⟩).isLt; have h2' := (σ ⟨j.val + 2, by omega⟩).isLt
      have heq : (σ ⟨i.val + 2, by omega⟩ : ℕ) = σ ⟨j.val + 2, by omega⟩ := by
        split_ifs at hv <;> omega
      have := congrArg Fin.val (σ.injective (Fin.ext heq)); dsimp only at this
      exact Fin.ext (by omega))
  refine ⟨τ, ?_⟩
  apply Equiv.ext; intro i
  by_cases hi0 : i.val = 0
  · apply Fin.ext
    rw [prepend2Gap_val, dite_eq_left_of_eq_true (eq_true hi0)]
    have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, hs0]
  · by_cases hi1 : i.val = 1
    · apply Fin.ext
      rw [prepend2Gap_val, dite_eq_right_of_eq_false (eq_false hi0),
        dite_eq_left_of_eq_true (eq_true hi1)]
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hieq, hs1]
    · apply Fin.ext
      simp only [prepend2Gap, Equiv.ofBijective_apply, hi0, hi1, ↓reduceDIte, liftGap_val,
        τ, unlift]
      have hieq : (⟨i.val - 2 + 2, by omega⟩ : Fin (m + 2)) = i := Fin.ext (by simp; omega)
      have hv := hval ⟨i.val - 2, by omega⟩
      simp only [hieq] at hv ⊢
      have := (σ i).isLt
      split_ifs <;> omega

private theorem exists_prepend3Gap {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m + 3)))
    (hs0 : (σ ⟨0, by omega⟩ : ℕ) = m + 1) (hs1 : (σ ⟨1, by omega⟩ : ℕ) = m - 1)
    (hs2 : (σ ⟨2, by omega⟩ : ℕ) = m + 2) :
    ∃ τ : Equiv.Perm (Fin m), prepend3Gap hm τ = σ := by
  have hval (i : Fin m) :
      (σ ⟨i.val + 3, by omega⟩ : ℕ) ≠ m + 1 ∧
      (σ ⟨i.val + 3, by omega⟩ : ℕ) ≠ m - 1 ∧
      (σ ⟨i.val + 3, by omega⟩ : ℕ) ≠ m + 2 := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 3, by omega⟩ : ℕ) =
        σ ⟨0, by omega⟩))); simp at this
    · have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 3, by omega⟩ : ℕ) =
        σ ⟨1, by omega⟩))); simp at this
    · have := congrArg Fin.val (σ.injective (Fin.ext (by omega : (σ ⟨i.val + 3, by omega⟩ : ℕ) =
        σ ⟨2, by omega⟩))); simp at this
  let unlift (x : Fin (m + 3)) (hx : (x : ℕ) ≠ m + 1 ∧ (x : ℕ) ≠ m - 1 ∧ (x : ℕ) ≠ m + 2) :
      Fin m :=
    ⟨if (x : ℕ) = m then m - 1 else (x : ℕ), by have := x.isLt; split_ifs <;> omega⟩
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective
    (fun i => unlift (σ ⟨i.val + 3, by omega⟩) (hval i))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      simp only [unlift] at hv
      have h1 := hval i; have h2 := hval j
      have h1' := (σ ⟨i.val + 3, by omega⟩).isLt; have h2' := (σ ⟨j.val + 3, by omega⟩).isLt
      have heq : (σ ⟨i.val + 3, by omega⟩ : ℕ) = σ ⟨j.val + 3, by omega⟩ := by
        split_ifs at hv <;> omega
      have := congrArg Fin.val (σ.injective (Fin.ext heq)); dsimp only at this
      exact Fin.ext (by omega))
  refine ⟨τ, ?_⟩
  apply Equiv.ext; intro i
  by_cases hi0 : i.val = 0
  · apply Fin.ext
    rw [prepend3Gap_val, dite_eq_left_of_eq_true (eq_true hi0)]
    have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, hs0]
  · by_cases hi1 : i.val = 1
    · apply Fin.ext
      rw [prepend3Gap_val, dite_eq_right_of_eq_false (eq_false hi0),
        dite_eq_left_of_eq_true (eq_true hi1)]
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hieq, hs1]
    · by_cases hi2 : i.val = 2
      · apply Fin.ext
        rw [prepend3Gap_val, dite_eq_right_of_eq_false (eq_false hi0),
          dite_eq_right_of_eq_false (eq_false hi1), dite_eq_left_of_eq_true (eq_true hi2)]
        have hieq : i = ⟨2, by omega⟩ := Fin.ext hi2
        rw [hieq, hs2]
      · apply Fin.ext
        simp only [prepend3Gap, Equiv.ofBijective_apply, hi0, hi1, hi2, ↓reduceDIte, liftGap_val,
          τ, unlift]
        have hieq : (⟨i.val - 3 + 3, by omega⟩ : Fin (m + 3)) = i := Fin.ext (by simp; omega)
        have hv := hval ⟨i.val - 3, by omega⟩
        simp only [hieq] at hv ⊢
        have := (σ i).isLt
        split_ifs <;> omega

/-! #### The 5 linear power series identities for $P_1$ -/

private theorem p1F_eq :
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p1F = c v * x + c (q * v) * x * p1Fnt + p1Fnt := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X, coeff_C_mul_X_mul, p1F, p1Fnt,
    PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.one_le_iff_ne_zero, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [show (0 : ℕ) + 1 = 1 from rfl, ↓reduceIte, ↓reduceDIte, mul_zero]
      have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0) = {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim σ 1
        · rintro rfl; exact ⟨fun i j hij => by omega,
            fun h => by have := four_le_of_containsFlatPOPBelow h; omega⟩
      have h2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ 1),
          wP1 σ = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have := (σ ⟨0, by omega⟩).isLt; omega
      have hsum1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0), wP1 σ = MvPolynomial.X 3 := by
        have : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
            IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0) = {1} := h1
        rw [this, Finset.sum_singleton]
        simp [wP1, permAscentCount, permDescentCount, permRightToLeftMaxCount]
      convert congrArg₂ (· + ·) hsum1 h2.symm using 1
      · simp
      · simp
    | succ m =>
      simp only [Nat.succ_ne_zero, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte, ↓reduceDIte, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not _
        (fun σ : Equiv.Perm (Fin (m + 2)) => (σ ⟨0, by omega⟩ : ℕ) + 1 = m + 2)]
      congr 1
      · rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun τ _ => prepend1 τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨⟨(isKingPerm_prepend1 (by omega) τ).mpr ⟨hτ.1, hτ.2.2⟩,
            (noP1_prepend1 τ).mpr hτ.2.1⟩, by simp [prepend1]⟩
        · intro _ _ _ _ h; exact prepend1_injective h
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          obtain ⟨τ, rfl⟩ := exists_prepend1 σ (by omega)
          refine ⟨τ, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨((isKingPerm_prepend1 (by omega) τ).mp hσ.1.1).1,
            (noP1_prepend1 τ).mp hσ.1.2,
            ((isKingPerm_prepend1 (by omega) τ).mp hσ.1.1).2⟩
        · intro τ _; exact (wP1_prepend1 (by omega) τ).symm
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private theorem p1Fnt_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p1Fnt = c (p * q ^ 2 * v) * x ^ 3 * p1G + c (p * q * v) * x ^ 2 * p1Gnt := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X_pow_mul, p1Fnt, p1G, p1Gnt, PowerSeries.coeff_mk]
  by_cases hn4 : n < 4
  · have hleft : (if h : n = 0 then (0 : MvPolynomial (Fin 4) ℤ)
        else ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ n),
            wP1 σ) = 0 := by
      split_ifs with h0
      · rfl
      · refine Finset.sum_eq_zero fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        exfalso
        have hge := p1_first_ge hσ.2.1 (by omega)
        rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
        · have := (σ ⟨0, by omega⟩).isLt; omega
        · have := hσ.1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
          have h0' := (σ ⟨0, by omega⟩).isLt; have h1' := (σ ⟨1, by omega⟩).isLt
          have hne : (σ ⟨0, by omega⟩ : ℕ) ≠ σ ⟨1, by omega⟩ := fun e => by
            have := congrArg Fin.val (σ.injective (Fin.ext e)); simp at this
          omega
        · have h0' := (σ ⟨0, by omega⟩).isLt
          have h1' := (σ ⟨1, by omega⟩).isLt
          have h2' := (σ ⟨2, by omega⟩).isLt
          have h01 := hσ.1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
          have h12 := hσ.1 ⟨1, by omega⟩ ⟨2, by omega⟩ rfl
          have hne01 : (σ ⟨0, by omega⟩ : ℕ) ≠ σ ⟨1, by omega⟩ := fun e => by
            have := congrArg Fin.val (σ.injective (Fin.ext e)); simp at this
          have hne02 : (σ ⟨0, by omega⟩ : ℕ) ≠ σ ⟨2, by omega⟩ := fun e => by
            have := congrArg Fin.val (σ.injective (Fin.ext e)); simp at this
          have hne12 : (σ ⟨1, by omega⟩ : ℕ) ≠ σ ⟨2, by omega⟩ := fun e => by
            have := congrArg Fin.val (σ.injective (Fin.ext e)); simp at this
          omega
    rw [hleft]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp only [show 3 ≤ 3 by omega, ↓reduceIte, show 3 - 3 = 0 from rfl, mul_zero, zero_add,
        show 2 ≤ 3 by omega, show 3 - 2 = 1 from rfl, Nat.one_ne_zero, ↓reduceDIte]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have := (σ ⟨0, by omega⟩).isLt; omega
  · push Not at hn4
    have h0 : n ≠ 0 := by omega
    have h3 : 3 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have hn3 : n - 3 ≠ 0 := by omega
    have hn2 : n - 2 ≠ 0 := by omega
    simp only [h0, h3, h2, hn3, hn2, ↓reduceDIte, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, by omega⟩ : ℕ) + 2 = n)]
    congr 1
    · rw [Finset.mul_sum]
      symm
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm : 1 ≤ m := by omega
      refine Finset.sum_bij (fun τ _ => prepend3Gap hm τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨⟨(isKingPerm_prepend3Gap hm τ).mpr hτ.1, (noP1_prepend3Gap hm τ).mpr hτ.2, ?_⟩, ?_⟩
        · have : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
          omega
        · have : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
          omega
      · intro _ _ _ _ h; exact prepend3Gap_injective hm h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hs1ne : (σ ⟨1, by omega⟩ : ℕ) + 1 ≠ m + 3 := fun e =>
          (hσ.1.1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).1 (by omega)
        obtain ⟨hs1, _, hs2⟩ := p1_second_third_of_sub_two hσ.1.1.isGapKingPerm hσ.1.2.1
          (by omega) hσ.2 hs1ne
        obtain ⟨τ, rfl⟩ := exists_prepend3Gap hm σ (by omega) (by omega) (by omega)
        refine ⟨τ, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(isKingPerm_prepend3Gap hm τ).mp hσ.1.1, (noP1_prepend3Gap hm τ).mp hσ.1.2.1⟩
      · intro τ _; exact (wP1_prepend3Gap hm τ).symm
    · rw [Finset.mul_sum]
      symm
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : 1 ≤ m := by omega
      refine Finset.sum_bij (fun τ _ => prepend2Gap hm τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨⟨(isKingPerm_prepend2Gap hm τ).mpr ⟨hτ.1, hτ.2.2⟩,
          (noP1_prepend2Gap hm τ).mpr hτ.2.1, ?_⟩, ?_⟩
        · simp only [prepend2Gap, Equiv.ofBijective_apply, ↓reduceDIte, Fin.val_mk]
          omega
        · simp only [prepend2Gap, Equiv.ofBijective_apply, ↓reduceDIte, Fin.val_mk]
          omega
      · intro _ _ _ _ h; exact prepend2Gap_injective hm h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hge := p1_first_ge hσ.1.2.1 (by omega)
        have hlt := (σ ⟨0, by omega⟩).isLt
        have hs0 : (σ ⟨0, by omega⟩ : ℕ) + 3 = m + 2 := by omega
        have hs1 := p1_second_of_sub_three hσ.1.1.isGapKingPerm hσ.1.2.1 (by omega) hs0
        obtain ⟨τ, rfl⟩ := exists_prepend2Gap hm σ (by omega) (by omega)
        refine ⟨τ, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨((isKingPerm_prepend2Gap hm τ).mp hσ.1.1).1,
          (noP1_prepend2Gap hm τ).mp hσ.1.2.1,
          ((isKingPerm_prepend2Gap hm τ).mp hσ.1.1).2⟩
      · intro τ _; exact (wP1_prepend2Gap hm τ).symm

private theorem p1G_eq :
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p1G = c v * x + c (q * v) * x * p1F + p1Gnt := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X, coeff_C_mul_X_mul, p1G, p1F, p1Gnt,
    PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.one_le_iff_ne_zero, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [show (0 : ℕ) + 1 = 1 from rfl, ↓reduceIte, ↓reduceDIte, mul_zero]
      have hsum1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0), wP1 σ = MvPolynomial.X 3 := by
        have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
            IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0) = {1} := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; exact Subsingleton.elim σ 1
          · rintro rfl; exact ⟨fun i j hij => by omega,
              fun h => by have := four_le_of_containsFlatPOPBelow h; omega⟩
        rw [h1, Finset.sum_singleton]
        simp [wP1, permAscentCount, permDescentCount, permRightToLeftMaxCount]
      have h2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ 1),
          wP1 σ = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have := (σ ⟨0, by omega⟩).isLt; omega
      convert congrArg₂ (· + ·) hsum1 h2.symm using 1 <;> simp
    | succ m =>
      simp only [Nat.succ_ne_zero, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte, ↓reduceDIte, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not _
        (fun σ : Equiv.Perm (Fin (m + 2)) => (σ ⟨0, by omega⟩ : ℕ) + 1 = m + 2)]
      congr 1
      · rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun τ _ => prepend1 τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨⟨(isGapKingPerm_prepend1 τ).mpr hτ.1, (noP1_prepend1 τ).mpr hτ.2⟩,
            by simp [prepend1]⟩
        · intro _ _ _ _ h; exact prepend1_injective h
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          obtain ⟨τ, rfl⟩ := exists_prepend1 σ (by omega)
          refine ⟨τ, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isGapKingPerm_prepend1 τ).mp hσ.1.1, (noP1_prepend1 τ).mp hσ.1.2⟩
        · intro τ _; exact (wP1_prepend1 (by omega) τ).symm
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private theorem p1Gnt_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p1Gnt = c (p * v) * x ^ 2 + c (p * q * v) * x ^ 2 * p1F +
      c (p * q ^ 2 * v) * x ^ 3 * p1G + c (p * q * v) * x ^ 2 * p1G := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X_pow_mul, PowerSeries.coeff_C_mul_X_pow, p1Gnt, p1F, p1G,
    PowerSeries.coeff_mk]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn3
  · simp
  · simp only [Nat.one_ne_zero, ↓reduceDIte, OfNat.one_ne_ofNat, ↓reduceIte,
      show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega, add_zero]
    have : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
        IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ 1) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro _ _; have := (σ ⟨0, by omega⟩).isLt; omega
    rw [this, Finset.sum_empty]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, ↓reduceIte, show 2 ≤ 2 by omega,
      show 2 - 2 = 0 from rfl, mul_zero, add_zero, show ¬ (3 ≤ 2) by omega]
    have : Finset.univ.filter (fun σ : Equiv.Perm (Fin 2) =>
        IsGapKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ 2) = {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        apply Equiv.ext; intro i
        have h0 : (σ 0 : ℕ) = 0 := by
          have h0lt := (σ 0).isLt
          have h0ne : (σ 0 : ℕ) + 1 ≠ 2 := h.2.2
          omega
        fin_cases i
        · exact Fin.ext h0
        · have h1 := (σ 1).isLt
          have hne : (σ 1 : ℕ) ≠ σ 0 := fun e => by
            have := congrArg Fin.val (σ.injective (Fin.ext e)); simp at this
          exact Fin.ext (by change (σ 1 : ℕ) = 1; omega)
      · rintro rfl
        refine ⟨fun i j hij => ?_, fun h => by have := four_le_of_containsFlatPOPBelow h; omega,
          by decide⟩
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rw [this, Finset.sum_singleton]
    have hasc : permAscentCount (1 : Equiv.Perm (Fin 2)) = 1 := by decide
    have hdes : permDescentCount (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    have hrm : permRightToLeftMaxCount (1 : Equiv.Perm (Fin 2)) = 1 := by decide
    simp [wP1, hasc, hdes, hrm]
  · have h0 : n ≠ 0 := by omega
    have hne2 : n ≠ 2 := by omega
    have h2 : 2 ≤ n := by omega
    have hn2 : n - 2 ≠ 0 := by omega
    simp only [h0, hne2, h2, hn3, hn2, ↓reduceDIte, ↓reduceIte, zero_add]
    -- Split into 3 disjoint subsets of Gnt_n:
    -- (a) σ 0 = n - 2 ∧ σ 1 = n - 1  (maps from F_{n-2} via prepend2Adj)
    -- (b) σ 0 = n - 2 ∧ σ 1 ≠ n - 1  (maps from G_{n-3} via prepend3Gap; empty if n = 3)
    -- (c) σ 0 = n - 3                (maps from G_{n-2} via prepend2Gap)
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, by omega⟩ : ℕ) + 2 = n)]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun σ : Equiv.Perm (Fin n) => (σ ⟨1, by omega⟩ : ℕ) + 1 = n)]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]
        symm
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        refine Finset.sum_bij (fun τ _ => prepend2Adj τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨⟨⟨(isGapKingPerm_prepend2Adj τ).mpr hτ.1, (noP1_prepend2Adj τ).mpr hτ.2,
            by have : (prepend2Adj τ ⟨0, by omega⟩ : ℕ) = m := by rw [prepend2Adj_val]; rfl
               omega⟩,
            by have : (prepend2Adj τ ⟨0, by omega⟩ : ℕ) = m := by rw [prepend2Adj_val]; rfl
               omega⟩,
            by have : (prepend2Adj τ ⟨1, by omega⟩ : ℕ) = m + 1 := by rw [prepend2Adj_val]; rfl
               omega⟩
        · intro _ _ _ _ h; exact prepend2Adj_injective h
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          obtain ⟨τ, rfl⟩ := exists_prepend2Adj σ (by omega) (by omega)
          refine ⟨τ, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(isGapKingPerm_prepend2Adj τ).mp hσ.1.1.1,
            (noP1_prepend2Adj τ).mp hσ.1.1.2.1⟩
        · intro τ _; exact (wP1_prepend2Adj (by omega) τ).symm
      · by_cases hn3eq : n = 3
        · subst hn3eq
          simp only [Nat.sub_self, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun σ hσ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          exfalso
          obtain ⟨hs1, _, _⟩ := p1_second_third_of_sub_two hσ.1.1.1 hσ.1.1.2.1 (by omega)
            hσ.1.2 hσ.2
          omega
        · have hn3' : n - 3 ≠ 0 := by omega
          simp only [hn3', ↓reduceIte]
          rw [Finset.mul_sum]
          symm
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          have hm : 1 ≤ m := by omega
          refine Finset.sum_bij (fun τ _ => prepend3Gap hm τ) ?_ ?_ ?_ ?_
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨⟨⟨(isGapKingPerm_prepend3Gap hm τ).mpr hτ.1,
              (noP1_prepend3Gap hm τ).mpr hτ.2,
              by have : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
                 omega⟩,
              by have : (prepend3Gap hm τ ⟨0, by omega⟩ : ℕ) = m + 1 := by rw [prepend3Gap_val]; rfl
                 omega⟩,
              by have : (prepend3Gap hm τ ⟨1, by omega⟩ : ℕ) = m - 1 := by rw [prepend3Gap_val]; rfl
                 omega⟩
          · intro _ _ _ _ h; exact prepend3Gap_injective hm h
          · intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            obtain ⟨hs1, _, hs2⟩ := p1_second_third_of_sub_two hσ.1.1.1 hσ.1.1.2.1 (by omega)
              hσ.1.2 hσ.2
            obtain ⟨τ, rfl⟩ := exists_prepend3Gap hm σ (by omega) (by omega) (by omega)
            refine ⟨τ, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(isGapKingPerm_prepend3Gap hm τ).mp hσ.1.1.1,
              (noP1_prepend3Gap hm τ).mp hσ.1.1.2.1⟩
          · intro τ _; exact (wP1_prepend3Gap hm τ).symm
    · rw [Finset.mul_sum]
      symm
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : 1 ≤ m := by omega
      refine Finset.sum_bij (fun τ _ => prepend2Gap hm τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨⟨(isGapKingPerm_prepend2Gap hm τ).mpr hτ.1,
          (noP1_prepend2Gap hm τ).mpr hτ.2,
          by have : (prepend2Gap hm τ ⟨0, by omega⟩ : ℕ) = m - 1 := by rw [prepend2Gap_val]; rfl
             omega⟩,
          by have : (prepend2Gap hm τ ⟨0, by omega⟩ : ℕ) = m - 1 := by rw [prepend2Gap_val]; rfl
             omega⟩
      · intro _ _ _ _ h; exact prepend2Gap_injective hm h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hge := p1_first_ge hσ.1.2.1 (by omega)
        have hlt := (σ ⟨0, by omega⟩).isLt
        have hs0 : (σ ⟨0, by omega⟩ : ℕ) + 3 = m + 2 := by omega
        have hs1 := p1_second_of_sub_three hσ.1.1 hσ.1.2.1 (by omega) hs0
        obtain ⟨τ, rfl⟩ := exists_prepend2Gap hm σ (by omega) (by omega)
        refine ⟨τ, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(isGapKingPerm_prepend2Gap hm τ).mp hσ.1.1,
          (noP1_prepend2Gap hm τ).mp hσ.1.2.1⟩
      · intro τ _; exact (wP1_prepend2Gap hm τ).symm

private theorem lmax_eq_one_of_first_top {n : ℕ} (h0 : 0 < n) (σ : Equiv.Perm (Fin n))
    (htop : (σ ⟨0, h0⟩ : ℕ) + 1 = n) :
    permLeftToRightMaxCount σ = 1 := by
  unfold permLeftToRightMaxCount
  rw [Finset.card_eq_one]
  refine ⟨⟨0, h0⟩, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hi
    by_contra hne
    have hpos : (⟨0, h0⟩ : Fin n) < i := Nat.pos_of_ne_zero (fun e => hne (Fin.ext e))
    have hlt := hi ⟨0, h0⟩ hpos
    have := (σ i).isLt
    change (σ ⟨0, h0⟩ : ℕ) < (σ i : ℕ) at hlt; omega
  · rintro rfl j hj; exact absurd hj (Nat.not_lt_zero _)

private theorem lmax_eq_two_of_p1Fnt {n : ℕ} (h0 : 0 < n) (σ : Equiv.Perm (Fin n))
    (hk : IsKingPerm σ) (hno : ¬ ContainsFlatPOPBelow σ 0)
    (hnt : (σ ⟨0, h0⟩ : ℕ) + 1 ≠ n) :
    permLeftToRightMaxCount σ = 2 := by
  have hge := p1_first_ge hno h0
  have hlt0 := (σ ⟨0, h0⟩).isLt
  have h1 : 1 < n := by omega
  unfold permLeftToRightMaxCount
  by_cases hs0 : (σ ⟨0, h0⟩ : ℕ) + 2 = n
  · have hs1ne : (σ ⟨1, h1⟩ : ℕ) + 1 ≠ n := fun e =>
      (hk ⟨0, h0⟩ ⟨1, h1⟩ rfl).1 (by omega)
    obtain ⟨hs1, h2, hs2⟩ := p1_second_third_of_sub_two hk.isGapKingPerm hno h1 hs0 hs1ne
    have hset : (Finset.univ.filter fun i : Fin n => ∀ j : Fin n, j < i → σ j < σ i) =
        {⟨0, h0⟩, ⟨2, h2⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        by_cases hi0 : i.val = 0
        · exact Or.inl (Fin.ext hi0)
        · by_cases hi1 : i.val = 1
          · exfalso
            have := hi ⟨0, h0⟩ (by change 0 < i.val; omega)
            have hieq : i = ⟨1, h1⟩ := Fin.ext hi1; subst hieq
            change (σ ⟨0, h0⟩ : ℕ) < (σ ⟨1, h1⟩ : ℕ) at this; omega
          · by_cases hi2 : i.val = 2
            · exact Or.inr (Fin.ext hi2)
            · exfalso
              have hilt := hi ⟨2, h2⟩ (by change 2 < i.val; omega)
              have hisLt := (σ i).isLt
              change (σ ⟨2, h2⟩ : ℕ) < (σ i : ℕ) at hilt; omega
      · rintro (rfl | rfl) j hj
        · exact absurd hj (Nat.not_lt_zero _)
        · have hlt := (σ j).isLt
          have hne : (σ j : ℕ) ≠ σ ⟨2, h2⟩ := fun e => hj.ne (σ.injective (Fin.ext e))
          change (σ j : ℕ) < (σ ⟨2, h2⟩ : ℕ); omega
    rw [hset, Finset.card_pair (fun e => by have := congrArg Fin.val e; simp at this)]
  · have hs0' : (σ ⟨0, h0⟩ : ℕ) + 3 = n := by omega
    have hs1 := p1_second_of_sub_three hk.isGapKingPerm hno h1 hs0'
    have hset : (Finset.univ.filter fun i : Fin n => ∀ j : Fin n, j < i → σ j < σ i) =
        {⟨0, h0⟩, ⟨1, h1⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        by_cases hi0 : i.val = 0
        · exact Or.inl (Fin.ext hi0)
        · by_cases hi1 : i.val = 1
          · exact Or.inr (Fin.ext hi1)
          · exfalso
            have hilt := hi ⟨1, h1⟩ (by change 1 < i.val; omega)
            have hisLt := (σ i).isLt
            change (σ ⟨1, h1⟩ : ℕ) < (σ i : ℕ) at hilt; omega
      · rintro (rfl | rfl) j hj
        · exact absurd hj (Nat.not_lt_zero _)
        · have hlt := (σ j).isLt
          have hne : (σ j : ℕ) ≠ σ ⟨1, h1⟩ := fun e => hj.ne (σ.injective (Fin.ext e))
          change (σ j : ℕ) < (σ ⟨1, h1⟩ : ℕ); omega
    rw [hset, Finset.card_pair (fun e => by have := congrArg Fin.val e; simp at this)]

private theorem kingFlatPOPBelowGF_zero_decomp :
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    kingFlatPOPBelowGF 0 = 1 + c u * (c v * x + c (q * v) * x * p1Fnt) + c (u ^ 2) * p1Fnt := by
  classical
  dsimp only
  have h1 : (PowerSeries.C (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ)) *
      (PowerSeries.C (MvPolynomial.X 3) * PowerSeries.X +
        PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 3) * PowerSeries.X * p1Fnt) =
      PowerSeries.C (MvPolynomial.X 2) * (p1F - p1Fnt) := by
    rw [p1F_eq]; ring
  rw [h1]
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kingFlatPOPBelowGF,
      p1F, p1Fnt]
  | succ m =>
    simp only [coeff_kingFlatPOPBelowGF, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero,
      ↓reduceIte, ↓reduceDIte, zero_add, PowerSeries.coeff_C_mul, map_sub, p1F, p1Fnt,
      PowerSeries.coeff_mk]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun σ : Equiv.Perm (Fin (m + 1)) => (σ ⟨0, by omega⟩ : ℕ) + 1 = m + 1)]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0)
        (fun σ : Equiv.Perm (Fin (m + 1)) => (σ ⟨0, by omega⟩ : ℕ) + 1 = m + 1)]
      have hsub : ∑ σ ∈ Finset.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
            ¬ (σ ⟨0, by omega⟩ : ℕ) + 1 = m + 1)
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
            IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0), wP1 σ =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
            IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 0 ∧ (σ ⟨0, by omega⟩ : ℕ) + 1 ≠ m + 1),
            wP1 σ := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hsub, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun σ hσ => ?_
      · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rw [lmax_eq_one_of_first_top (by omega) σ hσ.2, pow_one]
        simp only [wP1]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr ?_ fun σ hσ => ?_
      · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rw [lmax_eq_two_of_p1Fnt (by omega) σ hσ.1 hσ.2.1 hσ.2.2]
        simp only [wP1]; ring

/-- **Rational generating function for king permutations avoiding $P_1$.** Let $P_1$ be the flat
partially ordered pattern of length $4$ whose first element lies below each of the other three,
and let $A_{P_1}(x; p, q, u, v)$ be the generating function of king permutations avoiding $P_1$,
in which $x$ marks length and $p$, $q$, $u$, $v$ mark ascents, descents, left-to-right maxima and
right-to-left maxima. Then $B \cdot A_{P_1} = A$ in $\mathbb{Z}[p, q, u, v][[x]]$, where
$A = \sum_{k=0}^{7} a_k x^k$ and $B = \sum_{k=0}^{7} b_k x^k$ with $a_0 = b_0 = -1$, $a_1 = -uv$,
$b_1 = 0$, $a_2 = b_2 = pqv$, $a_3 = pq^2v + pquv^2$, $b_3 = pq^2v$,
$a_4 = p^2q^2v^2 + pq^3v^2 + pq^2uv^2 - p^2qu^2v^2 - pq^2u^2v^2$, $b_4 = p^2q^2v^2 + pq^3v^2$,
$a_5 = p^2q^3v^2 - p^2q^2u^2v^2 + 2p^2q^3v^3 + pq^4v^3 - 2p^2q^2u^2v^3 - pq^3u^2v^3$,
$b_5 = p^2q^3v^2 + 2p^2q^3v^3 + pq^4v^3$,
$a_6 = 2p^2q^4v^3 - 2p^2q^3u^2v^3 + p^2q^4v^4 - p^2q^3u^2v^4$, $b_6 = 2p^2q^4v^3 + p^2q^4v^4$,
$a_7 = p^2q^5v^4 - p^2q^4u^2v^4$ and $b_7 = p^2q^5v^4$. Since $B$ has constant term $-1$, this
determines $A_{P_1} = A / B$.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Theorem 3. -/
theorem kingFlatPOPBelowGF_zero_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    (c (-1) + c (p * q * v) * x ^ 2 + c (p * q ^ 2 * v) * x ^ 3 +
        c (p ^ 2 * q ^ 2 * v ^ 2 + p * q ^ 3 * v ^ 2) * x ^ 4 +
        c (p ^ 2 * q ^ 3 * v ^ 2 + 2 * p ^ 2 * q ^ 3 * v ^ 3 + p * q ^ 4 * v ^ 3) * x ^ 5 +
        c (2 * p ^ 2 * q ^ 4 * v ^ 3 + p ^ 2 * q ^ 4 * v ^ 4) * x ^ 6 +
        c (p ^ 2 * q ^ 5 * v ^ 4) * x ^ 7) * kingFlatPOPBelowGF 0 =
      c (-1) - c (u * v) * x + c (p * q * v) * x ^ 2 +
        c (p * q ^ 2 * v + p * q * u * v ^ 2) * x ^ 3 +
        c (p ^ 2 * q ^ 2 * v ^ 2 + p * q ^ 3 * v ^ 2 + p * q ^ 2 * u * v ^ 2 -
          p ^ 2 * q * u ^ 2 * v ^ 2 - p * q ^ 2 * u ^ 2 * v ^ 2) * x ^ 4 +
        c (p ^ 2 * q ^ 3 * v ^ 2 - p ^ 2 * q ^ 2 * u ^ 2 * v ^ 2 + 2 * p ^ 2 * q ^ 3 * v ^ 3 +
          p * q ^ 4 * v ^ 3 - 2 * p ^ 2 * q ^ 2 * u ^ 2 * v ^ 3 -
            p * q ^ 3 * u ^ 2 * v ^ 3) * x ^ 5 +
        c (2 * p ^ 2 * q ^ 4 * v ^ 3 - 2 * p ^ 2 * q ^ 3 * u ^ 2 * v ^ 3 + p ^ 2 * q ^ 4 * v ^ 4 -
          p ^ 2 * q ^ 3 * u ^ 2 * v ^ 4) * x ^ 6 +
        c (p ^ 2 * q ^ 5 * v ^ 4 - p ^ 2 * q ^ 4 * u ^ 2 * v ^ 4) * x ^ 7 := by
  dsimp only
  have hF := p1F_eq
  have hFnt := p1Fnt_eq
  have hG := p1G_eq
  have hGnt := p1Gnt_eq
  have hA := kingFlatPOPBelowGF_zero_decomp
  set P : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 0)
  set Q : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 1)
  set U : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 2)
  set V : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 3)
  set X : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
  simp only [map_mul, map_pow] at hF hFnt hG hGnt
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at hA ⊢
  -- Eliminate p1F, p1Gnt, p1G, p1Fnt purely in the commutative ring!
  have hG1 : (1 - P * Q * V * X ^ 2 - P * Q ^ 2 * V * X ^ 3) * p1G =
      (V * X + P * V * X ^ 2) + (Q * V * X + P * Q * V * X ^ 2) * p1F := by
    linear_combination hG + hGnt
  have hG2 : (1 - P * Q * V * X ^ 2 - P * Q ^ 2 * V * X ^ 3) * p1G =
      (V * X + P * V * X ^ 2 + Q * V ^ 2 * X ^ 2 + P * Q * V ^ 2 * X ^ 3) +
      (Q * V * X + P * Q * V * X ^ 2) * (1 + Q * V * X) * p1Fnt := by
    linear_combination hG1 + (Q * V * X + P * Q * V * X ^ 2) * hF
  have hFnt1 : (1 - P ^ 2 * Q ^ 2 * V ^ 2 * X ^ 4 * (1 + Q * V * X)) * p1Fnt =
      P ^ 2 * Q * V ^ 2 * X ^ 4 * (1 + Q * V * X) +
      (P * Q ^ 2 * V * X ^ 3 + P ^ 2 * Q ^ 2 * V ^ 2 * X ^ 4 + P ^ 2 * Q ^ 3 * V ^ 2 * X ^ 5) *
        p1G := by
    linear_combination hFnt + P * Q * V * X ^ 2 * hGnt + P ^ 2 * Q ^ 2 * V ^ 2 * X ^ 4 * hF
  set B : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
    -1 + P * Q * V * X ^ 2 + P * Q ^ 2 * V * X ^ 3 +
      (P ^ 2 * Q ^ 2 * V ^ 2 + P * Q ^ 3 * V ^ 2) * X ^ 4 +
      (P ^ 2 * Q ^ 3 * V ^ 2 + 2 * P ^ 2 * Q ^ 3 * V ^ 3 + P * Q ^ 4 * V ^ 3) * X ^ 5 +
      (2 * P ^ 2 * Q ^ 4 * V ^ 3 + P ^ 2 * Q ^ 4 * V ^ 4) * X ^ 6 +
      P ^ 2 * Q ^ 5 * V ^ 4 * X ^ 7
  have hB_Fnt : B * p1Fnt =
      -(P ^ 2 * Q * V ^ 2 * X ^ 4 + P * Q ^ 2 * V ^ 2 * X ^ 4 +
        P ^ 2 * Q ^ 2 * V ^ 2 * X ^ 5 + 2 * P ^ 2 * Q ^ 2 * V ^ 3 * X ^ 5 +
        P * Q ^ 3 * V ^ 3 * X ^ 5 + 2 * P ^ 2 * Q ^ 3 * V ^ 3 * X ^ 6 +
        P ^ 2 * Q ^ 3 * V ^ 4 * X ^ 6 + P ^ 2 * Q ^ 4 * V ^ 4 * X ^ 7) := by
    linear_combination -(1 - P * Q * V * X ^ 2 - P * Q ^ 2 * V * X ^ 3) * hFnt1 -
      (P * Q ^ 2 * V * X ^ 3 + P ^ 2 * Q ^ 2 * V ^ 2 * X ^ 4 + P ^ 2 * Q ^ 3 * V ^ 2 * X ^ 5) * hG2
  linear_combination B * hA + (U * Q * V * X + U ^ 2) * hB_Fnt

/-! ### Rational generating function for $P_2$-avoiding king permutations (Theorem 4) -/

/-- Valid split `(k, π)` on `Fin m`: the prefix `π(0..k-1)` is strictly increasing with gaps
at least `2`, and the nonempty suffix `π(k..m-1)` is king and avoids `123` and `132` (every
entry has at most one larger entry to its right). -/
private def ValidLR {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) : Prop :=
  (∀ i j : Fin m, i.val < j.val → j.val < k.val → (π i : ℕ) + 2 ≤ π j) ∧
  (∀ i j : Fin m, k.val ≤ i.val → (j : ℕ) = i + 1 →
    (π i : ℕ) + 1 ≠ π j ∧ (π j : ℕ) + 1 ≠ π i) ∧
  (∀ i a b : Fin m, k.val ≤ i.val → i < a → a < b → ¬ (π i < π a ∧ π i < π b))

private def ascR {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m =>
    k.val ≤ i.val ∧ ∃ j : Fin m, (j : ℕ) = i + 1 ∧ π i < π j).card

private def desR {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m =>
    k.val ≤ i.val ∧ ∃ j : Fin m, (j : ℕ) = i + 1 ∧ π j < π i).card

private def rmaxR {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m =>
    k.val ≤ i.val ∧ ∀ j : Fin m, i < j → π j < π i).card

private noncomputable def wP2 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 ^ (k.val + ascR k π) * MvPolynomial.X 1 ^ desR k π *
    MvPolynomial.X 2 ^ k.val * MvPolynomial.X 3 ^ rmaxR k π

open Classical in
private noncomputable def p2A : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun m =>
    if m = 0 then 0
    else ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) => ValidLR x.1 x.2),
      wP2 x.1 x.2

open Classical in
private noncomputable def p2B : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun m =>
    if h : m = 0 then 0
    else ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
      ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ)), wP2 x.1 x.2

open Classical in
private noncomputable def p2C : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun m =>
    if m = 0 then 0
    else ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
      ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m), wP2 x.1 x.2

open Classical in
private noncomputable def p2D : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun m =>
    if h : m = 0 then 0
    else ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
      ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ) ∧
        (x.2 x.1 : ℕ) + 1 ≠ m), wP2 x.1 x.2

open Classical in
private noncomputable def p2D1 : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
  PowerSeries.mk fun m =>
    if h : m < 3 then 0
    else ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
      ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ) ∧
        (x.2 x.1 : ℕ) + 1 ≠ m ∧ (x.2.symm ⟨m - 2, by omega⟩ : ℕ) < x.1.val), wP2 x.1 x.2

/-! #### Inserting `m` at position `k` -/

private noncomputable def insertTopAt {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun i => if h1 : i.val < k.val then ⟨(π ⟨i.val, by omega⟩ : ℕ), by omega⟩
      else if h2 : i.val = k.val then ⟨m, by omega⟩
      else ⟨(π ⟨i.val - 1, by omega⟩ : ℕ), by omega⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      split_ifs at hv <;> dsimp only at hv
      · have := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at this; exact Fin.ext this
      · have := (π ⟨i.val, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at this; exact Fin.ext (by omega)
      · have := (π ⟨j.val, by omega⟩).isLt; omega
      · exact Fin.ext (by omega)
      · have := (π ⟨j.val - 1, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at this; exact Fin.ext (by omega)
      · have := (π ⟨i.val - 1, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv))
        dsimp only at this; exact Fin.ext (by omega))

private theorem insertTopAt_val {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) :
    (insertTopAt k π i : ℕ) =
      if h1 : i.val < k.val then (π ⟨i.val, by omega⟩ : ℕ)
      else if h2 : i.val = k.val then m
      else (π ⟨i.val - 1, by omega⟩ : ℕ) := by
  simp only [insertTopAt, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem insertTopAt_val_lt {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : i.val < k.val) :
    (insertTopAt k π i : ℕ) = (π ⟨i.val, by omega⟩ : ℕ) := by
  rw [insertTopAt_val, dite_eq_left_of_eq_true (eq_true hi)]

private theorem insertTopAt_val_eq {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : i.val = k.val) :
    (insertTopAt k π i : ℕ) = m := by
  rw [insertTopAt_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hi)]

private theorem insertTopAt_val_gt {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : k.val < i.val) :
    (insertTopAt k π i : ℕ) = (π ⟨i.val - 1, by omega⟩ : ℕ) := by
  rw [insertTopAt_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem insertTopAt_symm_top {m : ℕ} (k : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    (insertTopAt k π).symm ⟨m, by omega⟩ = k := by
  apply (insertTopAt k π).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [insertTopAt_val]
  dsimp only
  split_ifs <;> omega

private theorem insertTopAt_injective {m : ℕ} (k : Fin (m + 1)) :
    Function.Injective (insertTopAt k) := by
  intro π₁ π₂ h
  apply Equiv.ext; intro i
  by_cases hi : i.val < k.val
  · have hv := congrArg (fun f => (f ⟨i.val, by omega⟩ : ℕ)) h
    rw [insertTopAt_val_lt _ _ _ hi, insertTopAt_val_lt _ _ _ hi] at hv
    exact Fin.ext hv
  · have hv := congrArg (fun f => (f ⟨i.val + 1, by omega⟩ : ℕ)) h
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      insertTopAt_val_gt _ _ _ (by dsimp only; omega)] at hv
    have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rw [h1] at hv; exact Fin.ext hv

private theorem exists_insertTopAt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    ∃ π : Equiv.Perm (Fin m), insertTopAt (σ.symm ⟨m, by omega⟩) π = σ := by
  let k := σ.symm ⟨m, by omega⟩
  have hlt (i : Fin m) :
      (if i.val < k.val then (σ ⟨i.val, by omega⟩ : ℕ)
       else (σ ⟨i.val + 1, by omega⟩ : ℕ)) < m := by
    split_ifs with hi
    · have hne : σ ⟨i.val, by omega⟩ ≠ ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val (σ.injective (e.trans (σ.apply_symm_apply _).symm))
        dsimp only at this; omega
      have h1 := (σ ⟨i.val, by omega⟩).isLt
      have : (σ ⟨i.val, by omega⟩ : ℕ) ≠ m := fun e => hne (Fin.ext e)
      omega
    · have hne : σ ⟨i.val + 1, by omega⟩ ≠ ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val (σ.injective (e.trans (σ.apply_symm_apply _).symm))
        dsimp only at this; omega
      have h1 := (σ ⟨i.val + 1, by omega⟩).isLt
      have : (σ ⟨i.val + 1, by omega⟩ : ℕ) ≠ m := fun e => hne (Fin.ext e)
      omega
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective
    (fun i => ⟨if i.val < k.val then (σ ⟨i.val, by omega⟩ : ℕ)
      else (σ ⟨i.val + 1, by omega⟩ : ℕ), hlt i⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij; dsimp only at hv
      split_ifs at hv
      · have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this; exact Fin.ext this
      · have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this; omega
      · have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this; omega
      · have := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at this
        exact Fin.ext (by omega))
  refine ⟨π, ?_⟩
  apply Equiv.ext; intro i; apply Fin.ext
  rw [insertTopAt_val]
  split_ifs with h1 h2
  · dsimp only [π, Equiv.ofBijective_apply]
    change (if i.val < k.val then (σ ⟨i.val, by omega⟩ : ℕ) else _) = _
    split_ifs
    · rfl
    · omega
  · have hieq : i = k := Fin.ext h2
    rw [hieq]; exact (congrArg Fin.val (σ.apply_symm_apply ⟨m, by omega⟩)).symm
  · dsimp only [π, Equiv.ofBijective_apply]
    simp only [show ¬ (i.val - 1 < k.val) by omega, ↓reduceIte]
    congr 2; apply Fin.ext; dsimp only; omega

/-! #### Step 0: Bijection between $K_{m+1}(P_2)$ and `p2D` on `Fin m` -/

private theorem p2_prefix_inc {n : ℕ} {σ : Equiv.Perm (Fin n)} (h0 : 0 < n)
    (hk : IsKingPerm σ) (hno : ¬ ContainsFlatPOPBelow σ 1) :
    let k := σ.symm ⟨n - 1, by omega⟩
    ∀ i j : Fin n, i.val < j.val → j.val < k.val → (σ i : ℕ) + 2 ≤ σ j := by
  intro k
  have hklt : k.val < n := k.isLt
  -- First prove σ is strictly increasing on {0..k-1}: if not, take the first descent!
  have hinc : ∀ i : Fin n, ∀ h : i.val + 1 < k.val,
      σ i < σ ⟨i.val + 1, lt_trans h k.isLt⟩ := by
    by_contra hall
    push Not at hall
    obtain ⟨i₀, hi₀k, hle⟩ := hall
    -- Take the least i < k - 1 with σ (i + 1) < σ i
    let S := Finset.univ.filter fun i : Fin n =>
      ∃ h : i.val + 1 < k.val, σ ⟨i.val + 1, lt_trans h k.isLt⟩ < σ i
    have hneS : S.Nonempty := by
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀k, ?_⟩⟩
      exact lt_of_le_of_ne hle (fun e => by
        have := congrArg Fin.val (σ.injective e); dsimp only at this; omega)
    let i := S.min' hneS
    have hilt : i.val < n := i.isLt
    have hiS : i ∈ S := Finset.min'_mem S hneS
    obtain ⟨hik, hdesc⟩ := (Finset.mem_filter.mp hiS).2
    have hprev : ∀ j : Fin n, ∀ hj : j.val < i.val, σ j < σ ⟨j.val + 1, by omega⟩ := by
      intro j hj
      by_contra hge; push Not at hge
      have hlt : σ ⟨j.val + 1, by omega⟩ < σ j := lt_of_le_of_ne hge (fun e => by
        have := congrArg Fin.val (σ.injective e); dsimp only at this; omega)
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩
      have := Finset.min'_le S j hjS
      change i.val ≤ j.val at this; omega
    -- Therefore σ 0 < σ 1 < ... < σ i!
    have hmono : ∀ a b : Fin n, a.val < b.val → b.val ≤ i.val → σ a < σ b := by
      intro a b hab hbi
      have : ∀ d, ∀ x : Fin n, ∀ hxd : x.val + d ≤ i.val, d ≥ 1 →
          σ x < σ ⟨x.val + d, by omega⟩ := by
        intro d; induction d with
        | zero => intro _ _ hd; omega
        | succ d ih =>
          intro x hxd _
          by_cases hd0 : d = 0
          · subst hd0; exact hprev x (by omega)
          · exact (ih x (by omega) (by omega)).trans (hprev ⟨x.val + d,
              by omega⟩ (by dsimp only; omega))
      convert this (b.val - a.val) a (by omega) (by omega) using 2
      apply Fin.ext; dsimp only; omega
    -- Now consider v = σ (i + 1) + 1. Since σ (i + 1) < σ i < n - 1, v < n - 1!
    have hσilt : (σ i : ℕ) < n - 1 := by
      have h1 := (σ i).isLt
      have hne : (σ i : ℕ) ≠ n - 1 := fun e => by
        have : i = k := σ.injective (Fin.ext (by
          rw [e]; exact (congrArg Fin.val (σ.apply_symm_apply ⟨n - 1, by omega⟩)).symm))
        have := congrArg Fin.val this; omega
      omega
    have hvlt : (σ ⟨i.val + 1, by omega⟩ : ℕ) + 1 < n - 1 := by
      rw [Fin.lt_def] at hdesc
      have hadj := (hk i ⟨i.val + 1, by omega⟩ rfl).2
      omega
    -- Where is p = σ.symm (σ (i + 1) + 1)?
    let p := σ.symm ⟨(σ ⟨i.val + 1, by omega⟩ : ℕ) + 1, by omega⟩
    have hpval : (σ p : ℕ) = (σ ⟨i.val + 1, by omega⟩ : ℕ) + 1 :=
      congrArg Fin.val (σ.apply_symm_apply _)
    have hpne_i1 : p.val ≠ i.val + 1 := fun e => by
      have : σ p = σ ⟨i.val + 1, by omega⟩ := congrArg σ (Fin.ext e)
      have := congrArg Fin.val this; omega
    have hpne_k : p.val ≠ k.val := fun e => by
      have : σ p = ⟨n - 1, by omega⟩ := by
        rw [show p = k from Fin.ext e]; exact σ.apply_symm_apply _
      have := congrArg Fin.val this; dsimp only at this; omega
    by_cases hpgt : i.val + 1 < p.val
    · -- Then i < i + 1 < min(p, k) < max(p, k) witnesses P_2!
      have mkP2 {a b : Fin n} (h1 : (⟨i.val + 1, by omega⟩ : Fin n) < a) (h2 : a < b)
          (hsa : σ ⟨i.val + 1, by omega⟩ < σ a) (hsb : σ ⟨i.val + 1, by omega⟩ < σ b) :
          ContainsFlatPOPBelow σ 1 := by
        refine ⟨OrderEmbedding.ofStrictMono ![i, ⟨i.val + 1, by omega⟩, a, b] ?_, ?_⟩
        · intro u v huv
          have h01 : i < ⟨i.val + 1, by omega⟩ := by rw [Fin.lt_def]; dsimp only; omega
          fin_cases u <;> fin_cases v <;>
            simp only [Fin.isValue] at * <;>
            first | exact h01 | exact h1 | exact h2 | exact h01.trans h1 | exact h1.trans h2 |
              exact (h01.trans h1).trans h2 | exact absurd huv (by decide)
        · intro m hm
          fin_cases m
          · exact hdesc
          · exact absurd rfl hm
          · exact hsa
          · exact hsb
      have hsp : σ ⟨i.val + 1, by omega⟩ < σ p := by rw [Fin.lt_def, hpval]; omega
      have hsk : σ ⟨i.val + 1, by omega⟩ < σ k := by
        rw [Fin.lt_def, congrArg Fin.val (σ.apply_symm_apply _)]; dsimp only; omega
      rcases lt_or_gt_of_ne (fun e => hpne_k (congrArg Fin.val e)) with hpk | hkp
      · exact hno (mkP2 hpgt hpk hsp hsk)
      · exact hno (mkP2 hik hkp hsk hsp)
    · -- So p ≤ i! Since σ 0 < ... < σ i is strictly increasing, σ p ≤ σ i.
      -- Actually p < i (since σ p = σ (i+1) + 1 ≠ σ i by king condition!).
      have hpne_i : p.val ≠ i.val := fun e => by
        have : σ p = σ i := congrArg σ (Fin.ext e)
        have := congrArg Fin.val this
        exact (hk i ⟨i.val + 1, by omega⟩ rfl).2 (by omega)
      have hple : p.val < i.val := by omega
      -- Now look at ALL values in {σ (i + 1) + 1, ..., n - 2}!
      -- Wait: every value v with σ (i + 1) < v < n - 1 must appear at position < i + 1
      -- (otherwise i, i + 1, pos(v), k forms P_2!).
      have hall_left (v : Fin n) (hv1 : σ ⟨i.val + 1, by omega⟩ < v) (hv2 : (v : ℕ) < n - 1) :
          (σ.symm v : ℕ) ≤ i.val := by
        by_contra hgt; push Not at hgt
        have hne1 : (σ.symm v : ℕ) ≠ i.val + 1 := fun e => by
          have : σ ⟨i.val + 1, by omega⟩ = v := by
            rw [← show σ.symm v = ⟨i.val + 1, by omega⟩ from Fin.ext e]; exact σ.apply_symm_apply v
          exact hv1.ne this
        have hnek : (σ.symm v : ℕ) ≠ k.val := fun e => by
          have h1 := σ.apply_symm_apply v
          rw [show σ.symm v = k from Fin.ext e] at h1
          have h2 := σ.apply_symm_apply ⟨n - 1, by omega⟩
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        have mkP2 {a b : Fin n} (h1 : (⟨i.val + 1, by omega⟩ : Fin n) < a) (h2 : a < b)
            (hsa : σ ⟨i.val + 1, by omega⟩ < σ a) (hsb : σ ⟨i.val + 1, by omega⟩ < σ b) :
            ContainsFlatPOPBelow σ 1 := by
          refine ⟨OrderEmbedding.ofStrictMono ![i, ⟨i.val + 1, by omega⟩, a, b] ?_, ?_⟩
          · intro u v' huv
            have h01 : i < ⟨i.val + 1, by omega⟩ := by rw [Fin.lt_def]; dsimp only; omega
            fin_cases u <;> fin_cases v' <;>
              simp only [Fin.isValue] at * <;>
              first | exact h01 | exact h1 | exact h2 | exact h01.trans h1 | exact h1.trans h2 |
                exact (h01.trans h1).trans h2 | exact absurd huv (by decide)
          · intro m hm
            fin_cases m
            · exact hdesc
            · exact absurd rfl hm
            · exact hsa
            · exact hsb
        have hsv : σ ⟨i.val + 1, by omega⟩ < σ (σ.symm v) := by simpa using hv1
        have hsk : σ ⟨i.val + 1, by omega⟩ < σ k := by
          rw [Fin.lt_def, congrArg Fin.val (σ.apply_symm_apply _)]; dsimp only; omega
        rcases lt_or_gt_of_ne (fun e => hnek (congrArg Fin.val e)) with hvk | hkv
        · exact hno (mkP2 (by rw [Fin.lt_def]; dsimp only; omega) hvk hsv hsk)
        · exact hno (mkP2 hik hkv hsk hsv)
      -- In particular, v1 = σ i - 1 (which is > σ (i + 1) since σ i ≥ σ (i + 1) + 2!)
      -- and v2 = σ i are BOTH in {0..i}, so since σ is strictly increasing on {0..i},
      -- σ.symm (σ i - 1) MUST be i - 1, contradicting IsKingPerm at (i - 1, i)!
      have hσige : (σ ⟨i.val + 1, by omega⟩ : ℕ) + 2 ≤ σ i := by
        rw [Fin.lt_def] at hdesc
        have hadj := (hk i ⟨i.val + 1, by omega⟩ rfl).2; omega
      let q := σ.symm ⟨(σ i : ℕ) - 1, by omega⟩
      have hqval : (σ q : ℕ) = (σ i : ℕ) - 1 := congrArg Fin.val (σ.apply_symm_apply _)
      have hqle : q.val ≤ i.val := hall_left ⟨(σ i : ℕ) - 1, by omega⟩
        (by rw [Fin.lt_def]; dsimp only; omega) (by dsimp only; omega)
      have hqlt : q.val < i.val := by
        have hne : q.val ≠ i.val := fun e => by
          have := congrArg Fin.val (congrArg σ (Fin.ext e : q = i)); omega
        omega
      have hqeq : q.val + 1 = i.val := by
        by_contra hne
        have hlt1 : q.val + 1 < i.val := by omega
        have h1 := hmono q ⟨q.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have h2 := hmono ⟨q.val + 1, by omega⟩ i (by dsimp only; omega) le_rfl
        rw [Fin.lt_def] at h1 h2; omega
      exact (hk q i (by omega)).1 (by omega)
  -- Now upgrade strict monotonicity on {0..k-1} to gaps ≥ 2 using IsKingPerm!
  intro i j hij hjk
  have step (r : Fin n) (hr : r.val + 1 < k.val) :
      (σ r : ℕ) + 2 ≤ σ ⟨r.val + 1, by have := k.isLt; omega⟩ := by
    have hlt := hinc r hr
    rw [Fin.lt_def] at hlt
    have hadj := (hk r ⟨r.val + 1, by have := k.isLt; omega⟩ rfl).1
    omega
  have : ∀ d, ∀ x : Fin n, ∀ h : x.val + d < k.val, d ≥ 1 →
      (σ x : ℕ) + 2 ≤ σ ⟨x.val + d, lt_trans h k.isLt⟩ := by
    intro d; induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro x hxd _
      by_cases hd0 : d = 0
      · subst hd0; exact step x (by omega)
      · have h1 := ih x (by omega) (by omega)
        have h2 := step ⟨x.val + d, lt_trans (by omega) k.isLt⟩ (by dsimp only; omega)
        dsimp only at h2
        have h3 : (⟨x.val + d + 1, lt_trans (by omega) k.isLt⟩ : Fin n) =
            ⟨x.val + (d + 1), lt_trans hxd k.isLt⟩ := Fin.ext (by dsimp only; omega)
        rw [h3] at h2; omega
  have hres := this (j.val - i.val) i (by omega) (by omega)
  have hjeq : (⟨i.val + (j.val - i.val), lt_trans (by omega) k.isLt⟩ : Fin n) = j :=
    Fin.ext (by dsimp only; omega)
  rw [hjeq] at hres; exact hres

private theorem king_noP2_iff_insertTopAt {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    (IsKingPerm (insertTopAt ⟨k.val, by omega⟩ π) ∧
      ¬ ContainsFlatPOPBelow (insertTopAt ⟨k.val, by omega⟩ π) 1) ↔
    (ValidLR k π ∧ k.val ≤ (π.symm ⟨m - 1, by have := k.isLt; omega⟩ : ℕ) ∧ (π k : ℕ) + 1 ≠ m) := by
  have hklt : k.val < m := k.isLt
  let σ := insertTopAt ⟨k.val, by omega⟩ π
  have hσk : (σ ⟨k.val, by omega⟩ : ℕ) = m := insertTopAt_val_eq _ _ _ rfl
  have hσlt (i : Fin m) (hi : i.val < k.val) : (σ ⟨i.val, by omega⟩ : ℕ) = π i :=
    insertTopAt_val_lt _ _ _ hi
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  constructor
  · rintro ⟨hk, hno⟩
    have hsymm : σ.symm ⟨m + 1 - 1, by omega⟩ = ⟨k.val, by omega⟩ := insertTopAt_symm_top _ _
    have hL : ∀ i j : Fin m, i.val < j.val → j.val < k.val → (π i : ℕ) + 2 ≤ π j := by
      intro i j hij hjk
      have := p2_prefix_inc (by omega) hk hno ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (by dsimp only; omega) (by rw [hsymm]; dsimp only; omega)
      change (σ ⟨i.val, by omega⟩ : ℕ) + 2 ≤ (σ ⟨j.val, by omega⟩ : ℕ) at this
      rw [hσlt i (by omega), hσlt j hjk] at this; exact this
    have hRking : ∀ i j : Fin m, k.val ≤ i.val → (j : ℕ) = i + 1 →
        (π i : ℕ) + 1 ≠ π j ∧ (π j : ℕ) + 1 ≠ π i := by
      intro i j hi hij
      have := hk ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
      change (σ ⟨i.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨j.val + 1, by omega⟩ : ℕ) ∧
        (σ ⟨j.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨i.val + 1, by omega⟩ : ℕ) at this
      rw [hσge i hi, hσge j (by omega)] at this; exact this
    have hRno : ∀ i a b : Fin m, k.val ≤ i.val → i < a → a < b → ¬ (π i < π a ∧ π i < π b) := by
      rintro i a b hi hia hab ⟨h1, h2⟩
      rw [Fin.lt_def] at hia hab h1 h2
      refine hno ⟨OrderEmbedding.ofStrictMono
        ![⟨k.val, by omega⟩, ⟨i.val + 1, by omega⟩, ⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩]
        ?_, ?_⟩
      · intro u v huv
        have h01 : (⟨k.val, by omega⟩ : Fin (m + 1)) < ⟨i.val + 1, by omega⟩ := by
          rw [Fin.lt_def]; dsimp only; omega
        have h12 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) < ⟨a.val + 1, by omega⟩ := by
          rw [Fin.lt_def]; dsimp only; omega
        have h23 : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) < ⟨b.val + 1, by omega⟩ := by
          rw [Fin.lt_def]; dsimp only; omega
        fin_cases u <;> fin_cases v <;>
          simp only [Fin.isValue] at * <;>
          first | exact h01 | exact h12 | exact h23 | exact h01.trans h12 | exact h12.trans h23 |
            exact (h01.trans h12).trans h23 | exact absurd huv (by decide)
      · intro r hr
        fin_cases r
        · change σ ⟨i.val + 1, by omega⟩ < σ ⟨k.val, by omega⟩
          rw [Fin.lt_def, hσge i hi, hσk]; exact (π i).isLt
        · exact absurd rfl hr
        · change σ ⟨i.val + 1, by omega⟩ < σ ⟨a.val + 1, by omega⟩
          rw [Fin.lt_def, hσge i hi, hσge a (by omega)]; exact h1
        · change σ ⟨i.val + 1, by omega⟩ < σ ⟨b.val + 1, by omega⟩
          rw [Fin.lt_def, hσge i hi, hσge b (by omega)]; exact h2
    have htopR : k.val ≤ (π.symm ⟨m - 1, by omega⟩ : ℕ) := by
      by_contra hlt; push Not at hlt
      -- If m - 1 is at position p < k, then since L is strictly increasing, p = k - 1!
      let p := π.symm ⟨m - 1, by omega⟩
      have hpval : (π p : ℕ) = m - 1 := congrArg Fin.val (π.apply_symm_apply _)
      have hpeq : p.val + 1 = k.val := by
        by_contra hne
        have := hL p ⟨p.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have := (π ⟨p.val + 1, by omega⟩).isLt; omega
      have := (hk ⟨p.val, by omega⟩ ⟨k.val, by omega⟩ (by dsimp only; omega)).1
      rw [hσlt p hlt, hσk, hpval] at this; omega
    have hR0 : (π k : ℕ) + 1 ≠ m := by
      have := (hk ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl).2
      rw [hσk, hσge k le_rfl] at this; exact this
    exact ⟨⟨hL, hRking, hRno⟩, htopR, hR0⟩
  · rintro ⟨⟨hL, hRking, hRno⟩, htopR, hR0⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      by_cases hi1 : i.val + 1 < k.val
      · have h1 := hL ⟨i.val, by omega⟩ ⟨j.val,
          by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [insertTopAt_val_lt _ _ i (by dsimp only; omega),
          insertTopAt_val_lt _ _ j (by dsimp only; omega)]; omega
      · by_cases hi2 : i.val + 1 = k.val
        · rw [insertTopAt_val_eq _ _ j (by dsimp only; omega),
            insertTopAt_val_lt _ _ i (by dsimp only; omega)]
          have hne' : (π ⟨i.val, by omega⟩ : ℕ) + 1 ≠ m := fun e => by
            have : π.symm ⟨m - 1, by omega⟩ = ⟨i.val, by omega⟩ :=
              π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
            have := congrArg Fin.val this; dsimp only at this; omega
          have := (π ⟨i.val, by omega⟩).isLt; omega
        · by_cases hi3 : i.val = k.val
          · rw [insertTopAt_val_eq _ _ i (by dsimp only; omega),
              insertTopAt_val_gt _ _ j (by dsimp only; omega)]
            have hjeq : (⟨j.val - 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
            rw [hjeq]; have := (π k).isLt; omega
          · have := hRking ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
              (by dsimp only; omega)
            rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
              insertTopAt_val_gt _ _ j (by dsimp only; omega)]
            exact this
    · rintro ⟨f, hf⟩
      have h01 := f.strictMono (by decide : (0 : Fin 4) < 1)
      have h12 := f.strictMono (by decide : (1 : Fin 4) < 2)
      have h23 := f.strictMono (by decide : (2 : Fin 4) < 3)
      have hv0 := hf 0 (by decide); have hv2 := hf 2 (by decide); have hv3 := hf 3 (by decide)
      rw [Fin.lt_def] at h01 h12 h23 hv0 hv2 hv3
      by_cases hf1 : (f 1 : ℕ) < k.val
      · have h1 := hL ⟨(f 0 : ℕ), by omega⟩ ⟨(f 1 : ℕ), by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega)
        rw [insertTopAt_val_lt _ _ (f 0) (by dsimp only; omega),
          insertTopAt_val_lt _ _ (f 1) (by dsimp only; omega)] at hv0
        omega
      · by_cases hf1k : (f 1 : ℕ) = k.val
        · rw [insertTopAt_val_eq _ _ (f 1) (by dsimp only; omega)] at hv0
          have := (σ (f 0)).isLt; omega
        · rw [insertTopAt_val_gt _ _ (f 1) (by dsimp only; omega),
            insertTopAt_val_gt _ _ (f 2) (by dsimp only; omega)] at hv2
          rw [insertTopAt_val_gt _ _ (f 1) (by dsimp only; omega),
            insertTopAt_val_gt _ _ (f 3) (by dsimp only; omega)] at hv3
          exact hRno ⟨(f 1 : ℕ) - 1, by omega⟩ ⟨(f 2 : ℕ) - 1, by omega⟩ ⟨(f 3 : ℕ) - 1, by omega⟩
            (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
            (by rw [Fin.lt_def]; dsimp only; omega)
            ⟨by rw [Fin.lt_def]; exact hv2, by rw [Fin.lt_def]; exact hv3⟩

private theorem stats_insertTopAt_D {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (hL : ∀ i j : Fin m, i.val < j.val → j.val < k.val → (π i : ℕ) + 2 ≤ π j) :
    let σ := insertTopAt ⟨k.val, by omega⟩ π
    permAscentCount σ = k.val + ascR k π ∧
    permDescentCount σ = 1 + desR k π ∧
    permLeftToRightMaxCount σ = k.val + 1 ∧
    permRightToLeftMaxCount σ = 1 + rmaxR k π := by
  classical
  intro σ
  have hklt : k.val < m := k.isLt
  have hσk : (σ ⟨k.val, by omega⟩ : ℕ) = m := insertTopAt_val_eq _ _ _ rfl
  have hσlt (i : Fin m) (hi : i.val < k.val) : (σ ⟨i.val, by omega⟩ : ℕ) = π i :=
    insertTopAt_val_lt _ _ _ hi
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  have hLinc (i : Fin (m + 1)) (hi : i.val < k.val) : σ i < σ ⟨i.val + 1, by omega⟩ := by
    rw [Fin.lt_def]
    by_cases h1 : i.val + 1 < k.val
    · have := hL ⟨i.val, by omega⟩ ⟨i.val + 1,
        by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [insertTopAt_val_lt _ _ i (by dsimp only; omega),
        insertTopAt_val_lt _ _ ⟨i.val + 1, by omega⟩ (by dsimp only; omega)]
      dsimp only; omega
    · rw [insertTopAt_val_eq _ _ ⟨i.val + 1, by omega⟩ (by dsimp only; omega),
        insertTopAt_val_lt _ _ i (by dsimp only; omega)]
      exact (π ⟨i.val, by omega⟩).isLt
  have hkdesc : σ ⟨k.val + 1, by omega⟩ < σ ⟨k.val, by omega⟩ := by
    rw [Fin.lt_def, hσk, hσge k le_rfl]; exact (π k).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ascents: every i < k is an ascent, i = k is not, i > k matches ascR
    unfold permAscentCount ascR
    let F := Finset.univ.filter fun i : Fin (m + 1) => ∃ j : Fin (m + 1),
      (j : ℕ) = i + 1 ∧ σ i < σ j
    rw [← Finset.card_filter_add_card_filter_not (fun i : Fin (m + 1) => i.val < k.val) (s := F)]
    congr 1
    · refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h =>
          Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩)).trans (by simp)
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨⟨i.val + 1, by omega⟩, rfl, hLinc ⟨i.val, by omega⟩ i.isLt⟩, i.isLt⟩
    · refine Finset.card_bij (fun i hi =>
        (⟨i.val - 1, by
          have h1 := (Finset.mem_filter.mp hi).2
          have hF := (Finset.mem_filter.mp hi).1
          have hne : i.val ≠ k.val := fun e => by
            obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.mp hF).2
            have hieq : i = ⟨k.val, by omega⟩ := Fin.ext e
            rw [hieq, Fin.lt_def, hσk] at hlt
            have := (σ j).isLt; omega
          omega⟩ : Fin m)) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        have hF := (Finset.mem_filter.mp hi).1
        obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.mp hF).2
        have hne : i.val ≠ k.val := fun e => by
          have hieq : i = ⟨k.val, by omega⟩ := Fin.ext e
          rw [hieq, Fin.lt_def, hσk] at hlt; have := (σ j).isLt; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
        rw [Fin.lt_def] at hlt ⊢
        rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
          insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hlt
        exact hlt
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hne1 : i₁.val ≠ k.val := fun e => by
          obtain ⟨j, _, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
          rw [show i₁ = ⟨k.val, by omega⟩ from Fin.ext e, Fin.lt_def, hσk] at hlt
          have := (σ j).isLt; omega
        have hne2 : i₂.val ≠ k.val := fun e => by
          obtain ⟨j, _, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
          rw [show i₂ = ⟨k.val, by omega⟩ from Fin.ext e, Fin.lt_def, hσk] at hlt
          have := (σ j).isLt; omega
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro i hi
        obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩, by omega⟩
        rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
  · -- descents: no i < k is a descent, i = k is a descent, i > k matches desR
    unfold permDescentCount desR
    let F := Finset.univ.filter fun i : Fin (m + 1) => ∃ j : Fin (m + 1),
      (j : ℕ) = i + 1 ∧ σ j < σ i
    have hmemk : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k.val + 1, by omega⟩, rfl, hkdesc⟩
    rw [show F.card = 1 + (F.erase ⟨k.val, by omega⟩).card by
      rw [add_comm 1, Finset.card_erase_add_one hmemk]]
    congr 1
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hne := (Finset.mem_erase.mp hi).1
        have hF := (Finset.mem_erase.mp hi).2
        have hge : k.val < i.val := by
          by_contra hle; push Not at hle
          have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
          obtain ⟨j, hj, hdesc⟩ := (Finset.mem_filter.mp hF).2
          have hjeq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hj
          rw [hjeq] at hdesc; exact (hLinc i hlt).asymm hdesc
        omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hF := (Finset.mem_erase.mp hi).2
      have hgt : k.val < i.val := by
        by_contra hle; push Not at hle
        have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
        obtain ⟨j, hj, hdesc⟩ := (Finset.mem_filter.mp hF).2
        rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext hj] at hdesc
        exact (hLinc i hlt).asymm hdesc
      obtain ⟨j, hj, hdesc⟩ := (Finset.mem_filter.mp hF).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def] at hdesc ⊢
      rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hdesc
      exact hdesc
    · intro i₁ hi₁ i₂ hi₂ h
      have hgt (i : Fin (m + 1)) (hi : i ∈ F.erase ⟨k.val, by omega⟩) : k.val < i.val := by
        have hne := (Finset.mem_erase.mp hi).1; have hF := (Finset.mem_erase.mp hi).2
        by_contra hle; push Not at hle
        have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
        obtain ⟨j, hj, hdesc⟩ := (Finset.mem_filter.mp hF).2
        rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext hj] at hdesc
        exact (hLinc i hlt).asymm hdesc
      have h1 := hgt i₁ hi₁; have h2 := hgt i₂ hi₂
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, j, hj, hdesc⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hdesc
  · -- lmax: exactly {0, ..., k}!
    unfold permLeftToRightMaxCount
    refine (Finset.card_bij (fun i hi =>
      (⟨i.val, by
        by_contra hge; push Not at hge
        have hlt := (Finset.mem_filter.mp hi).2 ⟨k.val,
          by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
        rw [Fin.lt_def, hσk] at hlt; have := (σ i).isLt; omega⟩ : Fin (k.val + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩)).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rw [Fin.lt_def] at hj ⊢
    dsimp only at hj
    have hilt : i.val < k.val + 1 := i.isLt
    by_cases hik : i.val = k.val
    · have hi' : (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨k.val, by omega⟩ := Fin.ext hik
      rw [hi', hσk]
      have hne : (σ j : ℕ) ≠ m := fun e => by
        have : j.val = k.val := congrArg Fin.val (σ.injective (Fin.ext (e.trans hσk.symm)))
        omega
      have := (σ j).isLt; omega
    · have := hL ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [insertTopAt_val_lt _ _ j (by dsimp only; omega),
        insertTopAt_val_lt _ _ ⟨i.val, by omega⟩ (by dsimp only; omega)]
      dsimp only; omega
  · -- rmax: k itself plus rmaxR k π!
    unfold permRightToLeftMaxCount rmaxR
    let F := Finset.univ.filter fun i : Fin (m + 1) => ∀ j : Fin (m + 1), i < j → σ j < σ i
    have hmemk : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj; rw [Fin.lt_def, hσk]
      rw [Fin.lt_def] at hj; dsimp only at hj
      have hne : (σ j : ℕ) ≠ m := fun e => by
        have : j.val = k.val := congrArg Fin.val (σ.injective (Fin.ext (e.trans hσk.symm)))
        omega
      have := (σ j).isLt; omega
    rw [show F.card = 1 + (F.erase ⟨k.val, by omega⟩).card by
      rw [add_comm 1, Finset.card_erase_add_one hmemk]]
    congr 1
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hne := (Finset.mem_erase.mp hi).1; have hF := (Finset.mem_erase.mp hi).2
        have hgt : k.val < i.val := by
          by_contra hle; push Not at hle
          have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
          have hσlt' := (Finset.mem_filter.mp hF).2 ⟨k.val, by omega⟩
            (by rw [Fin.lt_def]; dsimp only; omega)
          rw [Fin.lt_def, hσk] at hσlt'; have := (σ i).isLt; omega
        omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1; have hF := (Finset.mem_erase.mp hi).2
      have hgt : k.val < i.val := by
        by_contra hle; push Not at hle
        have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
        have hσlt' := (Finset.mem_filter.mp hF).2 ⟨k.val, by omega⟩
          (by rw [Fin.lt_def]; dsimp only; omega)
        rw [Fin.lt_def, hσk] at hσlt'; have := (σ i).isLt; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Fin.lt_def] at hj; dsimp only at hj
      have hσlt' := (Finset.mem_filter.mp hF).2 ⟨j.val + 1, by omega⟩
        (by rw [Fin.lt_def]; dsimp only; omega)
      rw [Fin.lt_def] at hσlt' ⊢
      rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)] at hσlt'
      have hjeq : (⟨j.val + 1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
      rw [hjeq] at hσlt'
      exact hσlt'
    · intro i₁ hi₁ i₂ hi₂ h
      have hgt (i : Fin (m + 1)) (hi : i ∈ F.erase ⟨k.val, by omega⟩) : k.val < i.val := by
        have hne := (Finset.mem_erase.mp hi).1; have hF := (Finset.mem_erase.mp hi).2
        by_contra hle; push Not at hle
        have hlt : i.val < k.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
        have hσlt' := (Finset.mem_filter.mp hF).2 ⟨k.val, by omega⟩
          (by rw [Fin.lt_def]; dsimp only; omega)
        rw [Fin.lt_def, hσk] at hσlt'; have := (σ i).isLt; omega
      have h1 := hgt i₁ hi₁; have h2 := hgt i₂ hi₂
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, hrm⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      rw [Fin.lt_def] at hj ⊢; dsimp only at hj
      rw [insertTopAt_val_gt _ _ ⟨i.val + 1, by omega⟩ (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)]
      have hieq : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      rw [hieq]
      exact hrm ⟨j.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)

private theorem kingFlatPOPBelowGF_one_decomp :
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    kingFlatPOPBelowGF 1 = 1 + c (u * v) * x + c (q * u * v) * x * p2D := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kingFlatPOPBelowGF]
  | succ m =>
    cases m with
    | zero =>
      simp only [coeff_kingFlatPOPBelowGF, map_add, PowerSeries.coeff_one, Nat.one_ne_zero,
        ↓reduceIte, zero_add, coeff_C_mul_X, coeff_C_mul_X_mul, Nat.le_refl, Nat.sub_self, p2D,
        PowerSeries.coeff_mk, ↓reduceDIte, mul_zero, add_zero]
      have h1 : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
          IsKingPerm σ ∧ ¬ ContainsFlatPOPBelow σ 1) = {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim σ 1
        · rintro rfl; exact ⟨fun i j hij => by omega,
            fun h => by have := four_le_of_containsFlatPOPBelow h; omega⟩
      rw [h1, Finset.sum_singleton]
      simp [permAscentCount, permDescentCount, permLeftToRightMaxCount, permRightToLeftMaxCount]
    | succ m =>
      simp only [coeff_kingFlatPOPBelowGF, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero,
        ↓reduceIte, zero_add, coeff_C_mul_X, show m + 1 + 1 ≠ 1 by omega, coeff_C_mul_X_mul,
        show 1 ≤ m + 1 + 1 by omega, Nat.add_sub_cancel, p2D, PowerSeries.coeff_mk, ↓reduceDIte]
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun x _ => insertTopAt ⟨x.1.val, by omega⟩ x.2) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (king_noP2_iff_insertTopAt x.1 x.2).mpr hx
      · intro x₁ _ x₂ _ h
        have hk : (⟨x₁.1.val, by omega⟩ : Fin (m + 2)) = ⟨x₂.1.val, by omega⟩ := by
          rw [← insertTopAt_symm_top ⟨x₁.1.val, by omega⟩ x₁.2,
            ← insertTopAt_symm_top ⟨x₂.1.val, by omega⟩ x₂.2, h]
        have hk' : x₁.1 = x₂.1 := Fin.ext (by simpa using congrArg Fin.val hk)
        cases x₁; cases x₂; dsimp only at hk' h; subst hk'
        exact Prod.ext rfl (insertTopAt_injective _ h)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        let k := σ.symm ⟨m + 1, by omega⟩
        have hklt : k.val < m + 1 := by
          by_contra hge; push Not at hge
          have hkeq : k.val = m + 1 := by have := k.isLt; omega
          have hinc := p2_prefix_inc (by omega) hσ.1 hσ.2
          have h0 := hσ.1 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ rfl
          have hbound : ∀ r : Fin (m + 2), r.val ≤ m → 2 * r.val ≤ (σ r : ℕ) := by
            intro r hr
            induction hrv : r.val generalizing r with
            | zero => omega
            | succ d ih =>
              have h1 := ih ⟨d, by omega⟩ (by dsimp only; omega) rfl
              have h2 := hinc ⟨d, by omega⟩ r (by dsimp only; omega) (by omega : r.val < k.val)
              omega
          have hlast := hbound ⟨m, by omega⟩ le_rfl
          dsimp only at hlast
          have hmlt : (σ ⟨m, by omega⟩ : ℕ) < m + 1 := by
            have hne : (σ ⟨m, by omega⟩ : ℕ) ≠ m + 1 := fun e => by
              have h1 : σ ⟨m, by omega⟩ = σ k := Fin.ext (by
                rw [e]; exact (congrArg Fin.val (σ.apply_symm_apply ⟨m + 1, by omega⟩)).symm)
              have := congrArg Fin.val (σ.injective h1); dsimp only at this; omega
            have := (σ ⟨m, by omega⟩).isLt; omega
          have hm0 : m = 0 := by omega
          subst hm0
          have h0val : (σ ⟨0, by omega⟩ : ℕ) = 0 := by omega
          have h1val : (σ ⟨1, by omega⟩ : ℕ) = 1 := by
            have : (⟨1, by omega⟩ : Fin 2) = k := Fin.ext hkeq.symm
            rw [this]; exact congrArg Fin.val (σ.apply_symm_apply ⟨1, by omega⟩)
          have h0' := h0.1; rw [h0val, h1val] at h0'; omega
        obtain ⟨π, hπ⟩ := exists_insertTopAt σ
        have hπ' : insertTopAt ⟨k.val, by omega⟩ π = σ := hπ
        refine ⟨(⟨k.val, hklt⟩, π), ?_, hπ'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hres := (king_noP2_iff_insertTopAt ⟨k.val, hklt⟩ π).mp (by rw [hπ']; exact hσ)
        exact hres
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨hasc, hdes, hl, hr⟩ := stats_insertTopAt_D x.1 x.2 hx.1.1
        simp only [wP2, hasc, hdes, hl, hr, pow_add, pow_one]
        ring

/-! #### Shared bijections for `p2A`, `p2B`, `p2C` -/

private theorem validLR_addTopToL {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    ValidLR ⟨k.val + 1, by omega⟩ (insertTopAt ⟨k.val, by omega⟩ π) ↔
      ValidLR k π ∧ k.val ≤ (π.symm ⟨m - 1, by have := k.isLt; omega⟩ : ℕ) := by
  have hklt : k.val < m := k.isLt
  let σ := insertTopAt ⟨k.val, by omega⟩ π
  have hσk : (σ ⟨k.val, by omega⟩ : ℕ) = m := insertTopAt_val_eq _ _ _ rfl
  have hσlt (i : Fin m) (hi : i.val < k.val) : (σ ⟨i.val, by omega⟩ : ℕ) = π i :=
    insertTopAt_val_lt _ _ _ hi
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  constructor
  · rintro ⟨hL, hRk, hRno⟩
    have hL' : ∀ i j : Fin m, i.val < j.val → j.val < k.val → (π i : ℕ) + 2 ≤ π j := by
      intro i j hij hjk
      have := hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      change (σ ⟨i.val, by omega⟩ : ℕ) + 2 ≤ (σ ⟨j.val, by omega⟩ : ℕ) at this
      rw [hσlt i (by omega), hσlt j hjk] at this; exact this
    have hRk' : ∀ i j : Fin m, k.val ≤ i.val → (j : ℕ) = i + 1 →
        (π i : ℕ) + 1 ≠ π j ∧ (π j : ℕ) + 1 ≠ π i := by
      intro i j hi hij
      have := hRk ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      change (σ ⟨i.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨j.val + 1, by omega⟩ : ℕ) ∧
        (σ ⟨j.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨i.val + 1, by omega⟩ : ℕ) at this
      rw [hσge i hi, hσge j (by omega)] at this; exact this
    have hRno' : ∀ i a b : Fin m, k.val ≤ i.val → i < a → a < b → ¬ (π i < π a ∧ π i < π b) := by
      intro i a b hi hia hab h
      rw [Fin.lt_def] at hia hab
      refine hRno ⟨i.val + 1, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
        (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
        (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
      · change σ ⟨i.val + 1, by omega⟩ < σ ⟨a.val + 1, by omega⟩
        rw [Fin.lt_def, hσge i hi, hσge a (by omega)]; exact h.1
      · change σ ⟨i.val + 1, by omega⟩ < σ ⟨b.val + 1, by omega⟩
        rw [Fin.lt_def, hσge i hi, hσge b (by omega)]; exact h.2
    have htop : k.val ≤ (π.symm ⟨m - 1, by omega⟩ : ℕ) := by
      by_contra hlt; push Not at hlt
      let p := π.symm ⟨m - 1, by omega⟩
      have := hL ⟨p.val, by omega⟩ ⟨k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      change (σ ⟨p.val, by omega⟩ : ℕ) + 2 ≤ (σ ⟨k.val, by omega⟩ : ℕ) at this
      rw [hσlt p hlt, hσk, congrArg Fin.val (π.apply_symm_apply _)] at this
      dsimp only at this; omega
    exact ⟨⟨hL', hRk', hRno'⟩, htop⟩
  · rintro ⟨⟨hL, hRk, hRno⟩, htop⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hjk
      dsimp only at hjk
      by_cases hj : j.val < k.val
      · have := hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) hj
        rw [insertTopAt_val_lt _ _ i (by dsimp only; omega),
          insertTopAt_val_lt _ _ j (by dsimp only; omega)]; exact this
      · rw [insertTopAt_val_eq _ _ j (by dsimp only; omega),
          insertTopAt_val_lt _ _ i (by dsimp only; omega)]
        have hne : (π ⟨i.val, by omega⟩ : ℕ) ≠ m - 1 := fun e => by
          have : π.symm ⟨m - 1, by omega⟩ = ⟨i.val, by omega⟩ :=
            π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
          have := congrArg Fin.val this; dsimp only at this; omega
        have := (π ⟨i.val, by omega⟩).isLt; omega
    · intro i j hi hij
      dsimp only at hi
      have := hRk ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)]
      exact this
    · intro i a b hi hia hab h
      dsimp only at hi
      rw [Fin.lt_def] at hia hab
      refine hRno ⟨i.val - 1, by omega⟩ ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
        (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
        (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
      · have h1 := h.1
        rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
          insertTopAt_val_gt _ _ a (by dsimp only; omega)] at h1; exact h1
      · have h2 := h.2
        rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
          insertTopAt_val_gt _ _ b (by dsimp only; omega)] at h2; exact h2

private theorem wP2_addTopToL {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    wP2 ⟨k.val + 1, by omega⟩ (insertTopAt ⟨k.val, by omega⟩ π) =
      MvPolynomial.X 0 * MvPolynomial.X 2 * wP2 k π := by
  let σ := insertTopAt ⟨k.val, by omega⟩ π
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  have hasc : ascR ⟨k.val + 1, by omega⟩ σ = ascR k π := by
    unfold ascR
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hik := (Finset.mem_filter.mp hi).2.1; dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      dsimp only at hik
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
  have hdes : desR ⟨k.val + 1, by omega⟩ σ = desR k π := by
    unfold desR
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hik := (Finset.mem_filter.mp hi).2.1; dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      dsimp only at hik
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
  have hrm : rmaxR ⟨k.val + 1, by omega⟩ σ = rmaxR k π := by
    unfold rmaxR
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hik := (Finset.mem_filter.mp hi).2.1; dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
      dsimp only at hik
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Fin.lt_def] at hj; dsimp only at hj
      have hlt := hrm' ⟨j.val + 1, by omega⟩
        (by rw [Fin.lt_def]; dsimp only; omega)
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        hσge j (by omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Fin.lt_def] at hj ⊢; dsimp only at hj
      rw [hσge i hik, insertTopAt_val_gt _ _ j (by dsimp only; omega)]
      exact hrm' ⟨j.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
  simp only [wP2, σ, hasc, hdes, hrm, add_right_comm k.val 1, pow_succ]
  ring

private theorem validLR_addTopToR0 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    ValidLR ⟨k.val, by omega⟩ (insertTopAt ⟨k.val, by omega⟩ π) ↔
      ValidLR k π ∧ (π k : ℕ) + 1 ≠ m := by
  let σ := insertTopAt ⟨k.val, by omega⟩ π
  have hσk : (σ ⟨k.val, by omega⟩ : ℕ) = m := insertTopAt_val_eq _ _ _ rfl
  have hσlt (i : Fin m) (hi : i.val < k.val) : (σ ⟨i.val, by omega⟩ : ℕ) = π i :=
    insertTopAt_val_lt _ _ _ hi
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  constructor
  · rintro ⟨hL, hRk, hRno⟩
    have hL' : ∀ i j : Fin m, i.val < j.val → j.val < k.val → (π i : ℕ) + 2 ≤ π j := by
      intro i j hij hjk
      have := hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      change (σ ⟨i.val, by omega⟩ : ℕ) + 2 ≤ (σ ⟨j.val, by omega⟩ : ℕ) at this
      rw [hσlt i (by omega), hσlt j hjk] at this; exact this
    have hRk' : ∀ i j : Fin m, k.val ≤ i.val → (j : ℕ) = i + 1 →
        (π i : ℕ) + 1 ≠ π j ∧ (π j : ℕ) + 1 ≠ π i := by
      intro i j hi hij
      have := hRk ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      change (σ ⟨i.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨j.val + 1, by omega⟩ : ℕ) ∧
        (σ ⟨j.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨i.val + 1, by omega⟩ : ℕ) at this
      rw [hσge i hi, hσge j (by omega)] at this; exact this
    have hRno' : ∀ i a b : Fin m, k.val ≤ i.val → i < a → a < b → ¬ (π i < π a ∧ π i < π b) := by
      intro i a b hi hia hab h
      rw [Fin.lt_def] at hia hab
      refine hRno ⟨i.val + 1, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
        (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
        (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
      · change σ ⟨i.val + 1, by omega⟩ < σ ⟨a.val + 1, by omega⟩
        rw [Fin.lt_def, hσge i hi, hσge a (by omega)]; exact h.1
      · change σ ⟨i.val + 1, by omega⟩ < σ ⟨b.val + 1, by omega⟩
        rw [Fin.lt_def, hσge i hi, hσge b (by omega)]; exact h.2
    have hR0 : (π k : ℕ) + 1 ≠ m := by
      have := (hRk ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ le_rfl rfl).2
      change (σ ⟨k.val + 1, by omega⟩ : ℕ) + 1 ≠ (σ ⟨k.val, by omega⟩ : ℕ) at this
      rw [hσk, hσge k le_rfl] at this; exact this
    exact ⟨⟨hL', hRk', hRno'⟩, hR0⟩
  · rintro ⟨⟨hL, hRk, hRno⟩, hR0⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hjk
      dsimp only at hjk
      have := hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [insertTopAt_val_lt _ _ i (by dsimp only; omega),
        insertTopAt_val_lt _ _ j (by dsimp only; omega)]
      exact this
    · intro i j hi hij
      dsimp only at hi
      by_cases hik : i.val = k.val
      · rw [insertTopAt_val_eq _ _ i hik, insertTopAt_val_gt _ _ j (by dsimp only; omega)]
        have hjeq : (⟨j.val - 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
        rw [hjeq]; have := (π k).isLt; omega
      · have := hRk ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
          (by dsimp only; omega)
        rw [insertTopAt_val_gt _ _ i (by dsimp only; omega),
          insertTopAt_val_gt _ _ j (by dsimp only; omega)]
        exact this
    · intro i a b hi hia hab h
      dsimp only at hi
      rw [Fin.lt_def] at hia hab
      by_cases hik : i.val = k.val
      · have h1 := h.1; rw [Fin.lt_def, insertTopAt_val_eq _ _ i hik] at h1
        have := (σ a).isLt; omega
      · refine hRno ⟨i.val - 1, by omega⟩ ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
          (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
          (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
        · have h1 := h.1
          rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
            insertTopAt_val_gt _ _ a (by dsimp only; omega)] at h1; exact h1
        · have h2 := h.2
          rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
            insertTopAt_val_gt _ _ b (by dsimp only; omega)] at h2; exact h2

private theorem wP2_addTopToR0 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    wP2 ⟨k.val, by omega⟩ (insertTopAt ⟨k.val, by omega⟩ π) =
      MvPolynomial.X 1 * MvPolynomial.X 3 * wP2 k π := by
  let σ := insertTopAt ⟨k.val, by omega⟩ π
  have hσk : (σ ⟨k.val, by omega⟩ : ℕ) = m := insertTopAt_val_eq _ _ _ rfl
  have hσge (i : Fin m) (hi : k.val ≤ i.val) : (σ ⟨i.val + 1, by omega⟩ : ℕ) = π i := by
    rw [insertTopAt_val_gt _ _ _ (by dsimp only; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
  have hasc : ascR ⟨k.val, by omega⟩ σ = ascR k π := by
    unfold ascR
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        obtain ⟨hik, j, _, hlt⟩ := (Finset.mem_filter.mp hi).2
        have hne : i.val ≠ k.val := fun e => by
          rw [Fin.lt_def, insertTopAt_val_eq _ _ i e] at hlt
          have := (σ j).isLt; omega
        dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      dsimp only at hik
      have hne : i.val ≠ k.val := fun e => by
        rw [Fin.lt_def, insertTopAt_val_eq _ _ i e] at hlt
        have := (σ j).isLt; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      obtain ⟨h1, j₁, _, hlt₁⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨h2, j₂, _, hlt₂⟩ := (Finset.mem_filter.mp hi₂).2
      have hne1 : i₁.val ≠ k.val := fun e => by
        rw [Fin.lt_def, insertTopAt_val_eq _ _ i₁ e] at hlt₁
        have := (σ j₁).isLt; omega
      have hne2 : i₂.val ≠ k.val := fun e => by
        rw [Fin.lt_def, insertTopAt_val_eq _ _ i₂ e] at hlt₂
        have := (σ j₂).isLt; omega
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
  have hdes : desR ⟨k.val, by omega⟩ σ = 1 + desR k π := by
    unfold desR
    let F := Finset.univ.filter fun i : Fin (m + 1) =>
      (⟨k.val, by omega⟩ : Fin (m + 1)).val ≤ i.val ∧
        ∃ j : Fin (m + 1), (j : ℕ) = i + 1 ∧ σ j < σ i
    have hmemk : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨le_rfl, ⟨k.val + 1, by omega⟩, rfl, ?_⟩
      rw [Fin.lt_def, hσk, hσge k le_rfl]; exact (π k).isLt
    rw [show F.card = 1 + (F.erase ⟨k.val, by omega⟩).card by
      rw [add_comm 1, Finset.card_erase_add_one hmemk]]
    congr 1
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hne := (Finset.mem_erase.mp hi).1
        have hik := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
        have : i.val ≠ k.val := fun e => hne (Fin.ext e)
        dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      dsimp only at hik
      have : i.val ≠ k.val := fun e => hne (Fin.ext e)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        insertTopAt_val_gt _ _ j (by dsimp only; omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      have hne1 : i₁.val ≠ k.val := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
      have hne2 : i₂.val ≠ k.val := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2.1
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
  have hrm : rmaxR ⟨k.val, by omega⟩ σ = 1 + rmaxR k π := by
    unfold rmaxR
    let F := Finset.univ.filter fun i : Fin (m + 1) =>
      (⟨k.val, by omega⟩ : Fin (m + 1)).val ≤ i.val ∧ ∀ j : Fin (m + 1), i < j → σ j < σ i
    have hmemk : (⟨k.val, by omega⟩ : Fin (m + 1)) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨le_rfl, fun j hj => ?_⟩
      rw [Fin.lt_def, hσk]
      have hne : (σ j : ℕ) ≠ m := fun e => by
        have : j.val = k.val := congrArg Fin.val (σ.injective (Fin.ext (e.trans hσk.symm)))
        rw [Fin.lt_def] at hj; dsimp only at hj; omega
      have := (σ j).isLt; omega
    rw [show F.card = 1 + (F.erase ⟨k.val, by omega⟩).card by
      rw [add_comm 1, Finset.card_erase_add_one hmemk]]
    congr 1
    refine Finset.card_bij (fun i hi =>
      (⟨i.val - 1, by
        have hne := (Finset.mem_erase.mp hi).1
        have hik := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
        have : i.val ≠ k.val := fun e => hne (Fin.ext e)
        dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      dsimp only at hik
      have : i.val ≠ k.val := fun e => hne (Fin.ext e)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Fin.lt_def] at hj; dsimp only at hj
      have hlt := hrm' ⟨j.val + 1, by omega⟩
        (by rw [Fin.lt_def]; dsimp only; omega)
      rw [Fin.lt_def, insertTopAt_val_gt _ _ i (by dsimp only; omega),
        hσge j (by omega)] at hlt
      exact hlt
    · intro i₁ hi₁ i₂ hi₂ h
      have hne1 : i₁.val ≠ k.val := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
      have hne2 : i₂.val ≠ k.val := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2.1
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
      exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_erase.mpr ⟨fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Fin.lt_def] at hj ⊢; dsimp only at hj
      rw [hσge i hik, insertTopAt_val_gt _ _ j (by dsimp only; omega)]
      exact hrm' ⟨j.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
  simp only [wP2, σ, hasc, hdes, hrm, pow_add, pow_one]
  ring

open Classical in
private theorem sum_p2_topInL (m : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
        ValidLR x.1 x.2 ∧ (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val), wP2 x.1 x.2 =
      if h : m = 0 then 0
      else MvPolynomial.X 0 * MvPolynomial.X 2 *
        ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
          ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ)), wP2 x.1 x.2 := by
  classical
  cases m with
  | zero =>
    simp only [↓reduceDIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := x.1.isLt; omega
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun x _ => (⟨x.1.val + 1, by omega⟩, insertTopAt ⟨x.1.val, by omega⟩ x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(validLR_addTopToL x.1 x.2).mpr hx, ?_⟩
      rw [insertTopAt_symm_top]; dsimp only; omega
    · intro x₁ _ x₂ _ h
      have hk : x₁.1 = x₂.1 := Fin.ext (by
        have := congrArg (fun p => p.1.val) h; dsimp only at this; omega)
      cases x₁; cases x₂; dsimp only at hk; subst hk
      exact Prod.ext rfl (insertTopAt_injective _ (congrArg Prod.snd h))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let p := y.2.symm ⟨m + 1, by omega⟩
      -- Since L is strictly increasing, the largest element m + 1 MUST be at position y.1.val - 1!
      have hpeq : p.val + 1 = y.1.val := by
        by_contra hne
        have hylt : y.1.val < m + 2 := y.1.isLt
        have := hy.1.1 p ⟨p.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        rw [congrArg Fin.val (y.2.apply_symm_apply _)] at this
        dsimp only at this
        have := (y.2 ⟨p.val + 1, by omega⟩).isLt; omega
      obtain ⟨π, hπ⟩ := exists_insertTopAt y.2
      have hπ' : insertTopAt ⟨y.1.val - 1, by omega⟩ π = y.2 := by
        convert hπ using 2; exact Fin.ext (by dsimp only; omega)
      have hklt : y.1.val - 1 < m + 1 := by have := y.1.isLt; omega
      refine ⟨(⟨y.1.val - 1, hklt⟩, π), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv : ValidLR ⟨(y.1.val - 1) + 1, by omega⟩
            (insertTopAt ⟨y.1.val - 1, by omega⟩ π) := by
          rw [hπ']; convert hy.1 using 1; exact Fin.ext (by dsimp only; omega)
        exact (validLR_addTopToL ⟨y.1.val - 1, hklt⟩ π).mp hv
      · exact Prod.ext (Fin.ext (by dsimp only; omega)) hπ'
    · intro x _; exact (wP2_addTopToL x.1 x.2).symm

open Classical in
private theorem sum_p2_topAtR0 (m : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
        ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) = m), wP2 x.1 x.2 =
      (if m = 0 then MvPolynomial.X 3
        else if m = 1 then MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 else 0) +
      if m = 0 then 0
      else MvPolynomial.X 1 * MvPolynomial.X 3 *
        ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
          ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m), wP2 x.1 x.2 := by
  classical
  -- Split by whether x.1.val = m (R has length 1) or x.1.val < m (R has length ≥ 2)!
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => x.1.val = m)]
  congr 1
  · rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · simp only [↓reduceIte]
      have hset : (Finset.univ.filter fun x : Fin 1 × Equiv.Perm (Fin 1) =>
          ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) = 0).filter (fun x => x.1.val = 0) = {(0, 1)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        · rintro rfl; refine ⟨⟨⟨fun _ _ _ h => by omega, fun i j _ hij => by omega,
            fun i a b _ hia hab => by rw [Fin.lt_def] at hia hab; omega⟩, rfl⟩, rfl⟩
      rw [hset, Finset.sum_singleton]
      have ha : ascR (0 : Fin 1) (1 : Equiv.Perm (Fin 1)) = 0 := by decide
      have hd : desR (0 : Fin 1) (1 : Equiv.Perm (Fin 1)) = 0 := by decide
      have hr : rmaxR (0 : Fin 1) (1 : Equiv.Perm (Fin 1)) = 1 := by decide
      simp [wP2, ha, hd, hr]
    · simp only [Nat.one_ne_zero, ↓reduceIte]
      have hset : (Finset.univ.filter fun x : Fin 2 × Equiv.Perm (Fin 2) =>
          ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) = 1).filter (fun x => x.1.val = 1) = {(1, 1)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hx1⟩, hk1⟩
          have hk : x.1 = 1 := Fin.ext hk1
          refine Prod.ext hk ?_
          apply Equiv.ext; intro i
          have h1 : (x.2 1 : ℕ) = 1 := by rw [← hk]; exact hx1
          fin_cases i
          · have h0lt := (x.2 0).isLt
            have hne : (x.2 0 : ℕ) ≠ x.2 1 := fun e => by
              have := congrArg Fin.val (x.2.injective (Fin.ext e)); simp at this
            exact Fin.ext (show (x.2 0 : ℕ) = 0 by omega)
          · exact Fin.ext h1
        · rintro rfl
          refine ⟨⟨⟨fun i j hij hjk => by simp only [Fin.val_one] at hjk; omega,
            fun i j hi hij => by simp only [Fin.val_one] at hi; have := j.isLt; omega,
            fun i a b hi hia hab => by
              rw [Fin.lt_def] at hia hab; simp only [Fin.val_one] at hi; have := b.isLt; omega⟩,
            rfl⟩, rfl⟩
      rw [hset, Finset.sum_singleton]
      have ha : ascR (1 : Fin 2) (1 : Equiv.Perm (Fin 2)) = 0 := by decide
      have hd : desR (1 : Fin 2) (1 : Equiv.Perm (Fin 2)) = 0 := by decide
      have hr : rmaxR (1 : Fin 2) (1 : Equiv.Perm (Fin 2)) = 1 := by decide
      simp [wP2, ha, hd, hr]
    · simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exfalso
      -- L covers {0..m-1} with gaps ≥ 2, so 2*(m-1) ≤ m - 1, impossible for m ≥ 2!
      have hbound : ∀ r : Fin (m + 1), r.val < m → 2 * r.val ≤ (x.2 r : ℕ) := by
        intro r hr
        induction hrv : r.val generalizing r with
        | zero => omega
        | succ d ih =>
          have h1 := ih ⟨d, by omega⟩ (by dsimp only; omega) rfl
          have h2 := hx.1.1.1 ⟨d, by omega⟩ r (by dsimp only; omega) (by rw [hx.2]; omega)
          omega
      have hlast := hbound ⟨m - 1, by omega⟩ (by dsimp only; omega)
      dsimp only at hlast
      have hne : (x.2 ⟨m - 1, by omega⟩ : ℕ) ≠ m := fun e => by
        have : m - 1 = x.1.val := congrArg Fin.val (x.2.injective (Fin.ext (e.trans hx.1.2.symm)))
        omega
      have hlt := (x.2 ⟨m - 1, by omega⟩).isLt
      omega
  · cases m with
    | zero =>
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := x.1.isLt; omega
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij
        (fun x _ => (⟨x.1.val, by omega⟩, insertTopAt ⟨x.1.val, by omega⟩ x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨⟨(validLR_addTopToR0 x.1 x.2).mpr hx, ?_⟩, ?_⟩
        · rw [insertTopAt_val]; split_ifs <;> omega
        · have := x.1.isLt; omega
      · intro x₁ _ x₂ _ h
        have hk : x₁.1 = x₂.1 := Fin.ext (congrArg (fun p => p.1.val) h)
        cases x₁; cases x₂; dsimp only at hk; subst hk
        exact Prod.ext rfl (insertTopAt_injective _ (congrArg Prod.snd h))
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hklt : y.1.val < m + 1 := by have := y.1.isLt; omega
        have hsymm : y.2.symm ⟨m + 1, by omega⟩ = y.1 :=
          y.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hy.1.2.symm)
        obtain ⟨π, hπ⟩ := exists_insertTopAt y.2
        have hπ' : insertTopAt ⟨y.1.val, by omega⟩ π = y.2 := by
          convert hπ using 2; exact hsymm.symm
        refine ⟨(⟨y.1.val, hklt⟩, π), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hv : ValidLR ⟨y.1.val, by omega⟩ (insertTopAt ⟨y.1.val, by omega⟩ π) := by
            rw [hπ']; exact hy.1.1
          exact (validLR_addTopToR0 ⟨y.1.val, hklt⟩ π).mp hv
        · exact Prod.ext (Fin.ext rfl) hπ'
      · intro x _; exact (wP2_addTopToR0 x.1 x.2).symm

private theorem p2A_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p2A = c v * x + c (p * u * v) * x ^ 2 + c (p * u) * x * p2B + c (q * v) * x * p2C + p2D := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X, PowerSeries.coeff_C_mul_X_pow, coeff_C_mul_X_mul,
    p2A, p2B, p2C, p2D, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.one_le_iff_ne_zero,
      Nat.add_sub_cancel]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ¬ (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val) _)
      (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2 x.1 : ℕ) = m)]
    have hL : ∑ x ∈ Finset.filter
          (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)
          (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => ValidLR x.1 x.2),
        wP2 x.1 x.2 =
        if h : m = 0 then 0 else MvPolynomial.X 0 * MvPolynomial.X 2 *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ)), wP2 x.1 x.2 := by
      rw [← sum_p2_topInL m]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hR0 : ∑ x ∈ Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          (x.2 x.1 : ℕ) = m)
          (Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ¬ (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)
            (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => ValidLR x.1 x.2)),
        wP2 x.1 x.2 =
        (if m = 0 then MvPolynomial.X 3
          else if m = 1 then MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 else 0) +
        if m = 0 then 0 else MvPolynomial.X 1 * MvPolynomial.X 3 *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
            ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m), wP2 x.1 x.2 := by
      rw [← sum_p2_topAtR0 m]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, _⟩, heq⟩; exact ⟨hv, heq⟩
      · rintro ⟨hv, heq⟩
        refine ⟨⟨hv, ?_⟩, heq⟩
        have : x.2.symm ⟨m, by omega⟩ = x.1 :=
          x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext heq.symm)
        rw [this]; omega
    have hD : ∑ x ∈ Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ¬ (x.2 x.1 : ℕ) = m)
          (Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ¬ (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)
            (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => ValidLR x.1 x.2)),
        wP2 x.1 x.2 =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m, by omega⟩ : ℕ) ∧
            (x.2 x.1 : ℕ) + 1 ≠ m + 1), wP2 x.1 x.2 := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, hle⟩, hne⟩; exact ⟨hv, by omega, by omega⟩
      · rintro ⟨hv, hle, hne⟩; exact ⟨⟨hv, by omega⟩, by omega⟩
    rw [hL, hR0, hD]
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · simp
    · simp; ring
    · simp [show m ≠ 0 by omega, show m ≠ 1 by omega, 
        show m + 1 ≠ 2 by omega]
      ring

private theorem p2B_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p2B = c v * x + c (p * u * v) * x ^ 2 + c (q * v) * x * p2C + p2D := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X, PowerSeries.coeff_C_mul_X_pow, coeff_C_mul_X_mul,
    p2B, p2C, p2D, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.one_le_iff_ne_zero, Nat.add_sub_cancel]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2 x.1 : ℕ) = m)]
    have hR0 : ∑ x ∈ Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          (x.2 x.1 : ℕ) = m)
          (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m, by omega⟩ : ℕ)),
        wP2 x.1 x.2 =
        (if m = 0 then MvPolynomial.X 3
          else if m = 1 then MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 else 0) +
        if m = 0 then 0 else MvPolynomial.X 1 * MvPolynomial.X 3 *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
            ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m), wP2 x.1 x.2 := by
      rw [← sum_p2_topAtR0 m]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, _⟩, heq⟩; exact ⟨hv, heq⟩
      · rintro ⟨hv, heq⟩
        have : x.2.symm ⟨m, by omega⟩ = x.1 :=
          x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext heq.symm)
        exact ⟨⟨hv, by rw [this]⟩, heq⟩
    have hD : ∑ x ∈ Finset.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ¬ (x.2 x.1 : ℕ) = m)
          (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m, by omega⟩ : ℕ)),
        wP2 x.1 x.2 =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m, by omega⟩ : ℕ) ∧
            (x.2 x.1 : ℕ) + 1 ≠ m + 1), wP2 x.1 x.2 := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, hle⟩, hne⟩; exact ⟨hv, hle, by omega⟩
      · rintro ⟨hv, hle, hne⟩; exact ⟨⟨hv, hle⟩, by omega⟩
    rw [hR0, hD]
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
    · simp
    · simp
    · simp [show m ≠ 0 by omega, show m ≠ 1 by omega, 
        show m + 1 ≠ 2 by omega]

private theorem p2C_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p2C = c (p * u) * x * p2B + p2D := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X_mul, p2C, p2B, p2D, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.one_le_iff_ne_zero,
      Nat.add_sub_cancel]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)]
    have hL : ∑ x ∈ Finset.filter
          (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) => (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)
          (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m + 1),
        wP2 x.1 x.2 =
        if h : m = 0 then 0 else MvPolynomial.X 0 * MvPolynomial.X 2 *
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Equiv.Perm (Fin m) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m - 1, by omega⟩ : ℕ)), wP2 x.1 x.2 := by
      rw [← sum_p2_topInL m]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, _⟩, hlt⟩; exact ⟨hv, hlt⟩
      · rintro ⟨hv, hlt⟩
        refine ⟨⟨hv, fun e => ?_⟩, hlt⟩
        have : x.2.symm ⟨m, by omega⟩ = x.1 :=
          x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
        rw [this] at hlt; omega
    have hD : ∑ x ∈ Finset.filter
          (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ¬ (x.2.symm ⟨m, by omega⟩ : ℕ) < x.1.val)
          (Finset.univ.filter fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
            ValidLR x.1 x.2 ∧ (x.2 x.1 : ℕ) + 1 ≠ m + 1),
        wP2 x.1 x.2 =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Equiv.Perm (Fin (m + 1)) =>
          ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨m, by omega⟩ : ℕ) ∧
            (x.2 x.1 : ℕ) + 1 ≠ m + 1), wP2 x.1 x.2 := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv, hne⟩, hle⟩; exact ⟨hv, by omega, hne⟩
      · rintro ⟨hv, hle, hne⟩; exact ⟨⟨hv, hne⟩, by omega⟩
    rw [hL, hD]
    cases m <;> simp

/-! #### Structural lemmas for `p2D` and `p2D1` -/

/-- In `p2D` (`m - 1 ∈ R`, `R[0] ≠ m - 1`), we must have `3 ≤ m`, and `R[0]` is either `m - 2`
(when `m - 2 ∈ R`) or `m - 3` (when `m - 2 ∈ L`). -/
private theorem p2D_R0_cases {m : ℕ} {k : Fin m} {π : Equiv.Perm (Fin m)}
    (hv : ValidLR k π) (htop : k.val ≤ (π.symm ⟨m - 1, by have := k.isLt; omega⟩ : ℕ))
    (hR0 : (π k : ℕ) + 1 ≠ m) :
    3 ≤ m ∧
      (((π.symm ⟨m - 2, by have := k.isLt; omega⟩ : ℕ) < k.val ∧ (π k : ℕ) + 3 = m) ∨
       (k.val ≤ (π.symm ⟨m - 2, by have := k.isLt; omega⟩ : ℕ) ∧ (π k : ℕ) + 2 = m ∧
         ∃ hk1 : k.val + 1 < m, (π ⟨k.val + 1, hk1⟩ : ℕ) + 1 ≠ m)) := by
  have hklt : k.val < m := k.isLt
  have hlt0 := (π k).isLt
  have hm2 : 2 ≤ m := by omega
  let ptop := π.symm ⟨m - 1, by omega⟩
  have hptop_val : (π ptop : ℕ) = m - 1 := congrArg Fin.val (π.apply_symm_apply _)
  have hptop_gt : k < ptop := by
    rw [Fin.lt_def]
    have hne : ptop.val ≠ k.val := fun e => by
      have : (π k : ℕ) = π ptop := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hptop_val] at this; omega
    omega
  -- No element of R after k (other than ptop) can be > π k!
  have hno_other (v : Fin m) (hv1 : π k < v) (hv2 : (v : ℕ) + 1 ≠ m) :
      (π.symm v : ℕ) < k.val := by
    by_contra hge; push Not at hge
    let pv := π.symm v
    have hpv_ne_k : pv.val ≠ k.val := fun e => by
      have : π k = v := by rw [← show pv = k from Fin.ext e]; exact π.apply_symm_apply _
      exact hv1.ne this
    have hpv_ne_top : pv.val ≠ ptop.val := fun e => by
      have h1 : π pv = π ptop := congrArg π (Fin.ext e)
      have h2 : (π pv : ℕ) = v := congrArg Fin.val (π.apply_symm_apply v)
      have := congrArg Fin.val h1; rw [h2, hptop_val] at this; omega
    have hkv : k < pv := by rw [Fin.lt_def]; omega
    have hsv : π k < π pv := by simpa [pv] using hv1
    have hst : π k < π ptop := by rw [Fin.lt_def, hptop_val]; omega
    rcases lt_or_gt_of_ne (fun e => hpv_ne_top (congrArg Fin.val e)) with h1 | h1
    · exact hv.2.2 k pv ptop le_rfl hkv h1 ⟨hsv, hst⟩
    · exact hv.2.2 k ptop pv le_rfl hptop_gt h1 ⟨hst, hsv⟩
  -- Every value v with π k < v < m - 1 is in L, which has gaps ≥ 2, so at most ONE such value!
  have hge3 : m ≤ (π k : ℕ) + 3 := by
    by_contra hlt; push Not at hlt
    let p2 := π.symm ⟨m - 2, by omega⟩
    let p3 := π.symm ⟨m - 3, by omega⟩
    have hp2v : (π p2 : ℕ) = m - 2 := congrArg Fin.val (π.apply_symm_apply _)
    have hp3v : (π p3 : ℕ) = m - 3 := congrArg Fin.val (π.apply_symm_apply _)
    have hp2 : p2.val < k.val := hno_other ⟨m - 2, by omega⟩
      (by rw [Fin.lt_def]; dsimp only; omega) (by dsimp only; omega)
    have hp3 : p3.val < k.val := hno_other ⟨m - 3, by omega⟩
      (by rw [Fin.lt_def]; dsimp only; omega) (by dsimp only; omega)
    have hne : p2.val ≠ p3.val := fun e => by
      have := congrArg Fin.val (congrArg π (Fin.ext e : p2 = p3))
      rw [hp2v, hp3v] at this; omega
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hv.1 p2 p3 h1 hp3; rw [hp2v, hp3v] at this; omega
    · have := hv.1 p3 p2 h1 hp2; rw [hp2v, hp3v] at this; omega
  by_cases h2 : (π k : ℕ) + 2 = m
  · -- Then π k = m - 2, so m - 2 ∈ R (at k)!
    have hk1 : k.val + 1 < m := by have := ptop.isLt; rw [Fin.lt_def] at hptop_gt; omega
    have hR1 : (π ⟨k.val + 1, hk1⟩ : ℕ) + 1 ≠ m := fun e =>
      (hv.2.1 k ⟨k.val + 1, hk1⟩ le_rfl rfl).1 (by omega)
    -- Also m ≥ 3 because k < k + 1 < ptop (since π (k + 1) ≠ m - 1 = π ptop)!
    have hne_ptop : (k.val + 1 : ℕ) ≠ ptop.val := fun e => by
      have : π ⟨k.val + 1, hk1⟩ = ⟨m - 1, by omega⟩ := by
        rw [← show ptop = ⟨k.val + 1, hk1⟩ from Fin.ext e.symm]; exact π.apply_symm_apply _
      have := congrArg Fin.val this; dsimp only at this; omega
    have hm3 : 3 ≤ m := by have := ptop.isLt; rw [Fin.lt_def] at hptop_gt; omega
    have hp2 : (π.symm ⟨m - 2, by omega⟩ : ℕ) = k.val := by
      have : π.symm ⟨m - 2, by omega⟩ = k :=
        π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
      exact congrArg Fin.val this
    exact ⟨hm3, Or.inr ⟨by omega, h2, hk1, hR1⟩⟩
  · have h3 : (π k : ℕ) + 3 = m := by omega
    have hm3 : 3 ≤ m := by omega
    have hp2 : (π.symm ⟨m - 2, by omega⟩ : ℕ) < k.val :=
      hno_other ⟨m - 2, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega) (by dsimp only; omega)
    exact ⟨hm3, Or.inl ⟨hp2, h3⟩⟩

/-- In `p2D` when `m - 2 ∈ R` (so `R[0] = m - 2`), we have `4 ≤ m` and `m - 3 ∈ L`! -/
private theorem p2D2_m3_in_L {m : ℕ} {k : Fin m} {π : Equiv.Perm (Fin m)}
    (hv : ValidLR k π) (htop : k.val ≤ (π.symm ⟨m - 1, by have := k.isLt; omega⟩ : ℕ))
    (hR0 : (π k : ℕ) + 2 = m) (hm3 : 3 ≤ m) :
    4 ≤ m ∧ (π.symm ⟨m - 3, by omega⟩ : ℕ) < k.val := by
  let ptop := π.symm ⟨m - 1, by omega⟩
  have hptop_val : (π ptop : ℕ) = m - 1 := congrArg Fin.val (π.apply_symm_apply _)
  have hk1 : k.val + 1 < m := by
    have hne : ptop.val ≠ k.val := fun e => by
      have : (π k : ℕ) = π ptop := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hptop_val] at this; omega
    have := ptop.isLt; omega
  have h1ne_top : (π ⟨k.val + 1, hk1⟩ : ℕ) + 1 ≠ m := fun e =>
    (hv.2.1 k ⟨k.val + 1, hk1⟩ le_rfl rfl).1 (by omega)
  have h1ne_m2 : (π ⟨k.val + 1, hk1⟩ : ℕ) + 2 ≠ m := fun e => by
    have := congrArg Fin.val (π.injective (Fin.ext (by omega : (π ⟨k.val + 1, hk1⟩ : ℕ) = π k)))
    dsimp only at this; omega
  have h1ne_m3 : (π ⟨k.val + 1, hk1⟩ : ℕ) + 3 ≠ m := fun e =>
    (hv.2.1 k ⟨k.val + 1, hk1⟩ le_rfl rfl).2 (by omega)
  have h1lt : (π ⟨k.val + 1, hk1⟩ : ℕ) + 4 ≤ m := by have := (π ⟨k.val + 1, hk1⟩).isLt; omega
  refine ⟨by omega, ?_⟩
  by_contra hge; push Not at hge
  let p3 := π.symm ⟨m - 3, by omega⟩
  have hp3_val : (π p3 : ℕ) = m - 3 := congrArg Fin.val (π.apply_symm_apply _)
  have hp3_gt : (⟨k.val + 1, hk1⟩ : Fin m) < p3 := by
    rw [Fin.lt_def]
    have hne0 : p3.val ≠ k.val := fun e => by
      have : (π k : ℕ) = π p3 := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hp3_val] at this; omega
    have hne1 : p3.val ≠ k.val + 1 := fun e => by
      have : (π ⟨k.val + 1, hk1⟩ : ℕ) = π p3 := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hp3_val] at this; omega
    dsimp only; omega
  have hptop_gt : (⟨k.val + 1, hk1⟩ : Fin m) < ptop := by
    rw [Fin.lt_def]
    have hne0 : ptop.val ≠ k.val := fun e => by
      have : (π k : ℕ) = π ptop := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hptop_val] at this; omega
    have hne1 : ptop.val ≠ k.val + 1 := fun e => by
      have : (π ⟨k.val + 1, hk1⟩ : ℕ) = π ptop := congrArg (fun x => (π x : ℕ)) (Fin.ext e.symm)
      rw [hptop_val] at this; omega
    dsimp only; omega
  have hne : p3.val ≠ ptop.val := fun e => by
    have := congrArg Fin.val (congrArg π (Fin.ext e : p3 = ptop))
    rw [hp3_val, hptop_val] at this; omega
  have hs3 : π ⟨k.val + 1, hk1⟩ < π p3 := by rw [Fin.lt_def, hp3_val]; omega
  have hst : π ⟨k.val + 1, hk1⟩ < π ptop := by rw [Fin.lt_def, hptop_val]; omega
  rcases lt_or_gt_of_ne (fun e => hne (congrArg Fin.val e)) with h | h
  · exact hv.2.2 ⟨k.val + 1, hk1⟩ p3 ptop (by dsimp only; omega) hp3_gt h ⟨hs3, hst⟩
  · exact hv.2.2 ⟨k.val + 1, hk1⟩ ptop p3 (by dsimp only; omega) hptop_gt h ⟨hst, hs3⟩

/-! #### Map 2: `p2D1` on `Fin m` $\to$ `p2D2` on `Fin (m + 1)` -/

private noncomputable def p2LiftD1toD2 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun i =>
      if h1 : i.val < k.val then
        ⟨if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val, by omega⟩ : ℕ),
          by split_ifs <;> omega⟩
      else if h2 : i.val = k.val then ⟨m - 1, by omega⟩
      else
        ⟨if (π ⟨i.val - 1, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val - 1, by omega⟩ : ℕ),
          by split_ifs <;> omega⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      have hne (x : Fin m) : (if (x : ℕ) + 1 = m then m else (x : ℕ)) ≠ m - 1 := by
        have := x.isLt; split_ifs <;> omega
      have hinj (x y : Fin m)
          (h : (if (x : ℕ) + 1 = m then m else (x : ℕ)) =
            if (y : ℕ) + 1 = m then m else (y : ℕ)) : x = y := by
        have hx := x.isLt; have hy := y.isLt
        exact Fin.ext (by split_ifs at h <;> omega)
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
        have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; exact Fin.ext this
      · by_cases hj2 : j.val = k.val
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hj2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv (hne _)
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hj2, ↓reduceDIte, Fin.val_mk] at hv
          have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; omega
      · by_cases hi2 : i.val = k.val
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hi2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv.symm (hne _)
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hi2, ↓reduceDIte, Fin.val_mk] at hv
          have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; omega
      · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
        · exact Fin.ext (by omega)
        · simp only [hi1, hj1, ↓reduceDIte] at hv
          simp only [hi2, hj2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv.symm (hne _)
        · simp only [hi1, hj1, ↓reduceDIte] at hv
          simp only [hi2, hj2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv (hne _)
        · simp only [hi1, hj1, ↓reduceDIte] at hv
          simp only [hi2, hj2, ↓reduceDIte, Fin.val_mk] at hv
          have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this
          exact Fin.ext (by omega))

private theorem p2LiftD1toD2_val {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) :
    (p2LiftD1toD2 hm k π i : ℕ) =
      if h1 : i.val < k.val then
        if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val, by omega⟩ : ℕ)
      else if h2 : i.val = k.val then m - 1
      else if (π ⟨i.val - 1, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val - 1, by omega⟩ : ℕ) := by
  simp only [p2LiftD1toD2, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem p2LiftD1toD2_val_lt {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : i.val < k.val) :
    (p2LiftD1toD2 hm k π i : ℕ) =
      if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val, by omega⟩ : ℕ) := by
  rw [p2LiftD1toD2_val, dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftD1toD2_val_eq {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : i.val = k.val) :
    (p2LiftD1toD2 hm k π i : ℕ) = m - 1 := by
  rw [p2LiftD1toD2_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftD1toD2_val_gt {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 1)) (hi : k.val < i.val) :
    (p2LiftD1toD2 hm k π i : ℕ) =
      if (π ⟨i.val - 1, by omega⟩ : ℕ) + 1 = m then m else (π ⟨i.val - 1, by omega⟩ : ℕ) := by
  rw [p2LiftD1toD2_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem p2LiftD1toD2_injective {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Injective (p2LiftD1toD2 hm k) := by
  intro π₁ π₂ h
  have hinj (x y : Fin m)
      (he : (if (x : ℕ) + 1 = m then m else (x : ℕ)) =
        if (y : ℕ) + 1 = m then m else (y : ℕ)) : x = y := by
    have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by split_ifs at he <;> omega)
  apply Equiv.ext; intro i
  by_cases hi : i.val < k.val
  · have hv := congrArg (fun f => (f ⟨i.val, by omega⟩ : ℕ)) h
    rw [p2LiftD1toD2_val_lt _ _ _ _ hi, p2LiftD1toD2_val_lt _ _ _ _ hi] at hv
    exact hinj _ _ hv
  · have hv := congrArg (fun f => (f ⟨i.val + 1, by omega⟩ : ℕ)) h
    rw [p2LiftD1toD2_val_gt _ _ _ _ (by dsimp only; omega),
      p2LiftD1toD2_val_gt _ _ _ _ (by dsimp only; omega)] at hv
    have h1 : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rw [h1] at hv; exact hinj _ _ hv

private theorem p2D_eq :
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p2D = (1 + c q * x) * p2D1 := by
  classical
  dsimp only
  rw [add_mul, one_mul]
  apply PowerSeries.ext; intro n
  simp only [map_add, coeff_C_mul_X_mul, p2D, p2D1, PowerSeries.coeff_mk]
  by_cases hn3 : n < 3
  · have hleft : (if h : n = 0 then (0 : MvPolynomial (Fin 4) ℤ)
        else ∑ x ∈ Finset.univ.filter (fun x : Fin n × Equiv.Perm (Fin n) =>
          ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) ∧
            (x.2 x.1 : ℕ) + 1 ≠ n), wP2 x.1 x.2) = 0 := by
      split_ifs with h0
      · rfl
      · refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact absurd (p2D_R0_cases hx.1 hx.2.1 hx.2.2).1 (by omega)
    rw [hleft]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
      simp 
  · push Not at hn3
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≤ n := by omega
    simp only [h0, h1, show ¬ (n < 3) by omega, ↓reduceDIte, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : Fin n × Equiv.Perm (Fin n) => (x.2.symm ⟨n - 2, by omega⟩ : ℕ) < x.1.val)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · by_cases hn3eq : n = 3
      · subst hn3eq
        simp only [show 3 - 1 < 3 by omega, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases (p2D_R0_cases hx.1.1 hx.1.2.1 hx.1.2.2).2 with ⟨hlt, _⟩ | ⟨_, hR0, _, _⟩
        · exact absurd hlt hx.2
        · exact absurd (p2D2_m3_in_L hx.1.1 hx.1.2.1 hR0 (by omega)).1 (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm3 : 3 ≤ m := by omega
        simp only [Nat.add_sub_cancel, show ¬ (m < 3) by omega, ↓reduceDIte]
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij
          (fun x _ => (⟨x.1.val, by omega⟩, p2LiftD1toD2 hm3 x.1 x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          let σ := p2LiftD1toD2 hm3 x.1 x.2
          have hR0 : (x.2 x.1 : ℕ) + 3 = m := by
            rcases (p2D_R0_cases hx.1 hx.2.1 hx.2.2.1).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · exact h
            · exact absurd hx.2.2.2 (not_lt.mpr hge)
          have hlift_lt (a b : Fin m) :
              (if (a : ℕ) + 1 = m then m else (a : ℕ)) <
                (if (b : ℕ) + 1 = m then m else (b : ℕ)) ↔ a < b := by
            rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
          have hlift_L (i : Fin (m + 1)) (hi : i.val < x.1.val) :
              (σ i : ℕ) = x.2 ⟨i.val, by omega⟩ := by
            rw [p2LiftD1toD2_val_lt _ _ _ i hi]
            have hne : (x.2 ⟨i.val, by omega⟩ : ℕ) + 1 ≠ m := fun e => by
              have : x.2.symm ⟨m - 1, by omega⟩ = ⟨i.val, by omega⟩ :=
                x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              have := congrArg Fin.val this; dsimp only at this; omega
            simp only [hne, ↓reduceIte]
          have hσk : (σ ⟨x.1.val, by omega⟩ : ℕ) = m - 1 := p2LiftD1toD2_val_eq _ _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) :
              (σ ⟨i.val + 1, by omega⟩ : ℕ) =
                if (x.2 i : ℕ) + 1 = m then m else (x.2 i : ℕ) := by
            rw [p2LiftD1toD2_val_gt _ _ _ _ (by dsimp only; omega),
              show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hsymm_top : (σ.symm ⟨m, by omega⟩ : ℕ) = (x.2.symm ⟨m - 1, by omega⟩ : ℕ) + 1 := by
            let pt := x.2.symm ⟨m - 1, by omega⟩
            have hptv : (x.2 pt : ℕ) = m - 1 := congrArg Fin.val (x.2.apply_symm_apply _)
            have : σ ⟨pt.val + 1, by omega⟩ = ⟨m, by omega⟩ := by
              apply Fin.ext; rw [hσge pt hx.2.1, hptv]; dsimp only; split_ifs <;> omega
            have h1 : σ.symm ⟨m, by omega⟩ = ⟨pt.val + 1, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply, this])
            exact congrArg Fin.val h1
          have hsymm_m1 : (σ.symm ⟨m - 1, by omega⟩ : ℕ) = x.1.val := by
            have : σ ⟨x.1.val, by omega⟩ = ⟨m - 1, by omega⟩ := Fin.ext hσk
            have h1 : σ.symm ⟨m - 1, by omega⟩ = ⟨x.1.val, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply, this])
            exact congrArg Fin.val h1
          refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
          · intro i j hij hjk
            dsimp only at hjk
            have := hx.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega)
              (by dsimp only; omega)
            rw [hlift_L i (by omega), hlift_L j hjk]; exact this
          · intro i j hi hij
            dsimp only at hi
            by_cases hik : i.val = x.1.val
            · rw [p2LiftD1toD2_val_eq _ _ _ i hik,
                p2LiftD1toD2_val_gt _ _ _ j (by omega),
                show (⟨j.val - 1, by omega⟩ : Fin m) = x.1 from Fin.ext (by dsimp only; omega)]
              split_ifs <;> omega
            · have hsub := hx.1.2.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
                (by dsimp only; omega) (by dsimp only; omega)
              rw [p2LiftD1toD2_val_gt _ _ _ i (by omega),
                p2LiftD1toD2_val_gt _ _ _ j (by omega)]
              have ha := (x.2 ⟨i.val - 1, by omega⟩).isLt
              have hb := (x.2 ⟨j.val - 1, by omega⟩).isLt
              split_ifs <;> omega
          · intro i a b hi hia hab h
            dsimp only at hi
            rw [Fin.lt_def] at hia hab
            by_cases hik : i.val = x.1.val
            · have h1 := h.1; have h2 := h.2
              rw [Fin.lt_def, p2LiftD1toD2_val_eq _ _ _ i hik] at h1 h2
              have ha := (σ a).isLt; have hb := (σ b).isLt
              have hne : (σ a : ℕ) ≠ σ b := fun e => by
                have := congrArg Fin.val (σ.injective (Fin.ext e)); omega
              change m - 1 < (σ a : ℕ) at h1
              change m - 1 < (σ b : ℕ) at h2
              omega
            · have h1 := h.1; have h2 := h.2
              rw [Fin.lt_def, p2LiftD1toD2_val_gt _ _ _ i (by omega),
                p2LiftD1toD2_val_gt _ _ _ a (by omega), hlift_lt] at h1
              rw [Fin.lt_def, p2LiftD1toD2_val_gt _ _ _ i (by omega),
                p2LiftD1toD2_val_gt _ _ _ b (by omega), hlift_lt] at h2
              exact hx.1.2.2 ⟨i.val - 1, by omega⟩ ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
                (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
                (by rw [Fin.lt_def]; dsimp only; omega) ⟨h1, h2⟩
          · rw [hsymm_top]; omega
          · rw [hσk]; omega
          · rw [show (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ from
                Fin.ext (by dsimp only; omega), hsymm_m1]
            omega
        · intro x₁ _ x₂ _ h
          have hk : x₁.1 = x₂.1 := Fin.ext (congrArg (fun p => p.1.val) h)
          cases x₁; cases x₂; dsimp only at hk; subst hk
          exact Prod.ext rfl (p2LiftD1toD2_injective hm3 _ (congrArg Prod.snd h))
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases (p2D_R0_cases hy.1.1 hy.1.2.1 hy.1.2.2).2 with ⟨hlt, _⟩ | ⟨_, hR0, hk1, hR1⟩
          · exact absurd hlt hy.2
          · obtain ⟨_, hm3L⟩ := p2D2_m3_in_L hy.1.1 hy.1.2.1 hR0 (by omega)
            have hklt : y.1.val < m := by omega
            let unlift (v : Fin (m + 1)) (hv : (v : ℕ) ≠ m - 1) : Fin m :=
              ⟨if (v : ℕ) = m then m - 1 else (v : ℕ), by have := v.isLt; split_ifs <;> omega⟩
            have hne_m1 (i : Fin m) :
                (if i.val < y.1.val then (y.2 ⟨i.val, by omega⟩ : ℕ)
                 else (y.2 ⟨i.val + 1, by omega⟩ : ℕ)) ≠ m - 1 := by
              split_ifs with hi
              · intro e
                have := congrArg Fin.val (y.2.injective (Fin.ext (by omega : (y.2 ⟨i.val,
                  by omega⟩ : ℕ) = y.2 y.1)))
                dsimp only at this; omega
              · intro e
                have := congrArg Fin.val (y.2.injective (Fin.ext (by omega : (y.2 ⟨i.val + 1,
                  by omega⟩ : ℕ) = y.2 y.1)))
                dsimp only at this; omega
            let π : Equiv.Perm (Fin m) := Equiv.ofBijective
              (fun i => unlift (if i.val < y.1.val then y.2 ⟨i.val, by omega⟩
                else y.2 ⟨i.val + 1, by omega⟩) (by
                have h := hne_m1 i
                by_cases hi : i.val < y.1.val
                · simp only [hi, ↓reduceIte] at h ⊢; exact h
                · simp only [hi, ↓reduceIte] at h ⊢; exact h))
              ((Finite.injective_iff_bijective).mp fun i j hij => by
                have hunlift (a b : Fin (m + 1)) (ha : (a : ℕ) ≠ m - 1) (hb : (b : ℕ) ≠ m - 1)
                    (he : (if (a : ℕ) = m then m - 1 else (a : ℕ)) =
                      if (b : ℕ) = m then m - 1 else (b : ℕ)) : a = b := by
                  have := a.isLt; have := b.isLt
                  exact Fin.ext (by split_ifs at he <;> omega)
                have hv := congrArg Fin.val hij
                dsimp only [unlift] at hv
                have heq := congrArg Fin.val (hunlift
                  (if i.val < y.1.val then y.2 ⟨i.val, by omega⟩ else y.2 ⟨i.val + 1, by omega⟩)
                  (if j.val < y.1.val then y.2 ⟨j.val, by omega⟩ else y.2 ⟨j.val + 1, by omega⟩)
                  (by have h := hne_m1 i; by_cases hi : i.val < y.1.val <;> simp only [hi,
                    ↓reduceIte] at h ⊢ <;> exact h)
                  (by have h := hne_m1 j; by_cases hj : j.val < y.1.val <;> simp only [hj,
                    ↓reduceIte] at h ⊢ <;> exact h)
                  hv)
                split_ifs at heq
                · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this
                  exact Fin.ext this
                · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this; omega
                · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this; omega
                · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this
                  exact Fin.ext (by omega))
            have hπ_eq : p2LiftD1toD2 hm3 ⟨y.1.val, hklt⟩ π = y.2 := by
              apply Equiv.ext; intro i; apply Fin.ext
              by_cases h1 : i.val < y.1.val
              · rw [p2LiftD1toD2_val_lt _ _ _ i h1]
                simp only [π, Equiv.ofBijective_apply, unlift, h1, ↓reduceIte]
                have hne : (y.2 i : ℕ) ≠ m - 1 := by
                  have h := hne_m1 ⟨i.val, by omega⟩; simp only [h1, ↓reduceIte] at h; exact h
                have := (y.2 i).isLt
                change (if (if (y.2 i : ℕ) = m then m - 1 else (y.2 i : ℕ)) + 1 = m then m
                  else if (y.2 i : ℕ) = m then m - 1 else (y.2 i : ℕ)) = (y.2 i : ℕ)
                split_ifs <;> omega
              · by_cases h2 : i.val = y.1.val
                · rw [p2LiftD1toD2_val_eq _ _ _ i h2]
                  have hieq : i = y.1 := Fin.ext h2; rw [hieq]; omega
                · rw [p2LiftD1toD2_val_gt _ _ _ i (by dsimp only; omega)]
                  have hge : ¬ (i.val - 1 < y.1.val) := by omega
                  have hieq : (⟨(i.val - 1) + 1,
                    by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
                  simp only [π, Equiv.ofBijective_apply, unlift, hge, ↓reduceIte, hieq]
                  have hyeq : (y.2 ⟨(i.val - 1) + 1, by omega⟩ : ℕ) = y.2 i :=
                    congrArg (fun x => (y.2 x : ℕ)) hieq
                  have hne : (y.2 i : ℕ) ≠ m - 1 := by
                    have h := hne_m1 ⟨i.val - 1, by omega⟩; simp only [hge, ↓reduceIte] at h
                    rw [hyeq] at h; exact h
                  have := (y.2 i).isLt
                  split_ifs <;> omega
            refine ⟨(⟨y.1.val, hklt⟩, π), ?_, Prod.ext (Fin.ext rfl) hπ_eq⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hσge (i : Fin m) (hi : y.1.val ≤ i.val) :
                (y.2 ⟨i.val + 1, by omega⟩ : ℕ) =
                  if (π i : ℕ) + 1 = m then m else (π i : ℕ) := by
              rw [← hπ_eq, p2LiftD1toD2_val_gt _ _ _ _ (by dsimp only; omega),
                show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
            have hlift_lt (a b : Fin m) :
                (if (a : ℕ) + 1 = m then m else (a : ℕ)) <
                  (if (b : ℕ) + 1 = m then m else (b : ℕ)) ↔ a < b := by
              rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
            have htop_pi : y.1.val ≤ (π.symm ⟨m - 1, by omega⟩ : ℕ) := by
              by_contra hlt; push Not at hlt
              let pt := π.symm ⟨m - 1, by omega⟩
              have hptv : (π pt : ℕ) = m - 1 := congrArg Fin.val (π.apply_symm_apply _)
              have : y.2 ⟨pt.val, by omega⟩ = ⟨m, by omega⟩ := by
                apply Fin.ext; rw [← hπ_eq, p2LiftD1toD2_val_lt _ _ _ _ hlt, hptv]
                dsimp only; split_ifs <;> omega
              have h1 : y.2.symm ⟨m, by omega⟩ = ⟨pt.val, by omega⟩ :=
                y.2.injective (by rw [Equiv.apply_symm_apply, this])
              have := congrArg Fin.val h1; dsimp only at this; omega
            have hlift_L (i : Fin m) (hi : i.val < y.1.val) : (y.2 ⟨i.val,
              by omega⟩ : ℕ) = π i := by
              rw [← hπ_eq, p2LiftD1toD2_val_lt _ _ _ _ hi]
              have hne : (π i : ℕ) + 1 ≠ m := fun e => by
                have : π.symm ⟨m - 1, by omega⟩ = i :=
                  π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
                have := congrArg Fin.val this; omega
              simp only [hne, ↓reduceIte]
            have hm2_L : (π.symm ⟨m - 2, by omega⟩ : ℕ) < y.1.val := by
              let p3 := y.2.symm ⟨m + 1 - 3, by omega⟩
              have hp3lt : p3.val < y.1.val := hm3L
              have hp3_val : (π ⟨p3.val, by omega⟩ : ℕ) = m - 2 := by
                have h1 := hlift_L ⟨p3.val, by omega⟩ hp3lt
                dsimp only at h1
                have h2 : (y.2 ⟨p3.val, by omega⟩ : ℕ) = m - 2 := by
                  have h3 : (y.2 p3 : ℕ) = m + 1 - 3 := congrArg Fin.val (y.2.apply_symm_apply _)
                  have : (⟨p3.val, by omega⟩ : Fin (m + 1)) = p3 := Fin.ext rfl
                  rw [this, h3]; omega
                omega
              have : π.symm ⟨m - 2, by omega⟩ = ⟨p3.val, by omega⟩ :=
                π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              rw [this]; exact hp3lt
            refine ⟨⟨?_, ?_, ?_⟩, htop_pi, ?_, hm2_L⟩
            · intro i j hij hjk
              dsimp only at hjk
              have := hy.1.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega)
                (by dsimp only; omega)
              rw [hlift_L i (by omega), hlift_L j hjk] at this; exact this
            · intro i j hi hij
              dsimp only at hi
              have := hy.1.1.2.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
                (by dsimp only; omega) (by dsimp only; omega)
              rw [hσge i hi, hσge j (by omega)] at this
              have ha := (π i).isLt; have hb := (π j).isLt
              have hne_i : (π i : ℕ) ≠ m - 2 := fun e => by
                have : π.symm ⟨m - 2, by omega⟩ = i :=
                  π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
                have := congrArg Fin.val this; omega
              have hne_j : (π j : ℕ) ≠ m - 2 := fun e => by
                have : π.symm ⟨m - 2, by omega⟩ = j :=
                  π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
                have := congrArg Fin.val this; omega
              split_ifs at this <;> omega
            · intro i a b hi hia hab h
              dsimp only at hi
              rw [Fin.lt_def] at hia hab
              refine hy.1.1.2.2 ⟨i.val + 1, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
                (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
                (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
              · rw [Fin.lt_def, hσge i hi, hσge a (by omega), hlift_lt]; exact h.1
              · rw [Fin.lt_def, hσge i hi, hσge b (by omega), hlift_lt]; exact h.2
            · intro e
              have := hσge ⟨y.1.val, hklt⟩ le_rfl
              simp only [e, ↓reduceIte] at this
              exact hR1 (by omega)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let σ := p2LiftD1toD2 hm3 x.1 x.2
          have hR0 : (x.2 x.1 : ℕ) + 3 = m := by
            rcases (p2D_R0_cases hx.1 hx.2.1 hx.2.2.1).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · exact h
            · exact absurd hx.2.2.2 (not_lt.mpr hge)
          have hσk : (σ ⟨x.1.val, by omega⟩ : ℕ) = m - 1 := p2LiftD1toD2_val_eq _ _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) :
              (σ ⟨i.val + 1, by omega⟩ : ℕ) =
                if (x.2 i : ℕ) + 1 = m then m else (x.2 i : ℕ) := by
            rw [p2LiftD1toD2_val_gt _ _ _ _ (by dsimp only; omega),
              show (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hlift_lt (a b : Fin m) :
              (if (a : ℕ) + 1 = m then m else (a : ℕ)) <
                (if (b : ℕ) + 1 = m then m else (b : ℕ)) ↔ a < b := by
            rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
          have hkdesc : σ ⟨x.1.val + 1, by omega⟩ < σ ⟨x.1.val, by omega⟩ := by
            rw [Fin.lt_def, hσk, hσge x.1 le_rfl]; split_ifs <;> omega
          have hasc : ascR ⟨x.1.val, by omega⟩ σ = ascR x.1 x.2 := by
            unfold ascR
            have hne_asc (i j : Fin (m + 1)) (hj : (j : ℕ) = i + 1) (hlt : σ i < σ j) :
                i.val ≠ x.1.val := fun e => by
              rw [Fin.lt_def, p2LiftD1toD2_val_eq _ _ _ i e,
                p2LiftD1toD2_val_gt _ _ _ j (by omega),
                show (⟨j.val - 1,
                  by omega⟩ : Fin m) = x.1 from Fin.ext (by dsimp only; omega)] at hlt
              split_ifs at hlt <;> omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 1, by
                obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
                have hne := hne_asc i j hj hlt
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              dsimp only at hik
              have hne := hne_asc i j hj hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftD1toD2_val_gt _ _ _ i (by omega),
                p2LiftD1toD2_val_gt _ _ _ j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              obtain ⟨h1, j₁, hj₁, hlt₁⟩ := (Finset.mem_filter.mp hi₁).2
              obtain ⟨h2, j₂, hj₂, hlt₂⟩ := (Finset.mem_filter.mp hi₂).2
              have hne1 := hne_asc i₁ j₁ hj₁ hlt₁
              have hne2 := hne_asc i₂ j₂ hj₂ hlt₂
              have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
              exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega), hlift_lt]; exact hlt
          have hdes : desR ⟨x.1.val, by omega⟩ σ = 1 + desR x.1 x.2 := by
            unfold desR
            let F := Finset.univ.filter fun i : Fin (m + 1) =>
              (⟨x.1.val, by omega⟩ : Fin (m + 1)).val ≤ i.val ∧
                ∃ j : Fin (m + 1), (j : ℕ) = i + 1 ∧ σ j < σ i
            have hmemk : (⟨x.1.val, by omega⟩ : Fin (m + 1)) ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ⟨x.1.val + 1, by omega⟩, rfl,
                hkdesc⟩
            rw [show F.card = 1 + (F.erase ⟨x.1.val, by omega⟩).card by
              rw [add_comm 1, Finset.card_erase_add_one hmemk]]
            congr 1
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 1, by
                have hne : i.val ≠ x.1.val := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                have hik := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              have hne : i.val ≠ x.1.val := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only at hik
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 1, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftD1toD2_val_gt _ _ _ i (by omega),
                p2LiftD1toD2_val_gt _ _ _ j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              have hne1 : i₁.val ≠ x.1.val := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have hne2 : i₂.val ≠ x.1.val := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2.1
              have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2.1
              have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
              exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
              refine Finset.mem_erase.mpr ⟨fun e => by
                have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega), hlift_lt]; exact hlt
          have hrm : rmaxR ⟨x.1.val, by omega⟩ σ = rmaxR x.1 x.2 := by
            unfold rmaxR
            let pt := x.2.symm ⟨m - 1, by omega⟩
            have hptv : (x.2 pt : ℕ) = m - 1 := congrArg Fin.val (x.2.apply_symm_apply _)
            have hpt_val : (σ ⟨pt.val + 1, by omega⟩ : ℕ) = m := by
              rw [hσge pt hx.2.1, hptv]; split_ifs <;> omega
            have hne_rm (i : Fin (m + 1)) (hrm' : ∀ j : Fin (m + 1), i < j → σ j < σ i) :
                i.val ≠ x.1.val := fun e => by
              have hlt := hrm' ⟨pt.val + 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftD1toD2_val_eq _ _ _ i e, hpt_val] at hlt; omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 1, by
                obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
                have hne := hne_rm i hrm'
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
              dsimp only at hik
              have hne := hne_rm i hrm'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj; dsimp only at hj
              have hlt := hrm' ⟨j.val + 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftD1toD2_val_gt _ _ _ i (by omega),
                hσge j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              obtain ⟨h1, hrm1⟩ := (Finset.mem_filter.mp hi₁).2
              obtain ⟨h2, hrm2⟩ := (Finset.mem_filter.mp hi₂).2
              have hne1 := hne_rm i₁ hrm1
              have hne2 := hne_rm i₂ hrm2
              have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h; dsimp only at h1 h2
              exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj ⊢; dsimp only at hj
              rw [hσge i hik, p2LiftD1toD2_val_gt _ _ _ j (by omega), hlift_lt]
              exact hrm' ⟨j.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
          simp only [wP2, σ, hasc, hdes, hrm, pow_add, pow_one]
          ring

/-! #### Maps 3 & 4 and `p2D1_eq` -/

private noncomputable def p2LiftAtoD1 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 3)) :=
  Equiv.ofBijective
    (fun i =>
      if h1 : i.val < k.val then ⟨(π ⟨i.val, by omega⟩ : ℕ), by omega⟩
      else if h2 : i.val = k.val then ⟨m + 1, by omega⟩
      else if h3 : i.val = k.val + 1 then ⟨m, by omega⟩
      else if h4 : i.val = k.val + 2 then ⟨m + 2, by omega⟩
      else ⟨(π ⟨i.val - 3, by omega⟩ : ℕ), by omega⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      split_ifs at hv <;> dsimp only at hv
      · have := congrArg Fin.val (π.injective (Fin.ext hv)); dsimp only at this; exact Fin.ext this
      · have := (π ⟨i.val, by omega⟩).isLt; omega
      · have := (π ⟨i.val, by omega⟩).isLt; omega
      · have := (π ⟨i.val, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv)); dsimp only at this; omega
      · have := (π ⟨j.val, by omega⟩).isLt; omega
      · exact Fin.ext (by omega)
      · omega
      · omega
      · have := (π ⟨j.val - 3, by omega⟩).isLt; omega
      · have := (π ⟨j.val, by omega⟩).isLt; omega
      · omega
      · exact Fin.ext (by omega)
      · omega
      · have := (π ⟨j.val - 3, by omega⟩).isLt; omega
      · have := (π ⟨j.val, by omega⟩).isLt; omega
      · omega
      · omega
      · exact Fin.ext (by omega)
      · have := (π ⟨j.val - 3, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv)); dsimp only at this; omega
      · have := (π ⟨i.val - 3, by omega⟩).isLt; omega
      · have := (π ⟨i.val - 3, by omega⟩).isLt; omega
      · have := (π ⟨i.val - 3, by omega⟩).isLt; omega
      · have := congrArg Fin.val (π.injective (Fin.ext hv)); dsimp only at this
        exact Fin.ext (by omega))

private theorem p2LiftAtoD1_val {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m)) (i : Fin (m + 3)) :
    (p2LiftAtoD1 k π i : ℕ) =
      if h1 : i.val < k.val then (π ⟨i.val, by omega⟩ : ℕ)
      else if h2 : i.val = k.val then m + 1
      else if h3 : i.val = k.val + 1 then m
      else if h4 : i.val = k.val + 2 then m + 2
      else (π ⟨i.val - 3, by omega⟩ : ℕ) := by
  simp only [p2LiftAtoD1, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem p2LiftAtoD1_val_lt {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 3)) (hi : i.val < k.val) :
    (p2LiftAtoD1 k π i : ℕ) = (π ⟨i.val, by omega⟩ : ℕ) := by
  rw [p2LiftAtoD1_val, dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftAtoD1_val_eq0 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 3)) (hi : i.val = k.val) :
    (p2LiftAtoD1 k π i : ℕ) = m + 1 := by
  rw [p2LiftAtoD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftAtoD1_val_eq1 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 3)) (hi : i.val = k.val + 1) :
    (p2LiftAtoD1 k π i : ℕ) = m := by
  rw [p2LiftAtoD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftAtoD1_val_eq2 {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 3)) (hi : i.val = k.val + 2) :
    (p2LiftAtoD1 k π i : ℕ) = m + 2 := by
  rw [p2LiftAtoD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftAtoD1_val_gt {m : ℕ} (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 3)) (hi : k.val + 2 < i.val) :
    (p2LiftAtoD1 k π i : ℕ) = (π ⟨i.val - 3, by omega⟩ : ℕ) := by
  rw [p2LiftAtoD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem p2LiftAtoD1_injective {m : ℕ} (k : Fin m) : Function.Injective (p2LiftAtoD1 k) := by
  intro π₁ π₂ h
  apply Equiv.ext; intro i
  by_cases hi : i.val < k.val
  · have hv := congrArg (fun f => (f ⟨i.val, by omega⟩ : ℕ)) h
    rw [p2LiftAtoD1_val_lt _ _ _ hi, p2LiftAtoD1_val_lt _ _ _ hi] at hv
    exact Fin.ext hv
  · have hv := congrArg (fun f => (f ⟨i.val + 3, by omega⟩ : ℕ)) h
    rw [p2LiftAtoD1_val_gt _ _ _ (by dsimp only; omega),
      p2LiftAtoD1_val_gt _ _ _ (by dsimp only; omega)] at hv
    have h1 : (⟨i.val + 3 - 3, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rw [h1] at hv; exact Fin.ext hv

private noncomputable def p2LiftD1toD1 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun i =>
      if h1 : i.val < k.val then
        ⟨if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val, by omega⟩ : ℕ),
          by split_ifs <;> omega⟩
      else if h2 : i.val = k.val then ⟨m, by omega⟩
      else if h3 : i.val = k.val + 1 then ⟨m - 1, by omega⟩
      else
        ⟨if (π ⟨i.val - 2, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val - 2, by omega⟩ : ℕ),
          by split_ifs <;> omega⟩)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have hv := congrArg Fin.val hij
      have hne (x : Fin m) :
          (if (x : ℕ) + 1 = m then m + 1 else (x : ℕ)) ≠ m ∧
          (if (x : ℕ) + 1 = m then m + 1 else (x : ℕ)) ≠ m - 1 := by
        have := x.isLt; split_ifs <;> omega
      have hinj (x y : Fin m)
          (h : (if (x : ℕ) + 1 = m then m + 1 else (x : ℕ)) =
            if (y : ℕ) + 1 = m then m + 1 else (y : ℕ)) : x = y := by
        have hx := x.isLt; have hy := y.isLt
        exact Fin.ext (by split_ifs at h <;> omega)
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
        have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; exact Fin.ext this
      · by_cases hj2 : j.val = k.val
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hj2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv (hne _).1
        · by_cases hj3 : j.val = k.val + 1
          · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hj2, ↓reduceDIte] at hv
            simp only [hj3, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv (hne _).2
          · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hj2, hj3, ↓reduceDIte, Fin.val_mk] at hv
            have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; omega
      · by_cases hi2 : i.val = k.val
        · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
          simp only [hi2, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv.symm (hne _).1
        · by_cases hi3 : i.val = k.val + 1
          · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hi2, ↓reduceDIte] at hv
            simp only [hi3, ↓reduceDIte, Fin.val_mk] at hv; exact absurd hv.symm (hne _).2
          · simp only [hi1, hj1, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hi2, hi3, ↓reduceDIte, Fin.val_mk] at hv
            have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this; omega
      · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
        · exact Fin.ext (by omega)
        · by_cases hj3 : j.val = k.val + 1
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hj3, ↓reduceDIte, Fin.val_mk] at hv; omega
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, hj3, ↓reduceDIte, Fin.val_mk] at hv
            exact absurd hv.symm (hne _).1
        · by_cases hi3 : i.val = k.val + 1
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, ↓reduceDIte, Fin.val_mk] at hv
            simp only [hi3, ↓reduceDIte, Fin.val_mk] at hv; omega
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hi3, hj2, ↓reduceDIte, Fin.val_mk] at hv
            exact absurd hv (hne _).1
        · by_cases hi3 : i.val = k.val + 1 <;> by_cases hj3 : j.val = k.val + 1
          · exact Fin.ext (by omega)
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, ↓reduceDIte] at hv
            simp only [hi3, hj3, ↓reduceDIte, Fin.val_mk] at hv
            exact absurd hv.symm (hne _).2
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, ↓reduceDIte] at hv
            simp only [hi3, hj3, ↓reduceDIte, Fin.val_mk] at hv
            exact absurd hv (hne _).2
          · simp only [hi1, hj1, ↓reduceDIte] at hv
            simp only [hi2, hj2, ↓reduceDIte] at hv
            simp only [hi3, hj3, ↓reduceDIte, Fin.val_mk] at hv
            have := congrArg Fin.val (π.injective (hinj _ _ hv)); dsimp only at this
            exact Fin.ext (by omega))

private theorem p2LiftD1toD1_val {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 2)) :
    (p2LiftD1toD1 hm k π i : ℕ) =
      if h1 : i.val < k.val then
        if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val, by omega⟩ : ℕ)
      else if h2 : i.val = k.val then m
      else if h3 : i.val = k.val + 1 then m - 1
      else if (π ⟨i.val - 2, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val - 2,
        by omega⟩ : ℕ) := by
  simp only [p2LiftD1toD1, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem p2LiftD1toD1_val_lt {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 2)) (hi : i.val < k.val) :
    (p2LiftD1toD1 hm k π i : ℕ) =
      if (π ⟨i.val, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val, by omega⟩ : ℕ) := by
  rw [p2LiftD1toD1_val, dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftD1toD1_val_eq0 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 2)) (hi : i.val = k.val) :
    (p2LiftD1toD1 hm k π i : ℕ) = m := by
  rw [p2LiftD1toD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftD1toD1_val_eq1 {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 2)) (hi : i.val = k.val + 1) :
    (p2LiftD1toD1 hm k π i : ℕ) = m - 1 := by
  rw [p2LiftD1toD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hi)]

private theorem p2LiftD1toD1_val_gt {m : ℕ} (hm : 3 ≤ m) (k : Fin m) (π : Equiv.Perm (Fin m))
    (i : Fin (m + 2)) (hi : k.val + 1 < i.val) :
    (p2LiftD1toD1 hm k π i : ℕ) =
      if (π ⟨i.val - 2, by omega⟩ : ℕ) + 1 = m then m + 1 else (π ⟨i.val - 2, by omega⟩ : ℕ) := by
  rw [p2LiftD1toD1_val, dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private theorem p2LiftD1toD1_injective {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    Function.Injective (p2LiftD1toD1 hm k) := by
  intro π₁ π₂ h
  have hinj (x y : Fin m)
      (he : (if (x : ℕ) + 1 = m then m + 1 else (x : ℕ)) =
        if (y : ℕ) + 1 = m then m + 1 else (y : ℕ)) : x = y := by
    have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by split_ifs at he <;> omega)
  apply Equiv.ext; intro i
  by_cases hi : i.val < k.val
  · have hv := congrArg (fun f => (f ⟨i.val, by omega⟩ : ℕ)) h
    rw [p2LiftD1toD1_val_lt _ _ _ _ hi, p2LiftD1toD1_val_lt _ _ _ _ hi] at hv
    exact hinj _ _ hv
  · have hv := congrArg (fun f => (f ⟨i.val + 2, by omega⟩ : ℕ)) h
    rw [p2LiftD1toD1_val_gt _ _ _ _ (by dsimp only; omega),
      p2LiftD1toD1_val_gt _ _ _ _ (by dsimp only; omega)] at hv
    have h1 : (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rw [h1] at hv; exact hinj _ _ hv

private theorem p2D1_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    p2D1 = c (p ^ 2 * u * v) * x ^ 3 + c (p ^ 3 * u ^ 2 * v) * x ^ 4 +
      c (p ^ 2 * q * u * v) * x ^ 3 * p2A + c (p * q * u) * x ^ 2 * p2D1 := by
  classical
  dsimp only
  apply PowerSeries.ext; intro n
  simp only [map_add, PowerSeries.coeff_C_mul_X_pow, coeff_C_mul_X_pow_mul, p2D1, p2A,
    PowerSeries.coeff_mk]
  by_cases hn3 : n < 3
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> simp
  · push Not at hn3
    simp only [show ¬ (n < 3) by omega, show 3 ≤ n by omega, show 2 ≤ n by omega,
      ↓reduceDIte, ↓reduceIte]
    -- Split D1_n into:
    -- (1) R[1] = n - 1 (i.e. (x.2.symm ⟨n - 1, _⟩ : ℕ) = x.1.val + 1)
    --     (1a) x.1.val + 2 = n (R has length 2, empty after n - 1) -> n = 3 or n = 4!
    --     (1b) x.1.val + 2 < n (R has length ≥ 3) -> maps from A_{n - 3} via p2LiftAtoD1!
    -- (2) R[1] ≠ n - 1 -> maps from D1_{n - 2} via p2LiftD1toD1!
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x : Fin n × Equiv.Perm (Fin n) => (x.2.symm ⟨n - 1, by omega⟩ : ℕ) = x.1.val + 1)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) =>
          (x.2.symm ⟨n - 1, by omega⟩ : ℕ) = x.1.val + 1) _)
      (fun x : Fin n × Equiv.Perm (Fin n) => x.1.val + 2 = n)]
    have hbase : ∑ x ∈ Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) => x.1.val + 2 = n)
          (Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) =>
              (x.2.symm ⟨n - 1, by omega⟩ : ℕ) = x.1.val + 1)
            (Finset.univ.filter fun x : Fin n × Equiv.Perm (Fin n) =>
              ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) ∧
                (x.2 x.1 : ℕ) + 1 ≠ n ∧ (x.2.symm ⟨n - 2, by omega⟩ : ℕ) < x.1.val)),
        wP2 x.1 x.2 =
        (if n = 3 then MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 * MvPolynomial.X 3 else 0) +
        (if n = 4 then MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 else 0) := by
      rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | hn5
      · simp only [↓reduceIte, show (3 : ℕ) ≠ 4 by omega, add_zero]
        let π3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have hset : Finset.filter (fun x : Fin 3 × Equiv.Perm (Fin 3) => x.1.val + 2 = 3)
            (Finset.filter (fun x : Fin 3 × Equiv.Perm (Fin 3) =>
                (x.2.symm ⟨2, by omega⟩ : ℕ) = x.1.val + 1)
              (Finset.univ.filter fun x : Fin 3 × Equiv.Perm (Fin 3) =>
                ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨2, by omega⟩ : ℕ) ∧
                  (x.2 x.1 : ℕ) + 1 ≠ 3 ∧ (x.2.symm ⟨1, by omega⟩ : ℕ) < x.1.val)) =
            {(1, π3)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hv, htop, hR0, hm2⟩, hsym2⟩, hk1⟩
            have hk : x.1 = 1 := Fin.ext (by change x.1.val = 1; omega)
            refine Prod.ext hk ?_
            have hx2 : x.2 2 = 2 := by
              have : x.2.symm 2 = 2 := Fin.ext (by change (x.2.symm ⟨2, by omega⟩ : ℕ) = 2; omega)
              simpa [this] using x.2.apply_symm_apply 2
            have hx0 : x.2 0 = 1 := by
              have : x.2.symm 1 = 0 := Fin.ext (by change (x.2.symm ⟨1, by omega⟩ : ℕ) = 0; omega)
              simpa [this] using x.2.apply_symm_apply 1
            apply Equiv.ext; intro i; fin_cases i
            · exact hx0
            · have hlt := (x.2 1).isLt
              have hne0 : (x.2 1 : ℕ) ≠ 1 := fun e => by
                have :=
                  congrArg Fin.val (x.2.injective (Fin.ext (e.trans (congrArg Fin.val hx0).symm)))
                simp at this
              have hne2 : (x.2 1 : ℕ) ≠ 2 := fun e => by
                have :=
                  congrArg Fin.val (x.2.injective (Fin.ext (e.trans (congrArg Fin.val hx2).symm)))
                simp at this
              exact Fin.ext (by change (x.2 1 : ℕ) = 0; omega)
            · exact hx2
          · rintro rfl
            refine ⟨⟨⟨⟨fun i j hij hjk => by simp only [Fin.val_one] at hjk; omega,
              fun i j hi hij => by
                fin_cases i <;> fin_cases j <;> revert hi hij <;> dsimp only [π3] <;> decide,
              fun i a b hi hia hab => by
                rw [Fin.lt_def] at hia hab; simp only [Fin.val_one] at hi; have := b.isLt; omega⟩,
              by dsimp only [π3]; decide, by dsimp only [π3]; decide,
              by dsimp only [π3]; decide⟩, by dsimp only [π3]; decide⟩, rfl⟩
        rw [hset, Finset.sum_singleton]
        have ha : ascR (1 : Fin 3) π3 = 1 := by dsimp only [π3]; decide
        have hd : desR (1 : Fin 3) π3 = 0 := by dsimp only [π3]; decide
        have hr : rmaxR (1 : Fin 3) π3 = 1 := by dsimp only [π3]; decide
        simp [wP2, ha, hd, hr]
      · simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_add]
        let π4 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
        have hset : Finset.filter (fun x : Fin 4 × Equiv.Perm (Fin 4) => x.1.val + 2 = 4)
            (Finset.filter (fun x : Fin 4 × Equiv.Perm (Fin 4) =>
                (x.2.symm ⟨3, by omega⟩ : ℕ) = x.1.val + 1)
              (Finset.univ.filter fun x : Fin 4 × Equiv.Perm (Fin 4) =>
                ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨3, by omega⟩ : ℕ) ∧
                  (x.2 x.1 : ℕ) + 1 ≠ 4 ∧ (x.2.symm ⟨2, by omega⟩ : ℕ) < x.1.val)) =
            {(2, π4)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨hv, htop, hR0, hm2⟩, hsym3⟩, hk2⟩
            have hk : x.1 = 2 := Fin.ext (by change x.1.val = 2; omega)
            refine Prod.ext hk ?_
            have hx3 : x.2 3 = 3 := by
              have : x.2.symm 3 = 3 := Fin.ext (by change (x.2.symm ⟨3, by omega⟩ : ℕ) = 3; omega)
              simpa [this] using x.2.apply_symm_apply 3
            have hx2 : (x.2 2 : ℕ) = 1 := by
              rcases (p2D_R0_cases hv htop hR0).2 with ⟨_, h⟩ | ⟨hge, _⟩
              · rw [← hk]; omega
              · exact absurd hm2 (not_lt.mpr hge)
            have hx1 : (x.2 1 : ℕ) = 2 := by
              let p2 := x.2.symm 2
              have hp2v : (x.2 p2 : ℕ) = 2 := congrArg Fin.val (x.2.apply_symm_apply 2)
              have hp2lt : p2.val < 2 := by change (x.2.symm ⟨2, by omega⟩ : ℕ) < 2; omega
              have hp2ne0 : p2.val ≠ 0 := fun e => by
                have := hv.1 0 1 (by decide) (by rw [hk]; decide)
                have h0 : (x.2 0 : ℕ) = x.2 p2 := congrArg (fun z => (x.2 z : ℕ)) (Fin.ext e.symm)
                rw [hp2v] at h0
                have := (x.2 1).isLt; omega
              have : p2 = 1 := Fin.ext (by omega)
              have h1 : (x.2 1 : ℕ) = x.2 p2 := congrArg (fun z => (x.2 z : ℕ)) this.symm
              rw [h1, hp2v]
            apply Equiv.ext; intro i; fin_cases i
            · have hlt := (x.2 0).isLt
              have := hv.1 0 1 (by decide) (by rw [hk]; decide)
              exact Fin.ext (by change (x.2 0 : ℕ) = 0; omega)
            · exact Fin.ext (show (x.2 1 : ℕ) = (π4 1 : ℕ) by rw [hx1]; dsimp only [π4]; decide)
            · exact Fin.ext (show (x.2 2 : ℕ) = (π4 2 : ℕ) by rw [hx2]; dsimp only [π4]; decide)
            · exact hx3
          · rintro rfl
            refine ⟨⟨⟨⟨fun i j hij hjk => by
                fin_cases i <;> fin_cases j <;> revert hij hjk <;> dsimp only [π4] <;> decide,
              fun i j hi hij => by
                fin_cases i <;> fin_cases j <;> revert hi hij <;> dsimp only [π4] <;> decide,
              fun i a b hi hia hab => by
                rw [Fin.lt_def] at hia hab; simp only [Fin.val_two] at hi; have := b.isLt; omega⟩,
              by dsimp only [π4]; decide, by dsimp only [π4]; decide,
              by dsimp only [π4]; decide⟩, by dsimp only [π4]; decide⟩, rfl⟩
        rw [hset, Finset.sum_singleton]
        have ha : ascR (2 : Fin 4) π4 = 1 := by dsimp only [π4]; decide
        have hd : desR (2 : Fin 4) π4 = 0 := by dsimp only [π4]; decide
        have hr : rmaxR (2 : Fin 4) π4 = 1 := by dsimp only [π4]; decide
        simp [wP2, ha, hd, hr]
      · simp only [show n ≠ 3 by omega, show n ≠ 4 by omega, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exfalso
        -- L covers {0..n-4} U {n-2} (size n - 2) with gaps ≥ 2, so 2*(n-3) ≤ n - 2 => n ≤ 4!
        have hbound : ∀ r : Fin n, r.val < x.1.val → 2 * r.val ≤ (x.2 r : ℕ) := by
          intro r hr
          induction hrv : r.val generalizing r with
          | zero => omega
          | succ d ih =>
            have h1 := ih ⟨d, by omega⟩ (by dsimp only; omega) rfl
            have h2 := hx.1.1.1.1 ⟨d, by omega⟩ r (by dsimp only; omega) hr
            omega
        have hlast := hbound ⟨x.1.val - 1, by omega⟩ (by dsimp only; omega)
        dsimp only at hlast
        have hne_top : (x.2 ⟨x.1.val - 1, by omega⟩ : ℕ) ≠ n - 1 := fun e => by
          have : x.2.symm ⟨n - 1, by omega⟩ = ⟨x.1.val - 1, by omega⟩ :=
            x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
          have := congrArg Fin.val this; dsimp only at this; omega
        have hlt := (x.2 ⟨x.1.val - 1, by omega⟩).isLt
        omega
    -- Second piece: R[1] = n - 1 and x.1.val + 2 < n  <-->  p2A on Fin (n - 3)
    have hA_part : ∑ x ∈ Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) => ¬ x.1.val + 2 = n)
          (Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) =>
              (x.2.symm ⟨n - 1, by omega⟩ : ℕ) = x.1.val + 1)
            (Finset.univ.filter fun x : Fin n × Equiv.Perm (Fin n) =>
              ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) ∧
                (x.2 x.1 : ℕ) + 1 ≠ n ∧ (x.2.symm ⟨n - 2, by omega⟩ : ℕ) < x.1.val)),
        wP2 x.1 x.2 =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
          if n - 3 = 0 then 0
          else ∑ x ∈ Finset.univ.filter
            (fun x : Fin (n - 3) × Equiv.Perm (Fin (n - 3)) => ValidLR x.1 x.2), wP2 x.1 x.2 := by
      by_cases hn3eq : n = 3
      · subst hn3eq; simp only [Nat.sub_self, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have := x.1.isLt; omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have hm1 : 1 ≤ m := by omega
        simp only [Nat.add_sub_cancel, show m ≠ 0 by omega, ↓reduceIte]
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij
          (fun x _ => (⟨x.1.val + 1, by omega⟩, p2LiftAtoD1 x.1 x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          let σ := p2LiftAtoD1 x.1 x.2
          have hσk : (σ ⟨x.1.val, by omega⟩ : ℕ) = m + 1 := p2LiftAtoD1_val_eq0 _ _ _ rfl
          have hσk1 : (σ ⟨x.1.val + 1, by omega⟩ : ℕ) = m := p2LiftAtoD1_val_eq1 _ _ _ rfl
          have hσk2 : (σ ⟨x.1.val + 2, by omega⟩ : ℕ) = m + 2 := p2LiftAtoD1_val_eq2 _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) : (σ ⟨i.val + 3, by omega⟩ : ℕ) = x.2 i := by
            rw [p2LiftAtoD1_val_gt _ _ _ (by dsimp only; omega),
              show (⟨i.val + 3 - 3, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hsym_top : (σ.symm ⟨m + 3 - 1, by omega⟩ : ℕ) = x.1.val + 2 := by
            have : σ.symm ⟨m + 3 - 1, by omega⟩ = ⟨x.1.val + 2, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hσk2.symm)
            exact congrArg Fin.val this
          have hsym_m1 : (σ.symm ⟨m + 3 - 2, by omega⟩ : ℕ) = x.1.val := by
            have : σ.symm ⟨m + 3 - 2, by omega⟩ = ⟨x.1.val, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hσk.symm)
            exact congrArg Fin.val this
          refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · intro i j hij hjk
            dsimp only at hjk
            by_cases hj : j.val < x.1.val
            · have := hx.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) hj
              rw [p2LiftAtoD1_val_lt _ _ i (by omega), p2LiftAtoD1_val_lt _ _ j hj]; exact this
            · rw [p2LiftAtoD1_val_eq0 _ _ j (by omega), p2LiftAtoD1_val_lt _ _ i (by omega)]
              have := (x.2 ⟨i.val, by omega⟩).isLt; omega
          · intro i j hi hij
            dsimp only at hi
            by_cases hi1 : i.val = x.1.val + 1
            · rw [p2LiftAtoD1_val_eq1 _ _ i hi1, p2LiftAtoD1_val_eq2 _ _ j (by omega)]; omega
            · by_cases hi2 : i.val = x.1.val + 2
              · rw [p2LiftAtoD1_val_eq2 _ _ i hi2, p2LiftAtoD1_val_gt _ _ j (by omega),
                  show (⟨j.val - 3, by omega⟩ : Fin m) = x.1 from Fin.ext (by dsimp only; omega)]
                have := (x.2 x.1).isLt; omega
              · have hsub := hx.2.1 ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩
                  (by dsimp only; omega) (by dsimp only; omega)
                rw [p2LiftAtoD1_val_gt _ _ i (by omega), p2LiftAtoD1_val_gt _ _ j (by omega)]
                exact hsub
          · intro i a b hi hia hab h
            dsimp only at hi
            rw [Fin.lt_def] at hia hab
            by_cases hi1 : i.val = x.1.val + 1
            · have h1 := h.1; have h2 := h.2
              rw [Fin.lt_def, p2LiftAtoD1_val_eq1 _ _ i hi1] at h1 h2
              have hne_a : (σ a : ℕ) ≠ m + 1 := fun e => by
                have : a = ⟨x.1.val, by omega⟩ := σ.injective (Fin.ext (e.trans hσk.symm))
                have := congrArg Fin.val this; dsimp only at this; omega
              have hne_b : (σ b : ℕ) ≠ m + 1 := fun e => by
                have : b = ⟨x.1.val, by omega⟩ := σ.injective (Fin.ext (e.trans hσk.symm))
                have := congrArg Fin.val this; dsimp only at this; omega
              have hne_ab : (σ a : ℕ) ≠ σ b := fun e => by
                have := congrArg Fin.val (σ.injective (Fin.ext e)); omega
              have ha := (σ a).isLt; have hb := (σ b).isLt
              change m < (σ a : ℕ) at h1; change m < (σ b : ℕ) at h2
              omega
            · by_cases hi2 : i.val = x.1.val + 2
              · have h1 := h.1
                rw [Fin.lt_def, p2LiftAtoD1_val_eq2 _ _ i hi2] at h1
                have := (σ a).isLt; change m + 2 < (σ a : ℕ) at h1; omega
              · have h1 := h.1; have h2 := h.2
                rw [Fin.lt_def, p2LiftAtoD1_val_gt _ _ i (by omega),
                  p2LiftAtoD1_val_gt _ _ a (by omega)] at h1
                rw [Fin.lt_def, p2LiftAtoD1_val_gt _ _ i (by omega),
                  p2LiftAtoD1_val_gt _ _ b (by omega)] at h2
                exact hx.2.2 ⟨i.val - 3, by omega⟩ ⟨a.val - 3, by omega⟩ ⟨b.val - 3, by omega⟩
                  (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
                  (by rw [Fin.lt_def]; dsimp only; omega)
                  ⟨by rw [Fin.lt_def]; exact h1, by rw [Fin.lt_def]; exact h2⟩
          · rw [hsym_top]; omega
          · rw [hσk1]; omega
          · rw [hsym_m1]; omega
          · rw [hsym_top]
          · have := x.1.isLt; omega
        · intro x₁ _ x₂ _ h
          have hk : x₁.1 = x₂.1 := Fin.ext (by
            have := congrArg (fun p => p.1.val) h; dsimp only at this; omega)
          cases x₁; cases x₂; dsimp only at hk; subst hk
          exact Prod.ext rfl (p2LiftAtoD1_injective _ (congrArg Prod.snd h))
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨⟨⟨hv, htop, hR0, hm2⟩, hsym_top⟩, hlen⟩ := hy
          have hk0 : 1 ≤ y.1.val := by omega
          have hR0eq : (y.2 y.1 : ℕ) = m := by
            rcases (p2D_R0_cases hv htop hR0).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · omega
            · exact absurd hm2 (not_lt.mpr hge)
          have h1lt : y.1.val + 1 < m + 3 := by
            have := (y.2.symm ⟨m + 3 - 1, by omega⟩).isLt; omega
          have hR1eq : (y.2 ⟨y.1.val + 1, h1lt⟩ : ℕ) = m + 2 := by
            have : y.2.symm ⟨m + 3 - 1, by omega⟩ = ⟨y.1.val + 1, h1lt⟩ := Fin.ext hsym_top
            rw [← this]; exact congrArg Fin.val (y.2.apply_symm_apply _)
          have hLm1 : (y.2 ⟨y.1.val - 1, by omega⟩ : ℕ) = m + 1 := by
            let p1 := y.2.symm ⟨m + 1, by omega⟩
            have hp1lt : p1.val < y.1.val := hm2
            have hp1v : (y.2 p1 : ℕ) = m + 1 := congrArg Fin.val (y.2.apply_symm_apply _)
            have hp1_eq : p1.val + 1 = y.1.val := by
              by_contra hne
              have hylt : y.1.val < m + 3 := y.1.isLt
              have := hv.1 p1 ⟨p1.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              rw [hp1v] at this
              have := (y.2 ⟨p1.val + 1, by omega⟩).isLt; omega
            have : p1 = ⟨y.1.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← this]; exact hp1v
          have hklt : y.1.val - 1 < m := by have := y.1.isLt; omega
          have hlt (i : Fin m) :
              (if i.val < y.1.val - 1 then (y.2 ⟨i.val, by omega⟩ : ℕ)
               else (y.2 ⟨i.val + 3, by omega⟩ : ℕ)) < m := by
            have hne_val (j : Fin (m + 3)) (hj1 : j.val ≠ y.1.val - 1) (hj2 : j.val ≠ y.1.val)
                (hj3 : j.val ≠ y.1.val + 1) : (y.2 j : ℕ) < m := by
              have hne1 : (y.2 j : ℕ) ≠ m + 1 := fun e => hj1 (by
                have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hLm1.symm)))
                dsimp only at this; omega)
              have hne2 : (y.2 j : ℕ) ≠ m := fun e => hj2 (by
                have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hR0eq.symm))); omega)
              have hne3 : (y.2 j : ℕ) ≠ m + 2 := fun e => hj3 (by
                have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hR1eq.symm)))
                dsimp only at this; omega)
              have := (y.2 j).isLt; omega
            split_ifs with hi
            · exact hne_val ⟨i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; omega)
            · exact hne_val ⟨i.val + 3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; omega)
          let π : Equiv.Perm (Fin m) := Equiv.ofBijective
            (fun i => ⟨if i.val < y.1.val - 1 then (y.2 ⟨i.val, by omega⟩ : ℕ)
              else (y.2 ⟨i.val + 3, by omega⟩ : ℕ), hlt i⟩)
            ((Finite.injective_iff_bijective).mp fun i j hij => by
              have hv' := congrArg Fin.val hij; dsimp only at hv'
              split_ifs at hv'
              · have := congrArg Fin.val (y.2.injective (Fin.ext hv')); dsimp only at this
                exact Fin.ext this
              · have := congrArg Fin.val (y.2.injective (Fin.ext hv')); dsimp only at this; omega
              · have := congrArg Fin.val (y.2.injective (Fin.ext hv')); dsimp only at this; omega
              · have := congrArg Fin.val (y.2.injective (Fin.ext hv')); dsimp only at this
                exact Fin.ext (by omega))
          have hπ_eq : p2LiftAtoD1 ⟨y.1.val - 1, hklt⟩ π = y.2 := by
            apply Equiv.ext; intro i; apply Fin.ext
            by_cases h1 : i.val < y.1.val - 1
            · rw [p2LiftAtoD1_val_lt _ _ i h1]
              simp only [π, Equiv.ofBijective_apply, h1, ↓reduceIte]
            · by_cases h2 : i.val = y.1.val - 1
              · rw [p2LiftAtoD1_val_eq0 _ _ i h2]
                have : i = ⟨y.1.val - 1, by omega⟩ := Fin.ext h2; rw [this, hLm1]
              · by_cases h3 : i.val = y.1.val
                · rw [p2LiftAtoD1_val_eq1 _ _ i (by dsimp only; omega)]
                  have : i = y.1 := Fin.ext h3; rw [this, hR0eq]
                · by_cases h4 : i.val = y.1.val + 1
                  · rw [p2LiftAtoD1_val_eq2 _ _ i (by dsimp only; omega)]
                    have : i = ⟨y.1.val + 1, by omega⟩ := Fin.ext h4; rw [this, hR1eq]
                  · rw [p2LiftAtoD1_val_gt _ _ i (by dsimp only; omega)]
                    have hge : ¬ (i.val - 3 < y.1.val - 1) := by omega
                    have hieq : (⟨(i.val - 3) + 3, by omega⟩ : Fin (m + 3)) = i :=
                      Fin.ext (by dsimp only; omega)
                    simp only [π, Equiv.ofBijective_apply, hge, ↓reduceIte, hieq]
          refine ⟨(⟨y.1.val - 1, hklt⟩, π), ?_, Prod.ext (Fin.ext (by dsimp only; omega)) hπ_eq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hσlt (i : Fin m) (hi : i.val < y.1.val - 1) : (y.2 ⟨i.val, by omega⟩ : ℕ) = π i := by
            rw [← hπ_eq, p2LiftAtoD1_val_lt _ _ _ hi]
          have hσge (i : Fin m) (hi : y.1.val - 1 ≤ i.val) : (y.2 ⟨i.val + 3,
            by omega⟩ : ℕ) = π i := by
            rw [← hπ_eq, p2LiftAtoD1_val_gt _ _ _ (by dsimp only; omega),
              show (⟨i.val + 3 - 3, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij hjk
            dsimp only at hjk
            have := hv.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega)
              (by dsimp only; omega)
            rw [hσlt i (by omega), hσlt j hjk] at this; exact this
          · intro i j hi hij
            dsimp only at hi
            have := hv.2.1 ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩
              (by dsimp only; omega) (by dsimp only; omega)
            rw [hσge i hi, hσge j (by omega)] at this; exact this
          · intro i a b hi hia hab h
            dsimp only at hi
            rw [Fin.lt_def] at hia hab
            refine hv.2.2 ⟨i.val + 3, by omega⟩ ⟨a.val + 3, by omega⟩ ⟨b.val + 3, by omega⟩
              (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
              (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
            · rw [Fin.lt_def, hσge i hi, hσge a (by omega)]; exact h.1
            · rw [Fin.lt_def, hσge i hi, hσge b (by omega)]; exact h.2
        · intro x _
          let σ := p2LiftAtoD1 x.1 x.2
          have hσk1 : (σ ⟨x.1.val + 1, by omega⟩ : ℕ) = m := p2LiftAtoD1_val_eq1 _ _ _ rfl
          have hσk2 : (σ ⟨x.1.val + 2, by omega⟩ : ℕ) = m + 2 := p2LiftAtoD1_val_eq2 _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) : (σ ⟨i.val + 3, by omega⟩ : ℕ) = x.2 i := by
            rw [p2LiftAtoD1_val_gt _ _ _ (by dsimp only; omega),
              show (⟨i.val + 3 - 3, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hk1asc : σ ⟨x.1.val + 1, by omega⟩ < σ ⟨x.1.val + 2, by omega⟩ := by
            rw [Fin.lt_def, hσk1, hσk2]; omega
          have hk2desc : σ ⟨x.1.val + 3, by omega⟩ < σ ⟨x.1.val + 2, by omega⟩ := by
            rw [Fin.lt_def, hσk2, hσge x.1 le_rfl]; have := (x.2 x.1).isLt; omega
          have hasc : ascR ⟨x.1.val + 1, by omega⟩ σ = 1 + ascR x.1 x.2 := by
            unfold ascR
            let F := Finset.univ.filter fun i : Fin (m + 3) =>
              (⟨x.1.val + 1, by omega⟩ : Fin (m + 3)).val ≤ i.val ∧
                ∃ j : Fin (m + 3), (j : ℕ) = i + 1 ∧ σ i < σ j
            have hmem : (⟨x.1.val + 1, by omega⟩ : Fin (m + 3)) ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ⟨x.1.val + 2, by omega⟩, rfl,
                hk1asc⟩
            change F.card = _
            rw [show F.card = 1 + (F.erase ⟨x.1.val + 1, by omega⟩).card by
              rw [add_comm 1, Finset.card_erase_add_one hmem]]
            congr 1
            have hne_asc2 (i j : Fin (m + 3)) (hj : (j : ℕ) = i + 1) (hlt : σ i < σ j) :
                i.val ≠ x.1.val + 2 := fun e => by
              rw [Fin.lt_def, p2LiftAtoD1_val_eq2 _ _ i e,
                p2LiftAtoD1_val_gt _ _ j (by omega)] at hlt
              have := (x.2 ⟨j.val - 3, by omega⟩).isLt; omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 3, by
                have hne1 : i.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                have hne2 := hne_asc2 i j hj hlt
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              have hne1 : i.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only at hik
              have hne2 := hne_asc2 i j hj hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 3, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftAtoD1_val_gt _ _ i (by omega),
                p2LiftAtoD1_val_gt _ _ j (by omega)] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              have hne1a : i₁.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have hne2a : i₂.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              obtain ⟨h1, j₁, hj₁, hlt₁⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2
              obtain ⟨h2, j₂, hj₂, hlt₂⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2
              have hne1b := hne_asc2 i₁ j₁ hj₁ hlt₁
              have hne2b := hne_asc2 i₂ j₂ hj₂ hlt₂
              have hv : i₁.val - 3 = i₂.val - 3 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 3, by omega⟩, ?_, Fin.ext (by simp)⟩
              refine Finset.mem_erase.mpr ⟨fun e => by
                have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 3, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
          have hdes : desR ⟨x.1.val + 1, by omega⟩ σ = 1 + desR x.1 x.2 := by
            unfold desR
            let F := Finset.univ.filter fun i : Fin (m + 3) =>
              (⟨x.1.val + 1, by omega⟩ : Fin (m + 3)).val ≤ i.val ∧
                ∃ j : Fin (m + 3), (j : ℕ) = i + 1 ∧ σ j < σ i
            have hmem : (⟨x.1.val + 2, by omega⟩ : Fin (m + 3)) ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
                ⟨x.1.val + 3, by omega⟩, rfl, hk2desc⟩
            change F.card = _
            rw [show F.card = 1 + (F.erase ⟨x.1.val + 2, by omega⟩).card by
              rw [add_comm 1, Finset.card_erase_add_one hmem]]
            congr 1
            have hne_des1 (i j : Fin (m + 3)) (hj : (j : ℕ) = i + 1) (hlt : σ j < σ i) :
                i.val ≠ x.1.val + 1 := fun e => by
              rw [Fin.lt_def, p2LiftAtoD1_val_eq1 _ _ i e,
                p2LiftAtoD1_val_eq2 _ _ j (by omega)] at hlt
              omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 3, by
                have hne2 : i.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                have hne1 := hne_des1 i j hj hlt
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              have hne2 : i.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only at hik
              have hne1 := hne_des1 i j hj hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 3, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftAtoD1_val_gt _ _ i (by omega),
                p2LiftAtoD1_val_gt _ _ j (by omega)] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              have hne1b : i₁.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have hne2b : i₂.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              obtain ⟨h1, j₁, hj₁, hlt₁⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2
              obtain ⟨h2, j₂, hj₂, hlt₂⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2
              have hne1a := hne_des1 i₁ j₁ hj₁ hlt₁
              have hne2a := hne_des1 i₂ j₂ hj₂ hlt₂
              have hv : i₁.val - 3 = i₂.val - 3 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 3, by omega⟩, ?_, Fin.ext (by simp)⟩
              refine Finset.mem_erase.mpr ⟨fun e => by
                have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 3, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega)]; exact hlt
          have hrm : rmaxR ⟨x.1.val + 1, by omega⟩ σ = 1 + rmaxR x.1 x.2 := by
            unfold rmaxR
            let F := Finset.univ.filter fun i : Fin (m + 3) =>
              (⟨x.1.val + 1, by omega⟩ : Fin (m + 3)).val ≤ i.val ∧
                ∀ j : Fin (m + 3), i < j → σ j < σ i
            have hmem : (⟨x.1.val + 2, by omega⟩ : Fin (m + 3)) ∈ F := by
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def, hσk2]
              have hne : (σ j : ℕ) ≠ m + 2 := fun e => by
                have : j = ⟨x.1.val + 2, by omega⟩ := σ.injective (Fin.ext (e.trans hσk2.symm))
                have := congrArg Fin.val this; rw [Fin.lt_def] at hj; dsimp only at this hj; omega
              have := (σ j).isLt; omega
            change F.card = _
            rw [show F.card = 1 + (F.erase ⟨x.1.val + 2, by omega⟩).card by
              rw [add_comm 1, Finset.card_erase_add_one hmem]]
            congr 1
            have hne_rm1 (i : Fin (m + 3)) (hrm' : ∀ j : Fin (m + 3), i < j → σ j < σ i) :
                i.val ≠ x.1.val + 1 := fun e => by
              have hlt := hrm' ⟨x.1.val + 2, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftAtoD1_val_eq1 _ _ i e, hσk2] at hlt; omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 3, by
                have hne2 : i.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                have hne1 := hne_rm1 i hrm'
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              have hne2 : i.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only at hik
              have hne1 := hne_rm1 i hrm'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj; dsimp only at hj
              have hlt := hrm' ⟨j.val + 3, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftAtoD1_val_gt _ _ i (by omega), hσge j (by omega)] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              have hne1b : i₁.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have hne2b : i₂.val ≠ x.1.val + 2 := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              obtain ⟨h1, hrm1⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2
              obtain ⟨h2, hrm2⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2
              have hne1a := hne_rm1 i₁ hrm1
              have hne2a := hne_rm1 i₂ hrm2
              have hv : i₁.val - 3 = i₂.val - 3 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 3, by omega⟩, ?_, Fin.ext (by simp)⟩
              refine Finset.mem_erase.mpr ⟨fun e => by
                have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj ⊢; dsimp only at hj
              rw [hσge i hik, p2LiftAtoD1_val_gt _ _ j (by omega)]
              exact hrm' ⟨j.val - 3, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
          simp only [wP2, σ, hasc, hdes, hrm, pow_add, pow_one]
          ring
    -- Third piece: R[1] ≠ n - 1  <-->  p2D1 on Fin (n - 2)
    have hD1_part : ∑ x ∈ Finset.filter (fun x : Fin n × Equiv.Perm (Fin n) =>
          ¬ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) = x.1.val + 1)
          (Finset.univ.filter fun x : Fin n × Equiv.Perm (Fin n) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) ∧
              (x.2 x.1 : ℕ) + 1 ≠ n ∧ (x.2.symm ⟨n - 2, by omega⟩ : ℕ) < x.1.val),
        wP2 x.1 x.2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
          if h : n - 2 < 3 then 0
          else ∑ x ∈ Finset.univ.filter (fun x : Fin (n - 2) × Equiv.Perm (Fin (n - 2)) =>
            ValidLR x.1 x.2 ∧ x.1.val ≤ (x.2.symm ⟨n - 2 - 1, by omega⟩ : ℕ) ∧
              (x.2 x.1 : ℕ) + 1 ≠ n - 2 ∧ (x.2.symm ⟨n - 2 - 2, by omega⟩ : ℕ) < x.1.val),
            wP2 x.1 x.2 := by
      by_cases hn5 : n < 5
      · simp only [show n - 2 < 3 by omega, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨⟨hv, htop, hR0, hm2⟩, hne_top⟩ := hx
        exfalso
        -- Since n - 1 ∈ R and not at k or k + 1, k + 2 ≤ ptop < n; and n - 2 ∈ L so 1 ≤ k;
        -- thus n ≥ 4. If n = 4, k = 1, ptop = 3, R[0] = 1, L[0] = 2, so R[1] = 0, adjacent to R[0]
        -- = 1!
        have hk1 : 1 ≤ x.1.val := by omega
        have hptop_ge : x.1.val + 2 ≤ (x.2.symm ⟨n - 1, by omega⟩ : ℕ) := by
          have hne0 : (x.2.symm ⟨n - 1, by omega⟩ : ℕ) ≠ x.1.val := fun e => by
            have : x.2 x.1 = ⟨n - 1, by omega⟩ := by
              rw [← show x.2.symm ⟨n - 1, by omega⟩ = x.1 from Fin.ext e]
              exact x.2.apply_symm_apply _
            have := congrArg Fin.val this; dsimp only at this; omega
          omega
        have hn4 : n = 4 := by have := (x.2.symm ⟨n - 1, by omega⟩).isLt; omega
        subst hn4
        have htop' : x.1.val ≤ (x.2.symm 3 : ℕ) := htop
        have hne_top' : (x.2.symm 3 : ℕ) ≠ x.1.val + 1 := hne_top
        have hm2' : (x.2.symm 2 : ℕ) < x.1.val := hm2
        have hk1 : x.1.val = 1 := by
          have hne0 : (x.2.symm 3 : ℕ) ≠ x.1.val := fun e => by
            have : (x.2 x.1 : ℕ) = 3 := by
              have h1 : x.2.symm 3 = x.1 := Fin.ext e
              simpa [h1] using congrArg Fin.val (x.2.apply_symm_apply 3)
            omega
          have := (x.2.symm 3).isLt; omega
        have hk : x.1 = 1 := Fin.ext (by change x.1.val = 1; omega)
        have hR0eq : (x.2 1 : ℕ) = 1 := by
          rcases (p2D_R0_cases hv htop hR0).2 with ⟨_, h⟩ | ⟨hge, _⟩
          · rw [← hk]; omega
          · exact absurd hm2 (not_lt.mpr hge)
        have hL0eq : (x.2 0 : ℕ) = 2 := by
          have : x.2.symm 2 = 0 := Fin.ext (by change (x.2.symm 2 : ℕ) = 0; omega)
          rw [← this]; exact congrArg Fin.val (x.2.apply_symm_apply 2)
        have hR2eq : (x.2 3 : ℕ) = 3 := by
          have hne0 : (x.2.symm 3 : ℕ) ≠ x.1.val := fun e => by
            have : (x.2 x.1 : ℕ) = 3 := by
              have h1 : x.2.symm 3 = x.1 := Fin.ext e
              simpa [h1] using congrArg Fin.val (x.2.apply_symm_apply 3)
            omega
          have : x.2.symm 3 = 3 := Fin.ext (by
            change (x.2.symm 3 : ℕ) = 3
            have := (x.2.symm 3).isLt; omega)
          rw [← this]; exact congrArg Fin.val (x.2.apply_symm_apply 3)
        have hR1eq : (x.2 2 : ℕ) = 0 := by
          have hlt := (x.2 2).isLt
          have hne0 : (x.2 2 : ℕ) ≠ 2 := fun e => by
            have := congrArg Fin.val (x.2.injective (Fin.ext (e.trans hL0eq.symm))); simp at this
          have hne1 : (x.2 2 : ℕ) ≠ 1 := fun e => by
            have := congrArg Fin.val (x.2.injective (Fin.ext (e.trans hR0eq.symm))); simp at this
          have hne3 : (x.2 2 : ℕ) ≠ 3 := fun e => by
            have := congrArg Fin.val (x.2.injective (Fin.ext (e.trans hR2eq.symm))); simp at this
          omega
        exact (hv.2.1 1 2 (by rw [hk]) rfl).2 (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hm3 : 3 ≤ m := by omega
        simp only [Nat.add_sub_cancel, show ¬ (m < 3) by omega, ↓reduceDIte]
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij
          (fun x _ => (⟨x.1.val + 1, by omega⟩, p2LiftD1toD1 hm3 x.1 x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          let σ := p2LiftD1toD1 hm3 x.1 x.2
          have hR0 : (x.2 x.1 : ℕ) + 3 = m := by
            rcases (p2D_R0_cases hx.1 hx.2.1 hx.2.2.1).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · exact h
            · exact absurd hx.2.2.2 (not_lt.mpr hge)
          have hlift_lt (a b : Fin m) :
              (if (a : ℕ) + 1 = m then m + 1 else (a : ℕ)) <
                (if (b : ℕ) + 1 = m then m + 1 else (b : ℕ)) ↔ a < b := by
            rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
          have hlift_L (i : Fin (m + 2)) (hi : i.val < x.1.val) :
              (σ i : ℕ) = x.2 ⟨i.val, by omega⟩ := by
            rw [p2LiftD1toD1_val_lt _ _ _ i hi]
            have hne : (x.2 ⟨i.val, by omega⟩ : ℕ) + 1 ≠ m := fun e => by
              have : x.2.symm ⟨m - 1, by omega⟩ = ⟨i.val, by omega⟩ :=
                x.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              have := congrArg Fin.val this; dsimp only at this; omega
            simp only [hne, ↓reduceIte]
          have hσk : (σ ⟨x.1.val, by omega⟩ : ℕ) = m := p2LiftD1toD1_val_eq0 _ _ _ _ rfl
          have hσk1 : (σ ⟨x.1.val + 1, by omega⟩ : ℕ) = m - 1 := p2LiftD1toD1_val_eq1 _ _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) :
              (σ ⟨i.val + 2, by omega⟩ : ℕ) =
                if (x.2 i : ℕ) + 1 = m then m + 1 else (x.2 i : ℕ) := by
            rw [p2LiftD1toD1_val_gt _ _ _ _ (by dsimp only; omega),
              show (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hsym_top : (σ.symm ⟨m + 2 - 1, by omega⟩ : ℕ) = (x.2.symm ⟨m - 1,
            by omega⟩ : ℕ) + 2 := by
            let pt := x.2.symm ⟨m - 1, by omega⟩
            have hptv : (x.2 pt : ℕ) = m - 1 := congrArg Fin.val (x.2.apply_symm_apply _)
            have : σ ⟨pt.val + 2, by omega⟩ = ⟨m + 2 - 1, by omega⟩ := by
              apply Fin.ext; rw [hσge pt hx.2.1, hptv]; dsimp only; split_ifs <;> omega
            have h1 : σ.symm ⟨m + 2 - 1, by omega⟩ = ⟨pt.val + 2, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply, this])
            exact congrArg Fin.val h1
          have hsym_m : (σ.symm ⟨m, by omega⟩ : ℕ) = x.1.val := by
            have : σ.symm ⟨m, by omega⟩ = ⟨x.1.val, by omega⟩ :=
              σ.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hσk.symm)
            exact congrArg Fin.val this
          have hptop_gt : x.1.val < (x.2.symm ⟨m - 1, by omega⟩ : ℕ) := by
            let pt := x.2.symm ⟨m - 1, by omega⟩
            have hptv : (x.2 pt : ℕ) = m - 1 := congrArg Fin.val (x.2.apply_symm_apply _)
            have hne : pt.val ≠ x.1.val := fun e => by
              have : (x.2 x.1 : ℕ) = x.2 pt := congrArg (fun z => (x.2 z : ℕ)) (Fin.ext e.symm)
              rw [hptv] at this; omega
            omega
          refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
          · intro i j hij hjk
            dsimp only at hjk
            by_cases hj : j.val < x.1.val
            · have := hx.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega) hj
              rw [hlift_L i (by omega), hlift_L j hj]; exact this
            · rw [p2LiftD1toD1_val_eq0 _ _ _ j (by omega), hlift_L i (by omega)]
              have hne : (x.2 ⟨i.val, by omega⟩ : ℕ) + 1 ≠ m := fun e => by
                have : x.2.symm ⟨m - 1, by omega⟩ = ⟨i.val, by omega⟩ :=
                  x.2.injective (by
                    rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
                have := congrArg Fin.val this; dsimp only at this; omega
              have := (x.2 ⟨i.val, by omega⟩).isLt; omega
          · intro i j hi hij
            dsimp only at hi
            by_cases hi1 : i.val = x.1.val + 1
            · rw [p2LiftD1toD1_val_eq1 _ _ _ i hi1,
                p2LiftD1toD1_val_gt _ _ _ j (by omega),
                show (⟨j.val - 2, by omega⟩ : Fin m) = x.1 from Fin.ext (by dsimp only; omega)]
              split_ifs <;> omega
            · have hsub := hx.1.2.1 ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
                (by dsimp only; omega) (by dsimp only; omega)
              rw [p2LiftD1toD1_val_gt _ _ _ i (by omega),
                p2LiftD1toD1_val_gt _ _ _ j (by omega)]
              have ha := (x.2 ⟨i.val - 2, by omega⟩).isLt
              have hb := (x.2 ⟨j.val - 2, by omega⟩).isLt
              split_ifs <;> omega
          · intro i a b hi hia hab h
            dsimp only at hi
            rw [Fin.lt_def] at hia hab
            by_cases hi1 : i.val = x.1.val + 1
            · have h1 := h.1; have h2 := h.2
              rw [Fin.lt_def, p2LiftD1toD1_val_eq1 _ _ _ i hi1] at h1 h2
              have hne_a : (σ a : ℕ) ≠ m := fun e => by
                have : a = ⟨x.1.val, by omega⟩ := σ.injective (Fin.ext (e.trans hσk.symm))
                have := congrArg Fin.val this; dsimp only at this; omega
              have hne_b : (σ b : ℕ) ≠ m := fun e => by
                have : b = ⟨x.1.val, by omega⟩ := σ.injective (Fin.ext (e.trans hσk.symm))
                have := congrArg Fin.val this; dsimp only at this; omega
              have hne_ab : (σ a : ℕ) ≠ σ b := fun e => by
                have := congrArg Fin.val (σ.injective (Fin.ext e)); omega
              have ha := (σ a).isLt; have hb := (σ b).isLt
              change m - 1 < (σ a : ℕ) at h1; change m - 1 < (σ b : ℕ) at h2
              omega
            · have h1 := h.1; have h2 := h.2
              rw [Fin.lt_def, p2LiftD1toD1_val_gt _ _ _ i (by omega),
                p2LiftD1toD1_val_gt _ _ _ a (by omega), hlift_lt] at h1
              rw [Fin.lt_def, p2LiftD1toD1_val_gt _ _ _ i (by omega),
                p2LiftD1toD1_val_gt _ _ _ b (by omega), hlift_lt] at h2
              exact hx.1.2.2 ⟨i.val - 2, by omega⟩ ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩
                (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
                (by rw [Fin.lt_def]; dsimp only; omega) ⟨h1, h2⟩
          · rw [hsym_top]; omega
          · rw [hσk1]; omega
          · rw [hsym_m]; omega
          · rw [hsym_top]; omega
        · intro x₁ _ x₂ _ h
          have hk : x₁.1 = x₂.1 := Fin.ext (by
            have := congrArg (fun p => p.1.val) h; dsimp only at this; omega)
          cases x₁; cases x₂; dsimp only at hk; subst hk
          exact Prod.ext rfl (p2LiftD1toD1_injective hm3 _ (congrArg Prod.snd h))
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨⟨hv, htop, hR0, hm2⟩, hne_top⟩ := hy
          have hk0 : 1 ≤ y.1.val := by omega
          have hR0eq : (y.2 y.1 : ℕ) = m - 1 := by
            rcases (p2D_R0_cases hv htop hR0).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · omega
            · exact absurd hm2 (not_lt.mpr hge)
          have hLm1 : (y.2 ⟨y.1.val - 1, by omega⟩ : ℕ) = m := by
            let p1 := y.2.symm ⟨m, by omega⟩
            have hp1v : (y.2 p1 : ℕ) = m := congrArg Fin.val (y.2.apply_symm_apply _)
            have hp1_eq : p1.val + 1 = y.1.val := by
              by_contra hne
              have hylt : y.1.val < m + 2 := y.1.isLt
              have := hv.1 p1 ⟨p1.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              rw [hp1v] at this
              have := (y.2 ⟨p1.val + 1, by omega⟩).isLt; omega
            have : p1 = ⟨y.1.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← this]; exact hp1v
          have hptop_ge : y.1.val + 2 ≤ (y.2.symm ⟨m + 1, by omega⟩ : ℕ) := by
            let pt := y.2.symm ⟨m + 1, by omega⟩
            have hptv : (y.2 pt : ℕ) = m + 1 := congrArg Fin.val (y.2.apply_symm_apply _)
            have hne0 : pt.val ≠ y.1.val := fun e => by
              have : (y.2 y.1 : ℕ) = y.2 pt := congrArg (fun z => (y.2 z : ℕ)) (Fin.ext e.symm)
              rw [hptv] at this; omega
            have htop' : y.1.val ≤ pt.val := htop
            have hne1 : pt.val ≠ y.1.val + 1 := hne_top
            omega
          have hklt : y.1.val - 1 < m := by have := (y.2.symm ⟨m + 1, by omega⟩).isLt; omega
          have hm2_in_L : (y.2.symm ⟨m - 2, by omega⟩ : ℕ) < y.1.val - 1 := by
            have hk1 : y.1.val + 1 < m + 2 := by have := (y.2.symm ⟨m + 1, by omega⟩).isLt; omega
            have hR1ne_m1 : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) ≠ m - 1 := fun e => by
              have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hR0eq.symm)))
              dsimp only at this; omega
            have hR1ne_m : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) ≠ m := fun e => by
              have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hLm1.symm)))
              dsimp only at this; omega
            have hR1ne_top : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) ≠ m + 1 := fun e => by
              have : y.2.symm ⟨m + 1, by omega⟩ = ⟨y.1.val + 1, hk1⟩ :=
                y.2.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext e.symm)
              exact hne_top (congrArg Fin.val this)
            have hR1ne_m2 : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) ≠ m - 2 := fun e =>
              (hv.2.1 y.1 ⟨y.1.val + 1, hk1⟩ le_rfl rfl).2 (by omega)
            have hR1lt : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) < m - 2 := by
              have := (y.2 ⟨y.1.val + 1, hk1⟩).isLt; omega
            let pm2 := y.2.symm ⟨m - 2, by omega⟩
            have hpm2v : (y.2 pm2 : ℕ) = m - 2 := congrArg Fin.val (y.2.apply_symm_apply _)
            have hpm2_lt : pm2.val < y.1.val := by
              by_contra hge; push Not at hge
              have hne0 : pm2.val ≠ y.1.val := fun e => by
                have : (y.2 y.1 : ℕ) = y.2 pm2 := congrArg (fun z => (y.2 z : ℕ)) (Fin.ext e.symm)
                rw [hpm2v] at this; omega
              have hne1 : pm2.val ≠ y.1.val + 1 := fun e => by
                have : (y.2 ⟨y.1.val + 1, hk1⟩ : ℕ) = y.2 pm2 :=
                  congrArg (fun z => (y.2 z : ℕ)) (Fin.ext e.symm)
                rw [hpm2v] at this; omega
              let pt := y.2.symm ⟨m + 1, by omega⟩
              have hptv : (y.2 pt : ℕ) = m + 1 := congrArg Fin.val (y.2.apply_symm_apply _)
              have hne_pt : pm2.val ≠ pt.val := fun e => by
                have := congrArg Fin.val (congrArg y.2 (Fin.ext e : pm2 = pt))
                rw [hpm2v, hptv] at this; omega
              have hs1 : y.2 ⟨y.1.val + 1, hk1⟩ < y.2 pm2 := by rw [Fin.lt_def, hpm2v]; omega
              have hs2 : y.2 ⟨y.1.val + 1, hk1⟩ < y.2 pt := by rw [Fin.lt_def, hptv]; omega
              rcases lt_or_gt_of_ne (fun e => hne_pt (congrArg Fin.val e)) with h | h
              · exact hv.2.2 ⟨y.1.val + 1, hk1⟩ pm2 pt (by dsimp only; omega)
                  (by rw [Fin.lt_def]; dsimp only; omega) h ⟨hs1, hs2⟩
              · exact hv.2.2 ⟨y.1.val + 1, hk1⟩ pt pm2 (by dsimp only; omega)
                  (by rw [Fin.lt_def]; dsimp only; omega) h ⟨hs2, hs1⟩
            have hne_Lm1 : pm2.val ≠ y.1.val - 1 := fun e => by
              have : (y.2 ⟨y.1.val - 1, by omega⟩ : ℕ) = y.2 pm2 :=
                congrArg (fun z => (y.2 z : ℕ)) (Fin.ext e.symm)
              rw [hpm2v] at this; omega
            omega
          let unlift (v : Fin (m + 2)) (hv1 : (v : ℕ) ≠ m) (hv2 : (v : ℕ) ≠ m - 1) : Fin m :=
            ⟨if (v : ℕ) = m + 1 then m - 1 else (v : ℕ), by have := v.isLt; split_ifs <;> omega⟩
          have hne_both (i : Fin m) :
              (if i.val < y.1.val - 1 then (y.2 ⟨i.val, by omega⟩ : ℕ)
               else (y.2 ⟨i.val + 2, by omega⟩ : ℕ)) ≠ m ∧
              (if i.val < y.1.val - 1 then (y.2 ⟨i.val, by omega⟩ : ℕ)
               else (y.2 ⟨i.val + 2, by omega⟩ : ℕ)) ≠ m - 1 := by
            have hne_j (j : Fin (m + 2)) (hj1 : j.val ≠ y.1.val - 1) (hj2 : j.val ≠ y.1.val) :
                (y.2 j : ℕ) ≠ m ∧ (y.2 j : ℕ) ≠ m - 1 :=
              ⟨fun e => hj1 (by
                have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hLm1.symm)))
                dsimp only at this; omega),
               fun e => hj2 (by
                have := congrArg Fin.val (y.2.injective (Fin.ext (e.trans hR0eq.symm))); omega)⟩
            split_ifs with hi
            · exact hne_j ⟨i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            · exact hne_j ⟨i.val + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          let π : Equiv.Perm (Fin m) := Equiv.ofBijective
            (fun i => unlift (if i.val < y.1.val - 1 then y.2 ⟨i.val, by omega⟩
              else y.2 ⟨i.val + 2, by omega⟩)
              (by have h := (hne_both i).1; by_cases hi : i.val < y.1.val - 1 <;>
                simp only [hi, ↓reduceIte] at h ⊢ <;> exact h)
              (by have h := (hne_both i).2; by_cases hi : i.val < y.1.val - 1 <;>
                simp only [hi, ↓reduceIte] at h ⊢ <;> exact h))
            ((Finite.injective_iff_bijective).mp fun i j hij => by
              have hunlift (a b : Fin (m + 2)) (ha1 : (a : ℕ) ≠ m) (ha2 : (a : ℕ) ≠ m - 1)
                  (hb1 : (b : ℕ) ≠ m) (hb2 : (b : ℕ) ≠ m - 1)
                  (he : (if (a : ℕ) = m + 1 then m - 1 else (a : ℕ)) =
                    if (b : ℕ) = m + 1 then m - 1 else (b : ℕ)) : a = b := by
                have := a.isLt; have := b.isLt; exact Fin.ext (by split_ifs at he <;> omega)
              have hv' := congrArg Fin.val hij
              dsimp only [unlift] at hv'
              have heq := congrArg Fin.val (hunlift
                (if i.val < y.1.val - 1 then y.2 ⟨i.val, by omega⟩ else y.2 ⟨i.val + 2, by omega⟩)
                (if j.val < y.1.val - 1 then y.2 ⟨j.val, by omega⟩ else y.2 ⟨j.val + 2, by omega⟩)
                (by have h := (hne_both i).1; by_cases hi : i.val < y.1.val - 1 <;>
                  simp only [hi, ↓reduceIte] at h ⊢ <;> exact h)
                (by have h := (hne_both i).2; by_cases hi : i.val < y.1.val - 1 <;>
                  simp only [hi, ↓reduceIte] at h ⊢ <;> exact h)
                (by have h := (hne_both j).1; by_cases hj : j.val < y.1.val - 1 <;>
                  simp only [hj, ↓reduceIte] at h ⊢ <;> exact h)
                (by have h := (hne_both j).2; by_cases hj : j.val < y.1.val - 1 <;>
                  simp only [hj, ↓reduceIte] at h ⊢ <;> exact h)
                hv')
              split_ifs at heq
              · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this
                exact Fin.ext this
              · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this; omega
              · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this; omega
              · have := congrArg Fin.val (y.2.injective (Fin.ext heq)); dsimp only at this
                exact Fin.ext (by omega))
          have hπ_eq : p2LiftD1toD1 hm3 ⟨y.1.val - 1, hklt⟩ π = y.2 := by
            apply Equiv.ext; intro i; apply Fin.ext
            by_cases h1 : i.val < y.1.val - 1
            · rw [p2LiftD1toD1_val_lt _ _ _ i h1]
              simp only [π, Equiv.ofBijective_apply, unlift, h1, ↓reduceIte]
              have hne1 : (y.2 i : ℕ) ≠ m := by
                have h := (hne_both ⟨i.val, by omega⟩).1; simp only [h1, ↓reduceIte] at h; exact h
              have hne2 : (y.2 i : ℕ) ≠ m - 1 := by
                have h := (hne_both ⟨i.val, by omega⟩).2; simp only [h1, ↓reduceIte] at h; exact h
              have := (y.2 i).isLt
              change (if (if (y.2 i : ℕ) = m + 1 then m - 1 else (y.2 i : ℕ)) + 1 = m then m + 1
                else if (y.2 i : ℕ) = m + 1 then m - 1 else (y.2 i : ℕ)) = (y.2 i : ℕ)
              split_ifs <;> omega
            · by_cases h2 : i.val = y.1.val - 1
              · rw [p2LiftD1toD1_val_eq0 _ _ _ i h2]
                have : i = ⟨y.1.val - 1, by omega⟩ := Fin.ext h2; rw [this, hLm1]
              · by_cases h3 : i.val = y.1.val
                · rw [p2LiftD1toD1_val_eq1 _ _ _ i (by dsimp only; omega)]
                  have : i = y.1 := Fin.ext h3; rw [this, hR0eq]
                · rw [p2LiftD1toD1_val_gt _ _ _ i (by dsimp only; omega)]
                  have hge : ¬ (i.val - 2 < y.1.val - 1) := by omega
                  have hieq : (⟨(i.val - 2) + 2, by omega⟩ : Fin (m + 2)) = i :=
                    Fin.ext (by dsimp only; omega)
                  simp only [π, Equiv.ofBijective_apply, unlift, hge, ↓reduceIte, hieq]
                  have hyeq : (y.2 ⟨(i.val - 2) + 2, by omega⟩ : ℕ) = y.2 i :=
                    congrArg (fun z => (y.2 z : ℕ)) hieq
                  have hne1 : (y.2 i : ℕ) ≠ m := by
                    have h := (hne_both ⟨i.val - 2, by omega⟩).1
                    simp only [hge, ↓reduceIte] at h; rw [hyeq] at h; exact h
                  have hne2 : (y.2 i : ℕ) ≠ m - 1 := by
                    have h := (hne_both ⟨i.val - 2, by omega⟩).2
                    simp only [hge, ↓reduceIte] at h; rw [hyeq] at h; exact h
                  have := (y.2 i).isLt; split_ifs <;> omega
          refine ⟨(⟨y.1.val - 1, hklt⟩, π), ?_, Prod.ext (Fin.ext (by dsimp only; omega)) hπ_eq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hσge (i : Fin m) (hi : y.1.val - 1 ≤ i.val) :
              (y.2 ⟨i.val + 2, by omega⟩ : ℕ) =
                if (π i : ℕ) + 1 = m then m + 1 else (π i : ℕ) := by
            rw [← hπ_eq, p2LiftD1toD1_val_gt _ _ _ _ (by dsimp only; omega),
              show (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hlift_lt (a b : Fin m) :
              (if (a : ℕ) + 1 = m then m + 1 else (a : ℕ)) <
                (if (b : ℕ) + 1 = m then m + 1 else (b : ℕ)) ↔ a < b := by
            rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
          have htop_pi : y.1.val - 1 ≤ (π.symm ⟨m - 1, by omega⟩ : ℕ) := by
            by_contra hlt; push Not at hlt
            let pt := π.symm ⟨m - 1, by omega⟩
            have hptv : (π pt : ℕ) = m - 1 := congrArg Fin.val (π.apply_symm_apply _)
            have : y.2 ⟨pt.val, by omega⟩ = ⟨m + 1, by omega⟩ := by
              apply Fin.ext; rw [← hπ_eq, p2LiftD1toD1_val_lt _ _ _ _ hlt, hptv]
              dsimp only; split_ifs <;> omega
            have h1 : y.2.symm ⟨m + 1, by omega⟩ = ⟨pt.val, by omega⟩ :=
              y.2.injective (by rw [Equiv.apply_symm_apply, this])
            have := congrArg Fin.val h1; dsimp only at this; omega
          have hlift_L (i : Fin m) (hi : i.val < y.1.val - 1) : (y.2 ⟨i.val,
            by omega⟩ : ℕ) = π i := by
            rw [← hπ_eq, p2LiftD1toD1_val_lt _ _ _ _ hi]
            have hne : (π i : ℕ) + 1 ≠ m := fun e => by
              have : π.symm ⟨m - 1, by omega⟩ = i :=
                π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              have := congrArg Fin.val this; omega
            simp only [hne, ↓reduceIte]
          have hm2_pi : (π.symm ⟨m - 2, by omega⟩ : ℕ) < y.1.val - 1 := by
            let pm2 := y.2.symm ⟨m - 2, by omega⟩
            have hval : (π ⟨pm2.val, by omega⟩ : ℕ) = m - 2 := by
              have h1 := hlift_L ⟨pm2.val, by omega⟩ hm2_in_L
              dsimp only at h1
              have h2 : (y.2 ⟨pm2.val, by omega⟩ : ℕ) = m - 2 := by
                have h3 : (y.2 pm2 : ℕ) = m - 2 := congrArg Fin.val (y.2.apply_symm_apply _)
                have : (⟨pm2.val, by omega⟩ : Fin (m + 2)) = pm2 := Fin.ext rfl
                rw [this, h3]
              omega
            have : π.symm ⟨m - 2, by omega⟩ = ⟨pm2.val, by omega⟩ :=
              π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
            rw [this]; exact hm2_in_L
          refine ⟨⟨?_, ?_, ?_⟩, htop_pi, ?_, hm2_pi⟩
          · intro i j hij hjk
            dsimp only at hjk
            have := hv.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by dsimp only; omega)
              (by dsimp only; omega)
            rw [hlift_L i (by omega), hlift_L j hjk] at this; exact this
          · intro i j hi hij
            dsimp only at hi
            have := hv.2.1 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
              (by dsimp only; omega) (by dsimp only; omega)
            rw [hσge i hi, hσge j (by omega)] at this
            have ha := (π i).isLt; have hb := (π j).isLt
            have hne_i : (π i : ℕ) ≠ m - 2 := fun e => by
              have : π.symm ⟨m - 2, by omega⟩ = i :=
                π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              have := congrArg Fin.val this; omega
            have hne_j : (π j : ℕ) ≠ m - 2 := fun e => by
              have : π.symm ⟨m - 2, by omega⟩ = j :=
                π.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))
              have := congrArg Fin.val this; omega
            split_ifs at this <;> omega
          · intro i a b hi hia hab h
            dsimp only at hi
            rw [Fin.lt_def] at hia hab
            refine hv.2.2 ⟨i.val + 2, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩
              (by dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
              (by rw [Fin.lt_def]; dsimp only; omega) ⟨?_, ?_⟩
            · rw [Fin.lt_def, hσge i hi, hσge a (by omega), hlift_lt]; exact h.1
            · rw [Fin.lt_def, hσge i hi, hσge b (by omega), hlift_lt]; exact h.2
          · intro e
            have h1 := hσge ⟨y.1.val - 1, hklt⟩ le_rfl
            simp only [e, ↓reduceIte] at h1
            have : y.2.symm ⟨m + 1, by omega⟩ = ⟨y.1.val + 1, by omega⟩ :=
              y.2.injective (by
                rw [Equiv.apply_symm_apply]; apply Fin.ext
                have : (⟨(y.1.val - 1) + 2, by omega⟩ : Fin (m + 2)) = ⟨y.1.val + 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [← this]; exact h1.symm)
            exact hne_top (congrArg Fin.val this)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let σ := p2LiftD1toD1 hm3 x.1 x.2
          have hR0 : (x.2 x.1 : ℕ) + 3 = m := by
            rcases (p2D_R0_cases hx.1 hx.2.1 hx.2.2.1).2 with ⟨_, h⟩ | ⟨hge, _⟩
            · exact h
            · exact absurd hx.2.2.2 (not_lt.mpr hge)
          have hσk1 : (σ ⟨x.1.val + 1, by omega⟩ : ℕ) = m - 1 := p2LiftD1toD1_val_eq1 _ _ _ _ rfl
          have hσge (i : Fin m) (hi : x.1.val ≤ i.val) :
              (σ ⟨i.val + 2, by omega⟩ : ℕ) =
                if (x.2 i : ℕ) + 1 = m then m + 1 else (x.2 i : ℕ) := by
            rw [p2LiftD1toD1_val_gt _ _ _ _ (by dsimp only; omega),
              show (⟨i.val + 2 - 2, by omega⟩ : Fin m) = i from Fin.ext (by simp)]
          have hlift_lt (a b : Fin m) :
              (if (a : ℕ) + 1 = m then m + 1 else (a : ℕ)) <
                (if (b : ℕ) + 1 = m then m + 1 else (b : ℕ)) ↔ a < b := by
            rw [Fin.lt_def]; have := a.isLt; have := b.isLt; split_ifs <;> omega
          have hk1desc : σ ⟨x.1.val + 2, by omega⟩ < σ ⟨x.1.val + 1, by omega⟩ := by
            rw [Fin.lt_def, hσk1, hσge x.1 le_rfl]; split_ifs <;> omega
          have hasc : ascR ⟨x.1.val + 1, by omega⟩ σ = ascR x.1 x.2 := by
            unfold ascR
            have hne_asc (i j : Fin (m + 2)) (hj : (j : ℕ) = i + 1) (hlt : σ i < σ j) :
                i.val ≠ x.1.val + 1 := fun e => by
              rw [Fin.lt_def, p2LiftD1toD1_val_eq1 _ _ _ i e,
                p2LiftD1toD1_val_gt _ _ _ j (by omega),
                show (⟨j.val - 2,
                  by omega⟩ : Fin m) = x.1 from Fin.ext (by dsimp only; omega)] at hlt
              split_ifs at hlt <;> omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 2, by
                obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
                have hne := hne_asc i j hj hlt
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              dsimp only at hik
              have hne := hne_asc i j hj hlt
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 2, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftD1toD1_val_gt _ _ _ i (by omega),
                p2LiftD1toD1_val_gt _ _ _ j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              obtain ⟨h1, j₁, hj₁, hlt₁⟩ := (Finset.mem_filter.mp hi₁).2
              obtain ⟨h2, j₂, hj₂, hlt₂⟩ := (Finset.mem_filter.mp hi₂).2
              have hne1 := hne_asc i₁ j₁ hj₁ hlt₁
              have hne2 := hne_asc i₂ j₂ hj₂ hlt₂
              have hv : i₁.val - 2 = i₂.val - 2 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 2, by omega⟩, ?_, Fin.ext (by simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 2, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega), hlift_lt]; exact hlt
          have hdes : desR ⟨x.1.val + 1, by omega⟩ σ = 1 + desR x.1 x.2 := by
            unfold desR
            let F := Finset.univ.filter fun i : Fin (m + 2) =>
              (⟨x.1.val + 1, by omega⟩ : Fin (m + 2)).val ≤ i.val ∧
                ∃ j : Fin (m + 2), (j : ℕ) = i + 1 ∧ σ j < σ i
            have hmem : (⟨x.1.val + 1, by omega⟩ : Fin (m + 2)) ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ⟨x.1.val + 2, by omega⟩, rfl,
                hk1desc⟩
            change F.card = _
            rw [show F.card = 1 + (F.erase ⟨x.1.val + 1, by omega⟩).card by
              rw [add_comm 1, Finset.card_erase_add_one hmem]]
            congr 1
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 2, by
                have hne : i.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
                have hik := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.1
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              have hne : i.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
              dsimp only at hik
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val - 2, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, p2LiftD1toD1_val_gt _ _ _ i (by omega),
                p2LiftD1toD1_val_gt _ _ _ j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              have hne1 : i₁.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi₁).1 (Fin.ext e)
              have hne2 : i₂.val ≠ x.1.val + 1 := fun e => (Finset.mem_erase.mp hi₂).1 (Fin.ext e)
              have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₁).2).2.1
              have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₂).2).2.1
              have hv : i₁.val - 2 = i₂.val - 2 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, j, hj, hlt⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 2, by omega⟩, ?_, Fin.ext (by simp)⟩
              refine Finset.mem_erase.mpr ⟨fun e => by
                have := congrArg Fin.val e; dsimp only at this; omega, ?_⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, ⟨j.val + 2, by omega⟩, by dsimp only; omega, ?_⟩
              rw [Fin.lt_def, hσge i hik, hσge j (by omega), hlift_lt]; exact hlt
          have hrm : rmaxR ⟨x.1.val + 1, by omega⟩ σ = rmaxR x.1 x.2 := by
            unfold rmaxR
            let pt := x.2.symm ⟨m - 1, by omega⟩
            have hptv : (x.2 pt : ℕ) = m - 1 := congrArg Fin.val (x.2.apply_symm_apply _)
            have hpt_val : (σ ⟨pt.val + 2, by omega⟩ : ℕ) = m + 1 := by
              rw [hσge pt hx.2.1, hptv]; split_ifs <;> omega
            have hne_rm (i : Fin (m + 2)) (hrm' : ∀ j : Fin (m + 2), i < j → σ j < σ i) :
                i.val ≠ x.1.val + 1 := fun e => by
              have hlt := hrm' ⟨pt.val + 2, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftD1toD1_val_eq1 _ _ _ i e, hpt_val] at hlt; omega
            refine Finset.card_bij (fun i hi =>
              (⟨i.val - 2, by
                obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
                have hne := hne_rm i hrm'
                dsimp only at hik; omega⟩ : Fin m)) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
              dsimp only at hik
              have hne := hne_rm i hrm'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj; dsimp only at hj
              have hlt := hrm' ⟨j.val + 2, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
              rw [Fin.lt_def, p2LiftD1toD1_val_gt _ _ _ i (by omega),
                hσge j (by omega), hlift_lt] at hlt
              exact hlt
            · intro i₁ hi₁ i₂ hi₂ h
              obtain ⟨h1, hrm1⟩ := (Finset.mem_filter.mp hi₁).2
              obtain ⟨h2, hrm2⟩ := (Finset.mem_filter.mp hi₂).2
              have hne1 := hne_rm i₁ hrm1
              have hne2 := hne_rm i₂ hrm2
              have hv : i₁.val - 2 = i₂.val - 2 := congrArg Fin.val h
              dsimp only at h1 h2; exact Fin.ext (by omega)
            · intro i hi
              obtain ⟨hik, hrm'⟩ := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val + 2, by omega⟩, ?_, Fin.ext (by simp)⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by omega, fun j hj => ?_⟩
              rw [Fin.lt_def] at hj ⊢; dsimp only at hj
              rw [hσge i hik, p2LiftD1toD1_val_gt _ _ _ j (by omega), hlift_lt]
              exact hrm' ⟨j.val - 2, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega)
          simp only [wP2, σ, hasc, hdes, hrm, add_right_comm x.1.val 1, pow_add, pow_one]
          ring
    rw [hbase, hA_part, hD1_part]

/-- **Rational generating function for king permutations avoiding $P_2$.** Let $P_2$ be the flat
partially ordered pattern of length $4$ whose second element lies below each of the other three,
and let $A_{P_2}(x; p, q, u, v)$ be the generating function of king permutations avoiding $P_2$,
in which $x$ marks length and $p$, $q$, $u$, $v$ mark ascents, descents, left-to-right maxima and
right-to-left maxima. Then $B \cdot A_{P_2} = A$ in $\mathbb{Z}[p, q, u, v][[x]]$, where
$A = \sum_{k=0}^{6} a_k x^k$ and $B = \sum_{k=0}^{6} b_k x^k$ with $a_0 = b_0 = -1$, $a_1 = -uv$,
$b_1 = 0$, $a_2 = b_2 = pqu + pquv$, $a_3 = p^2quv + pqu^2v + pqu^2v^2$, $b_3 = p^2quv$,
$a_4 = b_4 = p^2q^2uv + p^3qu^2v - p^2q^2u^2v + p^2q^2uv^2$,
$a_5 = p^3q^2u^2v + p^2q^3uv^2 + p^3q^2u^2v^2 - p^2q^2u^3v^2$,
$b_5 = p^3q^2u^2v + p^2q^3uv^2 + p^3q^2u^2v^2$ and $a_6 = b_6 = p^3q^3u^2v^2$. Since $B$ has
constant term $-1$, this determines $A_{P_2} = A / B$.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Theorem 4. -/
theorem kingFlatPOPBelowGF_one_eq :
    let p : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
    let u : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
    let v : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
    let x : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
    let c : MvPolynomial (Fin 4) ℤ → PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C
    (c (-1) + c (p * q * u + p * q * u * v) * x ^ 2 + c (p ^ 2 * q * u * v) * x ^ 3 +
        c (p ^ 2 * q ^ 2 * u * v + p ^ 3 * q * u ^ 2 * v - p ^ 2 * q ^ 2 * u ^ 2 * v +
          p ^ 2 * q ^ 2 * u * v ^ 2) * x ^ 4 +
        c (p ^ 3 * q ^ 2 * u ^ 2 * v + p ^ 2 * q ^ 3 * u * v ^ 2 + p ^ 3 * q ^ 2 * u ^ 2 * v ^ 2) *
          x ^ 5 +
        c (p ^ 3 * q ^ 3 * u ^ 2 * v ^ 2) * x ^ 6) * kingFlatPOPBelowGF 1 =
      c (-1) - c (u * v) * x + c (p * q * u + p * q * u * v) * x ^ 2 +
        c (p ^ 2 * q * u * v + p * q * u ^ 2 * v + p * q * u ^ 2 * v ^ 2) * x ^ 3 +
        c (p ^ 2 * q ^ 2 * u * v + p ^ 3 * q * u ^ 2 * v - p ^ 2 * q ^ 2 * u ^ 2 * v +
          p ^ 2 * q ^ 2 * u * v ^ 2) * x ^ 4 +
        c (p ^ 3 * q ^ 2 * u ^ 2 * v + p ^ 2 * q ^ 3 * u * v ^ 2 + p ^ 3 * q ^ 2 * u ^ 2 * v ^ 2 -
          p ^ 2 * q ^ 2 * u ^ 3 * v ^ 2) * x ^ 5 +
        c (p ^ 3 * q ^ 3 * u ^ 2 * v ^ 2) * x ^ 6 := by
  dsimp only
  have hA := p2A_eq
  have hB := p2B_eq
  have hC := p2C_eq
  have hD := p2D_eq
  have hD1 := p2D1_eq
  have hAP2 := kingFlatPOPBelowGF_one_decomp
  set P : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 0)
  set Q : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 1)
  set U : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 2)
  set V : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.C (MvPolynomial.X 3)
  set X : PowerSeries (MvPolynomial (Fin 4) ℤ) := PowerSeries.X
  simp only [map_mul, map_pow] at hA hB hC hD hD1 hAP2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one]
  -- Eliminate p2C, p2B, p2A, p2D, p2D1 purely in the commutative ring!
  have hB1 : (1 - P * Q * U * V * X ^ 2) * p2B =
      V * X + P * U * V * X ^ 2 + (1 + Q * V * X) * (1 + Q * X) * p2D1 := by
    linear_combination hB + Q * V * X * hC + (1 + Q * V * X) * hD
  have hA1 : p2A = (1 + P * U * X) * p2B := by
    linear_combination hA - hB
  have hA2 : (1 - P * Q * U * V * X ^ 2) * p2A =
      (1 + P * U * X) * (V * X + P * U * V * X ^ 2 + (1 + Q * V * X) * (1 + Q * X) * p2D1) := by
    linear_combination (1 - P * Q * U * V * X ^ 2) * hA1 + (1 + P * U * X) * hB1
  set B : PowerSeries (MvPolynomial (Fin 4) ℤ) :=
    -1 + (P * Q * U + P * Q * U * V) * X ^ 2 + P ^ 2 * Q * U * V * X ^ 3 +
      (P ^ 2 * Q ^ 2 * U * V + P ^ 3 * Q * U ^ 2 * V - P ^ 2 * Q ^ 2 * U ^ 2 * V +
        P ^ 2 * Q ^ 2 * U * V ^ 2) * X ^ 4 +
      (P ^ 3 * Q ^ 2 * U ^ 2 * V + P ^ 2 * Q ^ 3 * U * V ^ 2 +
        P ^ 3 * Q ^ 2 * U ^ 2 * V ^ 2) * X ^ 5 +
      P ^ 3 * Q ^ 3 * U ^ 2 * V ^ 2 * X ^ 6
  have hB_D1 : B * p2D1 =
      -(P ^ 2 * U * V * X ^ 3 + P ^ 3 * U ^ 2 * V * X ^ 4 +
        P ^ 2 * Q * U * V ^ 2 * X ^ 4 + P ^ 3 * Q * U ^ 2 * V ^ 2 * X ^ 5) := by
    linear_combination -(1 - P * Q * U * V * X ^ 2) * hD1 - P ^ 2 * Q * U * V * X ^ 3 * hA2
  linear_combination B * hAP2 + B * Q * U * V * X * hD + Q * U * V * X * (1 + Q * X) * hB_D1

end

end MetaMathlibExt
