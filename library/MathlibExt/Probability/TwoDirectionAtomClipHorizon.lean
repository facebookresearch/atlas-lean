/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite clipping time for two-sided atom caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan characterizes a weak source by an atom ceiling. The
simultaneous conditional caps and the finite stopping bound for deletion are local.
-/

@[expose] public section

namespace MathlibExt.Probability.TwoDirectionAtomClipHorizon

open Finset

/-- **Synchronous deletion at two incident budgets.**
A site $i$ has supply $p_i$ and two finite sets of alternatives, with respective
multipliers $a_i,b_i$. Start with the original supplies. At each step retain the least
of the supply and the two multiplied alternative sums from the previous step. When the
sites are cells of a joint table, the other entries in the row and column are possible
alternative sets. A multiplier $a$ then bounds the cell's conditional share by $a/(1+a)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan bounds single atom probabilities. This two-direction
clipping operation is defined here. -/
def clip {E : Type*} (p a b : E → ℝ) (L R : E → Finset E) : ℕ → E → ℝ
  | 0,i => p i
  | t+1,i => min (p i) (min (a i * ∑ j ∈ L i, clip p a b L R t j)
      (b i * ∑ j ∈ R i, clip p a b L R t j))

private theorem lower_child {E : Type*} (S : Finset E) (v w : E → ℝ) {a z : ℝ}
    (av : 1 ≤ a) (nn : ∀ i, 0 ≤ v i) (eq : z = a * ∑ i ∈ S, v i)
    (h : z < a * ∑ i ∈ S, w i) : ∃ j ∈ S, v j < w j ∧ v j ≤ z := by
  classical
  have lt : (∑ i ∈ S,v i) < ∑ i ∈ S,w i := by
    by_contra! no; rw [eq] at h
    exact h.not_ge (mul_le_mul_of_nonneg_left no (by linarith))
  by_contra! bad
  apply lt.not_ge; apply sum_le_sum; intro i hi
  by_contra! small
  have bigger := bad i hi small
  have s := single_le_sum (s := S) (fun j _ ↦ nn j) hi
  have sn := sum_nonneg (s := S) (fun j _ ↦ nn j)
  rw [eq] at bigger; nlinarith [mul_nonneg (sub_nonneg.mpr av) sn]

/-- **Clipping cannot keep changing longer than the site count.**
On a finite roster take nonnegative supplies, two alternative sets per site, and both
multipliers at least one everywhere. If a site's mass drops on update $t+1$, at least
$t+1$ distinct sites have mass no larger than its new mass after that update. After as
many updates as sites, another update therefore changes nothing. The resulting vector
is the greatest nonnegative retained submass bounded by its supplies and both multiplied
alternative sums simultaneously, in pointwise order. The alternative sets may be empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan's single-site cap motivates the mass constraints. The
strict-drop count and stopping bound are proved here. -/
theorem settle {E : Type*} [Fintype E] (p a b : E → ℝ) (L R : E → Finset E)
    (pos : ∀ i, 0 ≤ p i) (al : ∀ i, 1 ≤ a i) (br : ∀ i, 1 ≤ b i) :
    let x := clip p a b L R
    (∀ t i, x (t+1) i < x t i → ∃ U : Finset E, U.card = t+1 ∧ ∀ j ∈ U,x (t+1) j ≤ x (t+1) i) ∧
    (x (Fintype.card E+1) = x (Fintype.card E)) ∧
    IsGreatest {v : E → ℝ | ∀ i, 0 ≤ v i ∧ v i ≤ p i ∧
      v i ≤ a i * ∑ j ∈ L i,v j ∧ v i ≤ b i * ∑ j ∈ R i,v j} (x (Fintype.card E)) := by
  classical
  let x := clip p a b L R
  let step := fun (v : E → ℝ) i ↦ min (p i)
    (min (a i * ∑ j ∈ L i,v j) (b i * ∑ j ∈ R i,v j))
  have step_eq (t : ℕ) : x (t+1) = step (x t) := rfl
  have mono : Monotone step := by
    intro f g fg i; apply min_le_min le_rfl; apply min_le_min
    · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ ↦ fg j)) (by linarith [al i])
    · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ ↦ fg j)) (by linarith [br i])
  have nn (t : ℕ) : ∀ i, 0 ≤ x t i := by
    induction t with
    | zero => exact pos
    | succ t ih =>
      intro i; rw [step_eq]; dsimp [step]; apply le_min (pos i); apply le_min
      · exact mul_nonneg (by linarith [al i]) (sum_nonneg (fun j _ ↦ ih j))
      · exact mul_nonneg (by linarith [br i]) (sum_nonneg (fun j _ ↦ ih j))
  have down (t : ℕ) : x (t+1) ≤ x t := by
    induction t with
    | zero => exact fun i ↦ min_le_left _ _
    | succ t ih => exact mono ih
  have drop (t : ℕ) (i : E) (h : x (t+1) i < x t i) :
      ∃ U : Finset E, U.card = t+1 ∧ ∀ j ∈ U,x (t+1) j ≤ x (t+1) i := by
    induction t generalizing i with
    | zero => exact ⟨{i},by simp,by simp⟩
    | succ t ih =>
      let la := a i * ∑ j ∈ L i,x (t+1) j
      let rb := b i * ∑ j ∈ R i,x (t+1) j
      have pc : x (t+1) i ≤ p i := min_le_left _ _
      have choose : x (t+2) i = min la rb := by
        change min (p i) (min la rb) = _; apply min_eq_right
        change min (p i) (min la rb) < x (t+1) i at h
        rcases lt_or_ge (min la rb) (p i) with e | e
        · exact e.le
        · rw [min_eq_left e] at h; linarith
      have witness : ∃ j, x (t+1) j < x t j ∧ x (t+1) j ≤ x (t+2) i := by
        rcases le_total la rb with l | r
        · rw [min_eq_left l] at choose
          have ub : x (t+1) i ≤ a i * ∑ j ∈ L i,x t j :=
            (min_le_right _ _).trans (min_le_left _ _)
          obtain ⟨j,_,e,c⟩ := lower_child (L i) (x (t+1)) (x t) (al i) (nn _) choose (h.trans_le ub)
          exact ⟨j,e,c⟩
        · rw [min_eq_right r] at choose
          have ub : x (t+1) i ≤ b i * ∑ j ∈ R i,x t j :=
            (min_le_right _ _).trans (min_le_right _ _)
          obtain ⟨j,_,e,c⟩ := lower_child (R i) (x (t+1)) (x t) (br i) (nn _) choose (h.trans_le ub)
          exact ⟨j,e,c⟩
      obtain ⟨j,dec,small⟩ := witness; obtain ⟨U,size,smallU⟩ := ih j dec
      have out : i ∉ U := fun mem ↦ h.not_ge ((smallU i mem).trans small)
      refine ⟨insert i U,by rw [card_insert_of_notMem out,size],?_⟩
      intro z mem; rcases mem_insert.mp mem with rfl | m
      · exact le_rfl
      · exact ((down (t+1) z).trans (smallU z m)).trans small
  let n := Fintype.card E
  have fixed : x (n+1) = x n := by
    funext i; apply le_antisymm (down n i); by_contra! low
    obtain ⟨U,sz,_⟩ := drop n i low; have ub := Finset.card_le_univ U; dsimp [n] at sz; omega
  refine ⟨drop,fixed,?_,?_⟩
  · intro i; have eq := congrFun fixed i; change step (x n) i = x n i at eq
    refine ⟨nn n i,?_,?_,?_⟩
    · exact eq.ge.trans (min_le_left _ _)
    · exact eq.ge.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact eq.ge.trans ((min_le_right _ _).trans (min_le_right _ _))
  · intro v good; have all (t : ℕ) : v ≤ x t := by
      induction t with
      | zero => exact fun i ↦ (good i).2.1
      | succ t ih =>
        have pre : v ≤ step v := fun i ↦ le_min (good i).2.1
          (le_min (good i).2.2.1 (good i).2.2.2)
        exact pre.trans (mono ih)
    exact all n

/-- **Below the unit multiplier, even four cells can decrease forever.**
Arrange four unit supplies in a two-by-two table. Each alternative set consists of the
other cell in the row or the other cell in the column. With the same multiplier $0<c<1$
on both sides, every cell after $t$ updates has mass $c^t$. No finite update leaves the
table fixed. Thus arbitrarily many rounds are possible even with this fixed roster.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.2, Definition 6.9, p. 173. Vadhan defines sources with bounded atoms. The failure of finite
stabilization at the smaller multiplier is proved here. -/
theorem four_cells (c : ℝ) (pos : 0 < c) (small : c < 1) :
    let L := fun i : Bool × Bool ↦ {(i.1,!i.2)}; let R := fun i : Bool × Bool ↦ {(!i.1,i.2)}
    let x := clip (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ c) L R
    (∀ t i,x t i = c^t) ∧ ∀ t i,x (t+1) i < x t i := by
  dsimp only
  have eq (t : ℕ) (i : Bool × Bool) : clip (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ c)
      (fun i ↦ {(i.1,!i.2)}) (fun i ↦ {(!i.1,i.2)}) t i = c^t := by
    induction t generalizing i with
    | zero => simp [clip]
    | succ t ih =>
      simp only [clip,sum_singleton,ih,min_self,pow_succ']
      apply min_eq_right; simpa only [← pow_succ'] using (pow_le_one₀ pos.le small.le : c^(t+1) ≤ 1)
  refine ⟨eq,?_⟩
  intro t i
  rw [eq,eq]
  exact pow_lt_pow_right_of_lt_one₀ pos small (Nat.lt_succ_self t)

end MathlibExt.Probability.TwoDirectionAtomClipHorizon
