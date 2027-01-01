/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.WeightedHypergraphMoment
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Positive polynomial charges indexed by rows with several possible witnesses each.
Identical required sets are grouped by adding their weights, not by discarding witnesses. -/

@[expose] public section

namespace FourFiveColouring

namespace GroupedMoment

open Finset

/-- **Moment cost of positive pins.** For uniformity $k$, moment order $r$ and pin budget $B$, the
slack is $(k+1)(kr+1)^k B$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def slack (k r : ℕ) (B : ℝ) := (k + 1 : ℕ) * (((k * r + 1 : ℕ) : ℝ) ^ k * B)
/-- **Grouped moment cutoff.** With mean budget $m$ and positive-pin slack $s=(k+1)(kr+1)^k B$,
set the threshold to $4(m+s+1)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def cutoff (k r : ℕ) (m B : ℝ) := 4 * (m + slack k r B + 1)

/-- **Separating the empty pin from positive pins.** If $L_0\leq m$ and $L_j\leq B$ for $1\leq
j\leq k$, with $B\geq0$, then $\sum_{j=0}^k(kr)^jL_j\leq m+(k+1)(kr+1)^k B$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem budget (k r : ℕ) {m B : ℝ} (hB : 0 ≤ B) (L : ℕ → ℝ)
    (h₀ : L 0 ≤ m) (hL : ∀ j, 1 ≤ j → j ≤ k → L j ≤ B) :
    (∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j * L j) ≤ m + slack k r B := by
  let P := (((k * r + 1 : ℕ) : ℝ) ^ k * B)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  calc
    _ ≤ ∑ j ∈ range (k + 1), ((if j = 0 then m else 0) + P) := by
      refine sum_le_sum fun j hj => ?_
      by_cases h : j = 0
      · subst j; simp only [pow_zero,one_mul,ite_true]; linarith
      · simp only [ite_eq_right h,zero_add]
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        have p : ((k * r : ℕ) : ℝ) ^ j ≤ ((k * r + 1 : ℕ) : ℝ) ^ k := by
          refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((k*r : ℕ) : ℝ) ≤ (k*r+1 : ℕ) by
            exact_mod_cast Nat.le_succ (k*r)) j).trans ?_
          exact pow_le_pow_right₀ (by exact_mod_cast (Nat.le_add_left 1 (k*r))) hj'
        exact (mul_le_mul_of_nonneg_left (hL j (by omega) hj') (by positivity)).trans
          (mul_le_mul_of_nonneg_right p hB)
    _ = _ := by simp [P,slack,sum_add_distrib]

/-- **Weighted count of completed sets.** For groups $F_i$ with weights $a_i$, sum $a_i$ times the
number of $S\in F_i$ contained in $X$, over the specified indices $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def count {E ι : Type*} [DecidableEq E] (I : Finset ι) (F : ι → Finset (Finset E))
    (a : ι → ℝ) (X : Finset E) := ∑ i ∈ I, a i * ((F i |>.filter (· ⊆ X)).card : ℝ)

/-- **Total weight through a pin.** Sum $a_i$ times the number of $S\in F_i$ containing the entire
pin $T$, over the specified group indices $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def linkMass {E ι : Type*} [DecidableEq E] (I : Finset ι) (F : ι → Finset (Finset E))
    (a : ι → ℝ) (T : Finset E) := ∑ i ∈ I, a i * ((F i |>.filter (T ⊆ ·)).card : ℝ)

private theorem transpose {E ι : Type*} [DecidableEq E] (I : Finset ι) (F : ι → Finset (Finset E))
    (a : ι → ℝ) (p : Finset E → Prop) [DecidablePred p] :
    (∑ S ∈ (I.biUnion F).filter p, ∑ i ∈ I with S ∈ F i, a i) =
      ∑ i ∈ I, a i * ((F i |>.filter p).card : ℝ) := by
  classical
  have row (S : Finset E) : (if p S then ∑ i ∈ I, (if S ∈ F i then a i else 0) else 0) =
      ∑ i ∈ I, if p S ∧ S ∈ F i then a i else 0 := by by_cases hp : p S <;> simp [hp]
  simp_rw [sum_filter,row]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have eq : ((I.biUnion F).filter fun S => p S ∧ S ∈ F i) = (F i).filter p := by
    ext S
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨mem_biUnion.mpr ⟨i,hi,h.1⟩,h.2,h.1⟩⟩
  rw [← sum_filter,eq]; simp [mul_comm]

/-- **Upper tail for grouped uniform families.** Let the group weights and finite law be
nonnegative and the groups be $k$-uniform. Suppose $X$ contains each prescribed $T$ with mass
$q^{|T|}$, $q\geq0$. Bound the link mass times $q^{k-|T|}$ by $m$ for the empty pin and by $B$ for
all nonempty pins of size at most $k$, with $m,B\geq0$. The mass of reaching the grouped moment
cutoff at order $r$ is at most $4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {E ι Ω : Type*} [DecidableEq E] [Fintype Ω] (I : Finset ι)
    (F : ι → Finset (Finset E)) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) {k : ℕ}
    (uni : ∀ i ∈ I, ∀ S ∈ F i, S.card = k) (X : Ω → Finset E) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) {q m B : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (law : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    (mean : linkMass I F a ∅ * q ^ k ≤ m) (pins : ∀ T : Finset E, T.Nonempty → T.card ≤ k →
      linkMass I F a T * q ^ (k - T.card) ≤ B) (r : ℕ) :
    (∑ ω, if cutoff k r m B ≤ count I F a (X ω) then w ω else 0) ≤ (1 / 4 : ℝ) ^ r := by
  classical
  let J := I.biUnion F
  let v (S : Finset E) := ∑ i ∈ I with S ∈ F i, a i
  let L (j : ℕ) := if j = 0 then m else B
  have pos : 0 < cutoff k r m B := by unfold cutoff slack; positivity
  have deg (S : Finset E) (hs : S ∈ J) : S.card = k := by
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hs
    exact uni i hi S hf
  have nn (T : Finset E) (_ : T ∈ J) : 0 ≤ v T := sum_nonneg fun i h => ha i (mem_filter.mp h).1
  have non (j : ℕ) (_ : j ≤ k) : 0 ≤ L j := by dsimp [L]; split <;> assumption
  have link (T : Finset E) (ht : T.card ≤ k) :
      (∑ S ∈ J with T ⊆ S, v S) * q ^ (k - T.card) ≤ L T.card := by
    rw [show (∑ S ∈ J with T ⊆ S, v S) = linkMass I F a T from transpose I F a (T ⊆ ·)]
    by_cases h : T = ∅
    · subst T; simpa [L] using mean
    · simpa [L,h] using pins T (nonempty_iff_ne_empty.mpr h) ht
  have hh := WeightedHypergraphMoment.upperTail_le J v nn X w hw hq law deg L non link r pos
  have eq (ω : Ω) : (∑ S ∈ J with S ⊆ X ω, v S) = count I F a (X ω) := transpose I F a (· ⊆ X ω)
  simp_rw [eq] at hh
  refine hh.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j hj => mul_nonneg
    (pow_nonneg (Nat.cast_nonneg _) _) (non j (Nat.le_of_lt_succ (mem_range.mp hj)))) pos.le) ?_ _)
  apply (div_le_iff₀ pos).mpr
  have est := budget k r (m := m) hB L (by simp [L]) (fun j hj _ => by simp [L,show j ≠ 0 by omega])
  unfold cutoff
  linarith only [est]

end GroupedMoment

attribute [inherit_doc GroupedMoment.count] GroupedMoment.count.eq_1
attribute [inherit_doc GroupedMoment.linkMass] GroupedMoment.linkMass.eq_1
attribute [inherit_doc GroupedMoment.slack] GroupedMoment.slack.eq_1

end FourFiveColouring
