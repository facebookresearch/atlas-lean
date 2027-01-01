/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SiblingHistory

public import MathlibExt.Combinatorics.FourFiveColouring.GroupedMoment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the total number of one-old promotion rows susceptible to a one-bit sibling loss. -/

@[expose] public section

namespace FourFiveColouring

namespace SiblingHistory

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare

/-- **Coefficient for marked sibling histories.** For rate budget $Q$ set
$c(Q)=5\cdot80^4\cdot978L_0^2 Q^4$, with $L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def pickedCoeff (Q : ℝ) :=
  5 * 80 ^ 4 * (978 * (SquareCodegrees.constant : ℝ) ^ 2 * Q ^ 4)
/-- **Exponent for a marked-history cutoff.** At grade $j$ the exponent is $\max(5-3j,0)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def basePower (j : ℕ) := 5 - 3*j
/-- **Cutoff for the marked-history count.** Use $c(Q)n^{\max(5-3j,0)}\sqrt n$ at grade $j$, where
$c(Q)$ is the marked-history coefficient.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def pickedCut (n j : ℕ) (Q : ℝ) := pickedCoeff Q * (n : ℝ) ^ basePower j * Real.sqrt n

/-- **Marked witnesses supported in an envelope.** Count admissible marked sibling-history rows
with parameter $k$ whose entire required set at grade $j$ belongs to $X$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def pickedCount {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B X : Finset (Label V C))
    (e : Label V C) (k j : ℕ) := ((marked B e k).filter fun z => required j z ⊆ X).card

/-- **Tail of the marked-history count.** For $n>0$, at most $n$ colours, a fixed root, $k=2,3$,
$j=0,1$, use a finite nonnegative law with inclusion masses $q^{|T|}$ for $X$. If $q\geq0$,
$qn^3\leq Q$ and $Q\geq1$, the marked count reaches the corresponding cutoff with mass at most
$n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem marked_tail {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] [DecidableEq V]
    [DecidableEq C] (B : Finset (Label V C)) (e : Label V C) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (k j : ℕ) (h2 : 2 ≤ k) (h3 : k ≤ 3) (hj : j ≤ 1)
    (X : Ω → Finset (Label V C))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q Q : ℝ} (hq : 0 ≤ q) (hQ : 1 ≤ Q)
    (hprob : q * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (law : ∀ T : Finset (Label V C), (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card) :
    (∑ ω, if pickedCut (Fintype.card V) j Q ≤ (pickedCount B (X ω) e k j : ℝ) then w ω else 0) ≤
      1 / (Fintype.card V : ℝ) ^ 10 := by
  classical
  let n := Fintype.card V
  let F := marked B e k
  let D := F.image (required j)
  let a (s : Finset (Label V C)) : ℝ := (F.filter (fun u => (required j) u = s)).card
  let L := 978 * (SquareCodegrees.constant : ℝ) ^ 2
  let M := L * Q^4 * (n : ℝ)^(basePower j)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have Qpos : 0 < Q := zero_lt_one.trans_le hQ
  have Lpos : 0 < L := by dsimp [L]; norm_num [SquareCodegrees.constant]
  have Mpos : 0 < M := by dsimp [M]; positivity
  have fac : 0 < pickedCoeff Q := by unfold pickedCoeff; positivity
  have pos : 0 < pickedCut n j Q := by unfold pickedCut; positivity
  have mass (p : Finset (Label V C) → Prop) [DecidablePred p] :
      (∑ s ∈ D.filter p, a s) = ((F.filter fun u => p ((required j) u)).card : ℝ) := by
    dsimp only [D,a]
    exact_mod_cast (show (∑ s ∈ (F.image (required j)).filter p,
      (F.filter fun u => (required j) u = s).card) = _ by
      rw [sum_card_fiberwise_eq_card_filter]; congr 1; apply filter_congr; intro u hu
      simp [mem_image_of_mem (required j) hu])
  have uni (S : Finset (Label V C)) (hs : S ∈ D) : S.card = k + j := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    exact card_required hj hu
  have pin (T : Finset (Label V C)) (ht : T.card ≤ k + j) :
      (∑ s ∈ D with T ⊆ s, a s) * q ^ (k+j-T.card) ≤ M := by
    rw [mass]
    let z := k+j - T.card
    have eq : 3 * (k + 2 - T.card) - 1 = basePower j + 3*z := by dsimp [basePower,z]; omega
    have hbase := marked_pins B e T k j hk hn h2 h3 hj ht
    rw [eq,pow_add,pow_mul] at hbase
    have h : ((F.filter fun u => T ⊆ (required j) u).card : ℝ) ≤
        L * ((n : ℝ)^(basePower j) * ((n : ℝ)^3)^z) := by
      dsimp [L]; exact_mod_cast hbase
    have hp : (q * (n : ℝ)^3)^z ≤ Q ^ 4 := (pow_le_pow_left₀ (by positivity) hprob z).trans
      (pow_le_pow_right₀ hQ (by dsimp [z]; omega))
    calc
      _ ≤ (L * ((n : ℝ)^(basePower j) * ((n : ℝ)^3)^z)) * q^z :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (L * (n : ℝ)^(basePower j)) * (q * (n : ℝ)^3)^z := by rw [mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ L * (n : ℝ)^(basePower j))).trans_eq
        (by dsimp [M]; ring)
  have tail := WeightedHypergraphMoment.upperTail_le D a (fun _ _ => Nat.cast_nonneg _) X w hw hq
    law uni (fun _ => M) (fun _ _ => Mpos.le) pin 20 pos
  simp_rw [mass] at tail
  refine tail.trans ?_
  have sumBound : (∑ t ∈ range (k+j+1), (((k+j)*20 : ℕ) : ℝ)^t * M) ≤
      pickedCoeff Q * (n : ℝ)^(basePower j) := by
    calc
      _ ≤ ∑ _t ∈ range (k+j+1), (80 : ℝ)^4 * M := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ Mpos.le
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (((k+j) * 20 : ℕ) : ℝ) ≤ 80 by
          exact_mod_cast (show (k+j) * 20 ≤ 80 by omega)) t).trans ?_
        exact pow_le_pow_right₀ (by norm_num) (by have hpin := mem_range.mp ht; omega)
      _ = ((k+j+1 : ℕ) : ℝ) * ((80:ℝ)^4 * M) := by simp
      _ ≤ 5 * ((80:ℝ)^4 * M) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k+j + 1 ≤ 5 by omega)) (by positivity)
      _ = _ := by dsimp [M,L,pickedCoeff]; ring
  calc
    _ ≤ (1 / Real.sqrt (n : ℝ)) ^ 20 := by
      apply pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun j _ => by positivity)) pos.le)
      apply (div_le_div_iff₀ pos (Real.sqrt_pos.mpr hn')).mpr
      exact (mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _)).trans_eq
        (by dsimp [pickedCut]; ring)
    _ = _ := by rw [one_div,inv_pow,show 20 = 2*10 by decide,pow_mul,Real.sq_sqrt hn'.le,one_div]

end SiblingHistory

end FourFiveColouring
