/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.HigherCharge
public import MathlibExt.Combinatorics.FourFiveColouring.OutsideSandwich
public import MathlibExt.Combinatorics.FourFiveColouring.RejectionCharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Rescue charges for rejected outside activations. Size-two witnesses have distinct
members; size-three and size-four witnesses also count. -/

@[expose] public section

namespace FourFiveColouring

namespace OutsideRescue

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare DuplicateDiagrams

/-- **Rejected activations carrying a specified witness.** Take the activated but unaccepted
labels belonging to a size-$k$ residual-profile witness contained in the comparison set $X$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def part {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H A X : Finset E) (k : ℕ) : Finset E := (A \ accepted s C M A).filter fun b =>
  ∃ U ∈ ResidualProfile.family s C M H k, U ⊆ X ∧ b ∈ U

/-- **Decomposing rejected weight by witness size.** In a four-uniform eligible history, if
$A\subseteq H\cap X$ and weights are nonnegative, the weight of rejected activations is at most
the sum of their witness-bearing weights for sizes $2,3,4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem split_rejected {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (h₄ : ∀ U ∈ C, U.card = 4) (M H A X : Finset E) (hel : Eligible s C M H) (hAH : A ⊆ H)
    (hAX : A ⊆ X) (v : E → ℝ) (hv : ∀ b, 0 ≤ v b) :
    (∑ b ∈ A \ accepted s C M A, v b) ≤
      ∑ k ∈ ({2,3,4} : Finset ℕ), ∑ b ∈ part s C M H A X k, v b := by
  classical
  let R := A \ accepted s C M A
  let grades : Finset ℕ := {2,3,4}
  let hit (k : ℕ) (b : E) := ∃ U ∈ ResidualProfile.family s C M H k, U ⊆ X ∧ b ∈ U
  have cover {b : E} (hb : b ∈ R) : ∃ k ∈ grades, hit k b := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hb
    obtain ⟨k,hk,U,hu,hs⟩ := SurvivalProxy.rejection_witness s h₄ hel hAH ha hn
    refine ⟨k,hk,U,mem_biUnion.mpr ⟨b,hAH ha,hu⟩,hs.trans hAX,?_⟩
    unfold SurvivalProxy.wit at hu
    split at hu
    · obtain ⟨_,_,rfl⟩ := mem_image.mp hu; exact mem_insert_self ..
    · exact (mem_filter.mp hu).2
  calc
    _ ≤ ∑ b ∈ R, ∑ k ∈ grades, if hit k b then v b else 0 := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨k,hk,hh⟩ := cover hb
      exact (ite_eq_left (t := v b) (e := 0) hh).symm.le.trans
        (single_le_sum (f := fun j => if hit j b then v b else 0)
          (fun j _ => by split <;> first | exact hv b | rfl) hk)
    _ = _ := by rw [sum_comm]; simp only [part,hit,R,grades,sum_filter]

/-- **Tail of the rejected weight at one witness size.** For a matching on $n>0$ vertices with at
most $n$ colours, $2\leq k\leq4$, let nonnegative label weights have sum at most $U$ and maximum
at most $P\geq0$. If the finite law has nonnegative weights and inclusion masses $q^{|T|}$ for
$X$, with $0\leq q$ and $qd\leq1$ for residual scale $d$, rejected weight carrying a size-$k$
witness in $X$ reaches the cutoff with budgets $d^{k-1}Uq^k,kP$ with mass at most $4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {V C Ω : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Fintype Ω]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (k : ℕ) (h2 : 2 ≤ k)
    (h4 : k ≤ 4) (v : Label V C → ℝ) (hv : ∀ b, 0 ≤ v b) {P U : ℝ} (hP : ∀ b, v b ≤ P)
    (hp : 0 ≤ P) (hU : (∑ b, v b) ≤ U) (A X : Ω → Finset (Label V C)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q) (hsmall : q * ResidualProfile.D (Fintype.card V) ≤ 1)
    (law : ∀ T : Finset (Label V C), (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card) (r : ℕ) :
    let d := ResidualProfile.D (Fintype.card V)
    let R := fun ω => part (chart V C).support (system B) M H (A ω) (X ω) k
    (∑ ω, if GroupedMoment.cutoff k r ((d : ℝ) ^ (k - 1) * U * q ^ k) (k * P) ≤
      ∑ b ∈ R ω, v b then w ω else 0) ≤ (1 / 4 : ℝ) ^ r := by
  classical
  intro d R
  let F := ResidualProfile.family (chart V C).support (system B) M H k
  let m := (d : ℝ) ^ (k - 1) * U * q ^ k
  have hnu := (sum_nonneg (s := univ) (fun b _ => hv b)).trans hU
  have mpos : 0 ≤ m := by dsimp [m]; positivity
  have pos : 0 < GroupedMoment.cutoff k r m (k * P) := by
    unfold GroupedMoment.cutoff GroupedMoment.slack
    positivity
  have cap := ResidualProfile.cap B M H hm hk hn k h2 h4
  have deg (x : Label V C) : ((F.filter (x ∈ ·)).card : ℝ) ≤ (d : ℝ) ^ (k - 1) := by
    have h := cap {x} (singleton_nonempty x) (by simp; omega)
    simp only [link,singleton_subset_iff,card_singleton] at h
    exact_mod_cast h
  have links (T : Finset (Label V C)) (ht : T.Nonempty) (hcard : T.card ≤ k) :
      ((F.filter (T ⊆ ·)).card : ℝ) * q ^ (k - T.card) ≤ 1 := by
    have h := cap T ht hcard
    calc
      _ ≤ (d : ℝ) ^ (k - T.card) * q ^ (k - T.card) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      _ = (q * d) ^ (k - T.card) := by rw [mul_pow]; ring
      _ ≤ _ := pow_le_one₀ (by positivity) hsmall
  have t := RejectionCharge.tail F (fun S hs => ResidualProfile.uniform _ _ _ _ _ hs)
    X R v hv hP hp hU deg (by positivity) hq (fun _ => 1) (fun _ _ => zero_le_one) links
    (fun _ _ h => (mem_filter.mp h).2) w hw law r pos
  let L (j : ℕ) := if j = 0 then m else k * P * 1
  have nns (j : ℕ) : 0 ≤ L j := by dsimp [L]; split <;> positivity
  change _ ≤ ((∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j * L j) /
    GroupedMoment.cutoff k r m (k * P)) ^ r at t
  refine t.trans (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => by positivity) pos.le) ?_ _)
  apply (div_le_iff₀ pos).mpr
  have est := GroupedMoment.budget k r (m := m) (show 0 ≤ (k : ℝ) * P by positivity) L
    (by simp [L]) (fun j hj _ => by simp [L,show j ≠ 0 by omega])
  unfold GroupedMoment.cutoff
  linarith only [est]

end OutsideRescue

attribute [inherit_doc OutsideRescue.part] OutsideRescue.part.eq_1

end FourFiveColouring
