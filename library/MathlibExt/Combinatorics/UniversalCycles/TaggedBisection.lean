/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.BisectionDrift
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing both child populations to balance the two types of tagged defects
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Both directions of inherited tagged defect.** On the active vertices $B$ and pair
indices $P$, let $D_{z,i}$ be the unavailable faces on side $z$ of pair $i$. The bound $u$
controls both the number of extending letters missing at any $(r-1)$-face in either link
and the number of pair indices missing a specified $r$-face on either side. Extensions
are fresh. This is an absolute bound, not divided by either population size.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; joint tagged defect accounting)][glockKuhnLoOsthus2023]. -/
@[expose] public def TaggedDefect {V I : Type*} [DecidableEq V] (r : ℕ) (B : Finset V)
    (P : Finset I) (bad : Bool → I → Finset (Finset V)) (u : ℝ) : Prop :=
  (∀ z, ∀ i ∈ P, ∀ s ∈ B.powersetCard (r - 1),
    ((B.filter fun v ↦ v ∉ s ∧ insert v s ∈ bad z i).card : ℝ) ≤ u) ∧
  ∀ z, ∀ f ∈ B.powersetCard r, ((P.filter fun i ↦ f ∈ bad z i).card : ℝ) ≤ u

private theorem test_counts {V I : Type*} (r c m : ℕ) (pos : 0 < m)
    (B : Finset V) (P : Finset I) (bv : B.card ≤ 2 * m) (pv : P.card ≤ c * m) :
    let H := 2 * (c + 1) * 2 ^ r
    Fintype.card (↥P × Bool × ↥(B.powersetCard (r - 1))) ≤ H * m ^ (r + 1) ∧
      Fintype.card (Bool × ↥(B.powersetCard r)) ≤ H * m ^ (r + 1) := by
  intro H
  have power (s) (sr : s ≤ r) : B.card.choose s ≤ 2 ^ r * m ^ r := by
    rw [← mul_pow]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left bv s).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2 * m) sr))
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Finset.card_powersetCard]
  constructor
  · calc
      _ ≤ (c + 1) * m * (2 * (2 ^ r * m ^ r)) := Nat.mul_le_mul
        (pv.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        (Nat.mul_le_mul_left _ (power _ (Nat.sub_le ..)))
      _ = _ := by dsimp only [H]; rw [pow_succ]; ring
  · have factor : 1 ≤ (c + 1) * m := Nat.mul_pos (Nat.succ_pos _) pos
    calc
      _ ≤ 2 * (2 ^ r * m ^ r) := Nat.mul_le_mul_left _ (power r le_rfl)
      _ ≤ (2 * (2 ^ r * m ^ r)) * ((c + 1) * m) := Nat.le_mul_of_pos_right _ factor
      _ = _ := by dsimp only [H]; rw [pow_succ]; ring

/-- **Host-dependent balanced children for both tagged directions.** Fix rank $r$, a
pair population multiplier $c$ and $\epsilon>0$. There is a threshold $M>0$ such that,
at nominal scale $2m$ with $m\ge M$, a vertex population of size from $2m$ to $4m$ and
at most $2cm$ pairs can be bisected into floor and ceiling halves in both populations.
If the parent has tagged defect at most $E(2m)$, then each matched child has defect at
most $E(m)$, where $E(h)=\rho h+16\epsilon(\sqrt{\sqrt h})^3$. This works for every
$\rho$ and the threshold does not depend on the ambient alphabet. The children also
have sizes from $m$ to $2m$ and carry at most $cm$ pairs.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: host-dependent vortex sampling; separate vertex and pair-label
bisections)][glockKuhnLoOsthus2023]. -/
public theorem split_tagged_defects (r c : ℕ) (ε : ℝ) (positive : 0 < ε) : ∃ M : ℕ, 0 < M ∧
    ∀ m ≥ M, ∀ (V I : Type*) [DecidableEq V] [DecidableEq I] (B : Finset V) (P : Finset I)
      (bad : Bool → I → Finset (Finset V)) (ρ : ℝ),
      let E := fun n : ℕ ↦ ρ * n + 16 * ε * (Real.sqrt (Real.sqrt n)) ^ 3
      2 * m ≤ B.card → B.card ≤ 2 * (2 * m) → P.card ≤ c * (2 * m) →
      TaggedDefect r B P bad (E (2 * m)) → ∃ S ⊆ B, ∃ Q ⊆ P, S.card = B.card / 2 ∧
        Q.card = P.card / 2 ∧ ∀ z : Bool,
          let child := if z then S else B \ S
          let pairs := if z then Q else P \ Q
          m ≤ child.card ∧ child.card ≤ 2 * m ∧ pairs.card ≤ c * m ∧
            TaggedDefect r child pairs bad (E m) := by
  classical
  let h := 2 * (c + 1) * 2 ^ r
  obtain ⟨N, hn, vertices⟩ := local_balanced_bisection 2 h (r + 1) ε positive
  obtain ⟨K, hk, labels⟩ := local_balanced_bisection c h (r + 1) ε positive
  obtain ⟨L, hl, drift⟩ := summable_bisection_envelope ε positive
  refine ⟨max N (max K L), hn.trans_le (le_max_left ..), ?_⟩
  intro m hm V I dv di B P bad ρ E first last population inherited
  have enoughN := (le_max_left N _).trans hm
  have enoughK := (le_max_left K _).trans ((le_max_right N _).trans hm)
  have enoughL := (le_max_right K _).trans ((le_max_right N _).trans hm)
  have pos : 0 < m := hn.trans_le enoughN
  have counts := test_counts r c (2 * m) (by omega) B P last population
  let X := ↥P × Bool × ↥(B.powersetCard (r - 1))
  let Y := Bool × ↥(B.powersetCard r)
  let star (w : X) := B.filter fun v ↦ v ∉ w.2.2.val ∧ insert v w.2.2.val ∈ bad w.2.1 w.1.val
  let owners (w : Y) := P.filter fun i ↦ w.2.val ∈ bad w.1 i
  obtain ⟨S, sb, sizeS, splitS⟩ := vertices (2 * m) (by omega) V X B star last counts.1
    (fun _ ↦ Finset.filter_subset _ _)
  obtain ⟨Q, qp, sizeQ, splitQ⟩ := labels (2 * m) (by omega) I Y P owners population counts.2
    (fun _ ↦ Finset.filter_subset _ _)
  refine ⟨S, sb, Q, qp, sizeS, sizeQ, fun z ↦ ?_⟩
  let child := if z then S else B \ S
  let pairs := if z then Q else P \ Q
  have cb : child ⊆ B := by cases z <;> first | exact sb | exact Finset.sdiff_subset
  have pp : pairs ⊆ P := by cases z <;> first | exact qp | exact Finset.sdiff_subset
  have cSize : m ≤ child.card ∧ child.card ≤ 2 * m := by
    cases z
    · change m ≤ (B \ S).card ∧ (B \ S).card ≤ 2 * m
      rw [Finset.card_sdiff_of_subset sb]; omega
    · change m ≤ S.card ∧ S.card ≤ 2 * m; omega
  have pSize : pairs.card ≤ c * m := by
    rw [show c * (2 * m) = 2 * (c * m) by ring] at population
    cases z
    · change (P \ Q).card ≤ c * m; rw [Finset.card_sdiff_of_subset qp]; omega
    · change Q.card ≤ c * m; omega
  refine ⟨cSize.1, cSize.2, pSize, ?_, ?_⟩
  · intro side i ip s hs
    have parent : s ∈ B.powersetCard (r - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hs).1.trans cb, (Finset.mem_powersetCard.mp hs).2⟩
    let test : X := (⟨i, pp ip⟩, side, ⟨s, parent⟩)
    have eq : (star test) ∩ child = child.filter (fun v ↦ v ∉ s ∧ insert v s ∈ bad side i) := by
      ext v; simp only [star, test, Finset.mem_filter, Finset.mem_inter]; grind
    have proof := (abs_le.mp (splitS test z)).2
    change 2 * (((star test) ∩ child).card : ℝ) - (star test).card ≤ _ at proof
    rw [eq] at proof
    exact (drift m enoughL ρ).2 _ _ (inherited.1 side i (pp ip) s parent) (by linarith)
  · intro side f hf
    have parent : f ∈ B.powersetCard r := Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_powersetCard.mp hf).1.trans cb, (Finset.mem_powersetCard.mp hf).2⟩
    let test : Y := (side, ⟨f, parent⟩)
    have eq : owners test ∩ pairs = pairs.filter (fun i ↦ f ∈ bad side i) := by
      ext i; simp only [owners, test, Finset.mem_filter, Finset.mem_inter]; grind
    have proof := (abs_le.mp (splitQ test z)).2
    change 2 * (((owners test) ∩ pairs).card : ℝ) - (owners test).card ≤ _ at proof
    rw [eq] at proof
    exact (drift m enoughL ρ).2 _ _ (inherited.2 side f parent) (by linarith)

end MathlibExt.Combinatorics.UniversalCycles
