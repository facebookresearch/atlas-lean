/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.StratumSurvival
public import MathlibExt.Combinatorics.FourFiveColouring.StratumTransfer
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Raw promotion terms. A raw hit is not yet an accepted promotion whose other slots
survive. For two new hits, bounding a fully pinned pair needs the three-gadget codegree. -/

@[expose] public section

namespace FourFiveColouring

namespace RawPromotion

open Finset FiniteNibble OutsideSandwich MarkedTriangleIncidence AlternatingSquare TrackedRows
open OneRoundMarginal HistoryUnion unitInterval GroupedMoment

/-- **Fluctuation of raw slot hits.** For an old matching on $n\geq2$ vertices with at most $n$
colours, let $W$ be the size of the grade-$j$ stratum at a root, $j\leq2$. Under independent
activation at $q$, the total slot hits differ from $q(3-j)W$ by at least the logarithmic Bernstein
radius with peak $P$ and variance budget $qP(3-j)W$ with probability at most $2n^{-10}$, where $P$
is the slot-column cap plus one.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem one {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) (e : Label V C)
    (j : ℕ) (hj : j ≤ 2) (q : I) :
    let n := Fintype.card V
    let W := stratum B M H e j
    let A := fun ω => H ∩ raw ω
    let total := ((3 - j : ℕ) : ℝ) * W.card
    let P := (slotCap n j : ℝ) + 1
    let r := SharedAsymptotic.order n
    let t := StratumSurvival.radius r P ((q : ℝ) * P * total)
    mass (atom q) (fun ω => t ≤ |(∑ U ∈ W, ((slots e M U ∩ A ω).card : ℝ)) - q * total|) ≤
      2 / (n : ℝ) ^ 10 := by
  classical
  intro n W A total P r t
  have q₀ : 0 ≤ (q : ℝ) := q.2.1
  let a := load W (slots e M) (fun _ => (1 : ℝ))
  have hpos : 0 < n := by dsimp [n]; omega
  have eq (X : Finset (Label V C)) : (∑ g ∈ X, a g) = ∑ U ∈ W, ((slots e M U ∩ X).card : ℝ) := by
    simpa only [one_mul] using (flip W (slots e M) (fun _ => (1 : ℝ)) X).symm
  have eqA (ω : Label V C → Bool) :
      (∑ g ∈ raw ω, a g) = ∑ U ∈ W, ((slots e M U ∩ A ω).card : ℝ) := by
    rw [eq]; apply sum_congr rfl; intro U hu
    have hh := (mem_filter.mp hu).2.2.2
    have hS : slots e M U ∩ A ω = slots e M U ∩ raw ω := by
      ext x; simp only [A,mem_inter]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hh h.1,h.2⟩⟩
    rw [hS]
  have su : ∑ g, a g = total := by
    rw [eq]
    simp only [inter_univ]
    refine (sum_congr rfl (fun U hu => congrArg (fun z : ℕ => (z : ℝ)) (slot_card hu))).trans ?_
    simp [total,W,mul_comm]
  have nn (x : Label V C) : 0 ≤ a x := ChargeAssembly.load_nn W _ _ (fun _ _ => zero_le_one) x
  have cap (x : Label V C) : a x ≤ P := by
    have h : a x ≤ (slotCap n j : ℝ) := by
      simpa only [a,load,sum_const,nsmul_eq_mul,mul_one] using
        (show (((stratum B M H e j).filter fun S => x ∈ slots e M S).card : ℝ) ≤
          (slotCap n j : ℝ) by exact_mod_cast slot_bound B M H hm hk hpos e x j hj)
    exact h.trans (by dsimp [P]; linarith)
  have pp : 0 < P := by dsimp [P]; positivity
  have vv : 0 ≤ (q : ℝ) * P * total := by dsimp [total]; positivity
  have tt : 0 ≤ t := by
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [t,StratumSurvival.radius]; positivity
  have tail := LinearFlags.bernstein q a nn cap pp.le su.le tt
  simp_rw [eqA,su] at tail
  have lim := mul_le_mul_of_nonneg_left (SharedAsymptotic.failure_le hn) (by norm_num : (0 : ℝ) ≤ 2)
  exact tail.trans ((StratumSurvival.radius_tail r pp vv).trans (lim.trans_eq (by ring)))

/-- **Pairs of raw hits in zero-old rows.** With a matching, $n\geq2$, at most $n$ colours, and
independent rate $q$, put $W$ equal to the initial grade-zero row count at the tested history. The
number of unordered hit pairs within those rows reaches the logarithmic degree-two cutoff with
budgets $3Wq^2$ and $2qP+L_0n^2$ with probability at most $n^{-10}$, where $P$ is the grade-zero
slot cap.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem two {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) (e : Label V C) (q : I) :
    let n := Fintype.card V
    let W := stratum B M H e 0
    let A := fun ω => H ∩ raw ω
    let m := (3 * W.card : ℕ) * (q : ℝ) ^ 2
    let P := (2 * slotCap n 0 : ℕ) * (q : ℝ) + (SquareCodegrees.constant * n ^ 2 : ℕ)
    mass (atom q) (fun ω => cutoff 2 (SharedAsymptotic.order n) m P ≤
      ∑ U ∈ W, (((slots e M U ∩ A ω).card.choose 2 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) ^ 10 := by
  classical
  intro n W A m P
  have q₀ : 0 ≤ (q : ℝ) := q.2.1
  let F (U : Finset (Label V C)) := (slots e M U).powersetCard 2
  let v := fun _ : Finset (Label V C) => (1 : ℝ)
  have hpos : 0 < n := by dsimp [n]; omega
  have cardT {U : Finset (Label V C)} (hu : U ∈ W) : (slots e M U).card = 3 := slot_card hu
  have uni (U : Finset (Label V C)) (_ : U ∈ W) (S : Finset (Label V C)) (hs : S ∈ F U) :=
    (mem_powersetCard.mp hs).2
  have mean : linkMass W F v ∅ * (q : ℝ) ^ 2 ≤ m := by
    unfold linkMass; simp only [F,v,empty_subset,filter_true,card_powersetCard,one_mul]
    have eq : (∑ U ∈ W, (((slots e M U).card.choose 2 : ℕ) : ℝ)) = 3 * W.card := by
      refine (sum_congr rfl (g := fun _ => (3 : ℝ))
        (fun U hu => by rw [cardT hu]; norm_num)).trans ?_
      simp [mul_comm]
    rw [eq]; dsimp [m]; push_cast; rfl
  have pins (T : Finset (Label V C)) (hit : T.Nonempty) (hc : T.card ≤ 2) :
      linkMass W F v T * (q : ℝ) ^ (2 - T.card) ≤ P := by
    let R := W.filter fun U => T ⊆ slots e M U
    have eq (U : Finset (Label V C)) (hu : U ∈ W) :
        (((F U).filter (T ⊆ ·)).card : ℝ) = if T ⊆ slots e M U then
          (((3-T.card).choose (2-T.card) : ℕ) : ℝ) else 0 := by
      by_cases hs : T ⊆ slots e M U
      · rw [ite_eq_left hs,card_filter_powersetCard_subset T _ _ hs hc,cardT hu]
      · rw [ite_eq_right hs,filter_false_of_mem,card_empty,Nat.cast_zero]
        exact fun S hm h => hs (h.trans (mem_powersetCard.mp hm).1)
    have exp : linkMass W F v T = R.card * ((3-T.card).choose (2-T.card) : ℝ) := by
      unfold linkMass
      simp only [v,one_mul]
      rw [sum_congr rfl eq,← sum_filter,sum_const,nsmul_eq_mul]
    have ht := card_pos.mpr hit
    rcases (show T.card = 1 ∨ T.card = 2 by omega) with h1 | h2
    · obtain ⟨x,hx⟩ := card_eq_one.mp h1
      have sub : R ⊆ W.filter (fun U => x ∈ slots e M U) := fun U h => mem_filter.mpr
        ⟨(mem_filter.mp h).1,(mem_filter.mp h).2 (hx ▸ mem_singleton_self x)⟩
      have hh := (card_le_card sub).trans (slot_bound B M H hm hk hpos e x 0 (by decide))
      rw [exp,h1]
      norm_num [Nat.choose,P]
      have hx : (R.card : ℝ) ≤ slotCap n 0 := by exact_mod_cast hh
      nlinarith only [mul_le_mul_of_nonneg_right hx q₀,
        (show (0 : ℝ) ≤ (SquareCodegrees.constant : ℝ) * n ^ 2 by positivity)]
    · rw [exp,h2]
      simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,pow_zero]
      by_cases hr : R.Nonempty
      · obtain ⟨U,hu⟩ := hr
        have notE : e ∉ T := fun h => (mem_erase.mp (mem_sdiff.mp ((mem_filter.mp hu).2 h)).1).1 rfl
        have h3 : (insert e T).card = 3 := by rw [card_insert_of_notMem notE,h2]
        have sub : R ⊆ DuplicateDiagrams.link (system B) (insert e T) := by
          intro S hs
          obtain ⟨hW,hT⟩ := mem_filter.mp hs
          obtain ⟨hS,he,_⟩ := mem_filter.mp hW
          exact mem_filter.mpr ⟨hS,insert_subset he
            (hT.trans (sdiff_subset.trans (erase_subset ..)))⟩
        have h := (card_le_card sub).trans (SquareCodegrees.pinned_squares B (insert e T) hk hpos
          (by omega) (by omega))
        rw [h3] at h
        change _ ≤ SquareCodegrees.constant * n ^ 2 at h
        exact (show (R.card : ℝ) ≤ (SquareCodegrees.constant * n ^ 2 : ℕ) by exact_mod_cast h).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [not_nonempty_iff_eq_empty.mp hr,card_empty,Nat.cast_zero]; dsimp [P]; positivity
  have nn : 0 ≤ m := by dsimp [m]; positivity
  have pp : 0 ≤ P := by dsimp [P]; positivity
  have t := GroupedMoment.tail W F v (fun _ _ => zero_le_one) uni raw (atom q)
    (fun _ => MeasureTheory.measureReal_nonneg) q.2.1 nn pp (raw_law q) mean pins
    (SharedAsymptotic.order n)
  have eq (ω : Label V C → Bool) : count W F v (raw ω) =
      ∑ U ∈ W, (((slots e M U ∩ A ω).card.choose 2 : ℕ) : ℝ) := by
    unfold count
    apply sum_congr rfl
    intro U hU
    have sub := (mem_filter.mp hU).2.2.2
    have eqF : (F U).filter (· ⊆ raw ω) = (slots e M U ∩ A ω).powersetCard 2 := by
      ext S
      simp only [F,A,mem_filter,mem_powersetCard,subset_inter_iff]
      exact ⟨fun h => ⟨⟨h.1.1,h.1.1.trans sub,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩⟩
    rw [eqF,card_powersetCard]; exact one_mul _
  simp_rw [eq] at t
  exact t.trans (SharedAsymptotic.failure_le hn)

end RawPromotion

end FourFiveColouring
