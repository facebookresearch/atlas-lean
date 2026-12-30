/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SurvivalProxy
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! On survival of a distinguished root, accepted hits lie outside its single-blocker row.
Raw hits need not be accepted, and missing single hits do not exclude higher conflicts. -/

@[expose] public section

namespace FourFiveColouring

namespace OutsideSandwich

open Finset FiniteNibble SurvivalProxy

/-- **Single blockers outside a root row.** For blocker sets $K(b)$, take $(\bigcup_{b\in T}
K(b))\setminus K(e)$, deleting the blockers of the reference root $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def outside {E : Type*} [DecidableEq E] (K : E → Finset E) (e : E) (T : Finset E) :=
  T.biUnion K \ K e

/-- **Higher-order losses in a slot set.** For each slot $b\in T$ and witness size $k=3,4$, count
the witnesses through $b$ whose other members are all activated, then sum over $b,k$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def higher {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H A : Finset E) (T : Finset E) := ∑ b ∈ T, ∑ k ∈ ({3,4} : Finset ℕ),
  ((wit s C M H b k).filter (fun U => U.erase b ⊆ A)).card

private theorem higher_pos {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H A N T : Finset E) (hN : N ⊆ A) {b : E} (hb : b ∈ T) (k : ℕ) (hk : k ∈ ({3,4} : Finset ℕ))
    (h : ∃ U ∈ FiniteNibble.residual C M H k, b ∈ U ∧ U.erase b ⊆ N) :
    1 ≤ higher s C M H A T := by
  classical
  let v (x : E) (j : ℕ) := ((wit s C M H x j).filter (fun U => U.erase x ⊆ A)).card
  obtain ⟨U,hu,hbU,hU⟩ := h
  have hne : k ≠ 2 := by simp only [mem_insert,mem_singleton] at hk; omega
  have h₁ : 1 ≤ v b k := card_pos.mpr ⟨U,mem_filter.mpr ⟨by
    simp only [wit,ite_eq_right hne,mem_filter]; exact ⟨hu,hbU⟩, hU.trans hN⟩⟩
  have h₂ := single_le_sum (f := v b) (fun _ _ => Nat.zero_le _) hk
  exact (h₁.trans h₂).trans (single_le_sum (f := fun x => ∑ j ∈ ({3,4} : Finset ℕ), v x j)
    (fun _ _ => Nat.zero_le _) hb)

private theorem bonferroni (n : ℕ) : n ≤ 1 + n.choose 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]; omega

/- Both pointwise bounds for an entire tuple on true root survival. The lower side charges
higher conflicts and dummy deletions. The upper side charges rejected activations separately
from the ordinary two-hit Bonferroni term. -/
private theorem tuple {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (h₄ : ∀ U ∈ C, U.card = 4) (M H A Z : Finset E) (hel : Eligible s C M H) (hA : A ⊆ H)
    (e : E) (T : Finset E) (hT : T ⊆ H) :
    let N := accepted s C M A
    let L := live s C M H N Z
    let O := outside (killers s C M H) e T
    let hits := (O ∩ A).card
    let keep := if T ⊆ L then 1 else 0
    e ∈ L → (1 ≤ keep + hits + (T ∩ Z).card + higher s C M H A T) ∧
      keep + hits ≤ 1 + hits.choose 2 + (O ∩ (A \ N)).card := by
  classical
  intro N L O hits keep he
  have hN : N ⊆ A := accepted_subset ..
  have hroot := live_no_hit s C M H N Z he
  by_cases h : T ⊆ L
  · have eq : keep = 1 := ite_eq_left h
    have sub : O ∩ A ⊆ O ∩ (A \ N) := by
      intro g hg
      obtain ⟨ho,ha⟩ := mem_inter.mp hg
      obtain ⟨b,hb,hg'⟩ := mem_biUnion.mp (mem_sdiff.mp ho).1
      exact mem_inter.mpr ⟨ho,mem_sdiff.mpr
        ⟨ha,disjoint_left.mp (live_no_hit s C M H N Z (h hb)) hg'⟩⟩
    have hh : hits ≤ (O ∩ (A \ N)).card := card_le_card sub
    constructor <;> omega
  · have eq : keep = 0 := ite_eq_right h
    refine ⟨?_,by have hcount := bonferroni hits; omega⟩
    obtain ⟨b,hb,hl⟩ := not_subset.mp h
    rcases classify_loss s h₄ hel (hN.trans hA) (hT hb) hl with hz | ⟨g,hg,hn⟩ | h₂ | h₃
    · have hhit := card_pos.mpr (show (T ∩ Z).Nonempty from ⟨b,mem_inter.mpr ⟨hb,hz⟩⟩)
      omega
    · have ho : g ∈ O := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,hb,hg⟩,
        fun hei => disjoint_left.mp hroot hei hn⟩
      have hh : 0 < hits := card_pos.mpr ⟨g,mem_inter.mpr ⟨ho,hN hn⟩⟩
      omega
    · simp only [FiniteNibble.extra,mem_filter] at h₂
      have htriple := higher_pos s C M H A N T hN hb 3 (by decide) h₂.2
      omega
    · simp only [FiniteNibble.extra,mem_filter] at h₃
      have hquad := higher_pos s C M H A N T hN hb 4 (by decide) h₃.2
      omega

/-- **Column load of weighted rows.** For a label $g$, sum the weights of the rows $O_i$ that
contain $g$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def load {E ι : Type*} [DecidableEq E] (I : Finset ι) (O : ι → Finset E)
    (v : ι → ℝ) (g : E) : ℝ := ∑ i ∈ I with g ∈ O i, v i

/-- **Interchanging row and activation sums.** For finite weighted rows and any activation set
$A$, the sum of the row weights times $|O_i\cap A|$ equals the sum over $g\in A$ of the column
loads.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem flip {E ι : Type*} [DecidableEq E] (I : Finset ι) (O : ι → Finset E) (v : ι → ℝ)
    (A : Finset E) : (∑ i ∈ I, v i * ((O i ∩ A).card : ℝ)) = ∑ g ∈ A, load I O v g := by
  classical
  unfold load
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have eq : A.filter (· ∈ O i) = O i ∩ A := by ext g; simp [and_comm]
  simp [eq,mul_comm]

/-- **Two-sided survival accounting for a surviving root.** In a four-uniform eligible history
activate only available labels and give available slot rows nonnegative weights. If the root
survives, the original weight $W$ is at most the surviving weight plus raw outside hits, dummy and
higher losses. Surviving weight plus raw outside hits is at most $W$ plus double-hit and
rejected-hit charges.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem weighted {E V ι : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (h₄ : ∀ U ∈ C, U.card = 4) (M H A Z : Finset E) (hel : Eligible s C M H) (hA : A ⊆ H)
    (e : E) (I : Finset ι) (T : ι → Finset E) (hT : ∀ i ∈ I, T i ⊆ H) (v : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) :
    let N := accepted s C M A
    let L := live s C M H N Z
    let O := fun i => outside (killers s C M H) e (T i)
    let lin := ∑ g ∈ A, load I O v g
    let surv := ∑ i ∈ I with T i ⊆ L, v i
    let du := ∑ i ∈ I, v i * ((T i ∩ Z).card : ℝ)
    let ex := ∑ i ∈ I, v i * (higher s C M H A (T i) : ℝ)
    let dbl := ∑ i ∈ I, v i * (((O i ∩ A).card.choose 2 : ℕ) : ℝ)
    let rej := ∑ g ∈ A \ N, load I O v g
    e ∈ L → (∑ i ∈ I, v i) ≤ surv + lin + du + ex ∧
      surv + lin ≤ (∑ i ∈ I, v i) + dbl + rej := by
  classical
  intro N L O lin surv du ex dbl rej he
  let p (i : ι) : ℝ := if T i ⊆ L then 1 else 0
  have keep : (∑ i ∈ I, v i * p i) = surv := by simp [p,surv,sum_filter,mul_ite]
  have both (i : ι) (hi : i ∈ I) := tuple s C h₄ M H A Z hel hA e (T i) (hT i hi) he
  have low (i : ι) (hi : i ∈ I) : v i * 1 ≤ v i *
      (p i + (O i ∩ A).card + (T i ∩ Z).card + higher s C M H A (T i)) := by
    apply mul_le_mul_of_nonneg_left _ (hv i hi)
    dsimp [p]
    exact_mod_cast (both i hi).1
  have up (i : ι) (hi : i ∈ I) : v i * (p i + (O i ∩ A).card) ≤
      v i * (1 + ((O i ∩ A).card.choose 2 : ℕ) + (O i ∩ (A \ N)).card) := by
    apply mul_le_mul_of_nonneg_left _ (hv i hi)
    dsimp [p]
    exact_mod_cast (both i hi).2
  have ll := sum_le_sum low
  have uu := sum_le_sum up
  simp only [mul_add,sum_add_distrib,mul_one,keep,flip I O v A,flip I O v (A \ N)] at ll uu
  exact ⟨ll,uu⟩

/- Both pointwise bounds outside a protected family avoided by the accepted labels. Lower bounds
charge
higher conflicts and dummy deletions. The upper side charges rejected activations separately
from the ordinary two-hit Bonferroni term. -/
private theorem tuple_protected {E V : Type*} [DecidableEq E] (s : E → Finset V)
    (C : Finset (Finset E))
    (h₄ : ∀ U ∈ C, U.card = 4) (M H A Z : Finset E) (hel : Eligible s C M H) (hA : A ⊆ H)
    (G : Finset E) (T : Finset E) (hT : T ⊆ H) :
    let N := accepted s C M A
    let L := live s C M H N Z
    let O := T.biUnion (killers s C M H) \ G
    let hits := (O ∩ A).card
    let keep := if T ⊆ L then 1 else 0
    Disjoint G N → (1 ≤ keep + hits + (T ∩ Z).card + higher s C M H A T) ∧
      keep + hits ≤ 1 + hits.choose 2 + (O ∩ (A \ N)).card := by
  classical
  intro N L O hits keep hroot
  have hN : N ⊆ A := accepted_subset ..
  by_cases h : T ⊆ L
  · have eq : keep = 1 := ite_eq_left h
    have sub : O ∩ A ⊆ O ∩ (A \ N) := by
      intro g hg
      obtain ⟨ho,ha⟩ := mem_inter.mp hg
      obtain ⟨b,hb,hg'⟩ := mem_biUnion.mp (mem_sdiff.mp ho).1
      exact mem_inter.mpr ⟨ho,mem_sdiff.mpr
        ⟨ha,disjoint_left.mp (live_no_hit s C M H N Z (h hb)) hg'⟩⟩
    have hh : hits ≤ (O ∩ (A \ N)).card := card_le_card sub
    constructor <;> omega
  · have eq : keep = 0 := ite_eq_right h
    refine ⟨?_,by have hcount := bonferroni hits; omega⟩
    obtain ⟨b,hb,hl⟩ := not_subset.mp h
    rcases classify_loss s h₄ hel (hN.trans hA) (hT hb) hl with hz | ⟨g,hg,hn⟩ | h₂ | h₃
    · have hhit := card_pos.mpr (show (T ∩ Z).Nonempty from ⟨b,mem_inter.mpr ⟨hb,hz⟩⟩)
      omega
    · have ho : g ∈ O := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,hb,hg⟩,
        fun hei => disjoint_left.mp hroot hei hn⟩
      have hh : 0 < hits := card_pos.mpr ⟨g,mem_inter.mpr ⟨ho,hN hn⟩⟩
      omega
    · simp only [FiniteNibble.extra,mem_filter] at h₂
      have htriple := higher_pos s C M H A N T hN hb 3 (by decide) h₂.2
      omega
    · simp only [FiniteNibble.extra,mem_filter] at h₃
      have hquad := higher_pos s C M H A N T hN hb 4 (by decide) h₃.2
      omega

/-- **Two-sided accounting with a protected set.** In a four-uniform eligible history with
available activations and nonnegatively weighted available slot rows, remove a protected set $G$
from the blocker union of each row. If $G$ misses the accepted labels, the original weight is at
most surviving weight plus outside hits, dummy and higher losses. Surviving weight plus outside
hits is at most original weight plus double hits and rejected hits.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem weighted_protected {E V ι : Type*} [DecidableEq E] (s : E → Finset V)
    (C : Finset (Finset E))
    (h₄ : ∀ U ∈ C, U.card = 4) (M H A Z : Finset E) (hel : Eligible s C M H) (hA : A ⊆ H)
    (G : Finset E) (I : Finset ι) (T : ι → Finset E) (hT : ∀ i ∈ I, T i ⊆ H) (v : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) :
    let N := accepted s C M A
    let L := live s C M H N Z
    let O := fun i => (T i).biUnion (killers s C M H) \ G
    let lin := ∑ g ∈ A, load I O v g
    let surv := ∑ i ∈ I with T i ⊆ L, v i
    let du := ∑ i ∈ I, v i * ((T i ∩ Z).card : ℝ)
    let ex := ∑ i ∈ I, v i * (higher s C M H A (T i) : ℝ)
    let dbl := ∑ i ∈ I, v i * (((O i ∩ A).card.choose 2 : ℕ) : ℝ)
    let rej := ∑ g ∈ A \ N, load I O v g
    Disjoint G N → (∑ i ∈ I, v i) ≤ surv + lin + du + ex ∧
      surv + lin ≤ (∑ i ∈ I, v i) + dbl + rej := by
  classical
  intro N L O lin surv du ex dbl rej he
  let p (i : ι) : ℝ := if T i ⊆ L then 1 else 0
  have keep : (∑ i ∈ I, v i * p i) = surv := by simp [p,surv,sum_filter,mul_ite]
  have both (i : ι) (hi : i ∈ I) := tuple_protected s C h₄ M H A Z hel hA G (T i) (hT i hi) he
  have low (i : ι) (hi : i ∈ I) : v i * 1 ≤ v i *
      (p i + (O i ∩ A).card + (T i ∩ Z).card + higher s C M H A (T i)) := by
    apply mul_le_mul_of_nonneg_left _ (hv i hi)
    dsimp [p]
    exact_mod_cast (both i hi).1
  have up (i : ι) (hi : i ∈ I) : v i * (p i + (O i ∩ A).card) ≤
      v i * (1 + ((O i ∩ A).card.choose 2 : ℕ) + (O i ∩ (A \ N)).card) := by
    apply mul_le_mul_of_nonneg_left _ (hv i hi)
    dsimp [p]
    exact_mod_cast (both i hi).2
  have ll := sum_le_sum low
  have uu := sum_le_sum up
  simp only [mul_add,sum_add_distrib,mul_one,keep,flip I O v A,flip I O v (A \ N)] at ll uu
  exact ⟨ll,uu⟩

end OutsideSandwich

attribute [inherit_doc OutsideSandwich.load] OutsideSandwich.load.eq_1

end FourFiveColouring
