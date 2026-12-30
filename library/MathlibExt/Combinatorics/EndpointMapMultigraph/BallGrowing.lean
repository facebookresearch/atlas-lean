/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ball growing in finite multigraphs

For a finite multigraph given by two endpoint maps `end₁ end₂ : E → V`, the ball
`ball end₁ end₂ U v r` around `v` inside a vertex set `U` starts from `{v}` and adds, `r` times,
the vertices of `U` joined by an edge to the current ball.

For `ε > 0` and `|E| < (1 + ε) ^ R`, a ball grown from any centre reaches, at some radius `r ≤ R`,
a point where the edges leaving it inside `U` number at most `ε` times its inner edges
(`EndpointMapMultigraph.exists_ball_stop`): otherwise its inner edges would grow by the factor
`1 + ε` at each step. Removing such balls one after the other gives deterministic ball growing
(B. Awerbuch, *Complexity of network synchronization*, 1985; N. Linial and M. Saks, *Low
diameter graph decompositions*, 1993), formalized here: `U` splits into pairwise disjoint balls,
each grown inside itself to a radius at most `R`, and at most `ε` times the inner edges of `U`
join two different balls (`EndpointMapMultigraph.exists_ball_partition`). On all the vertices the
radius `⌊log_{1+ε} |E|⌋ + 1` suffices (`EndpointMapMultigraph.exists_ball_partition_univ_logb`).
-/

@[expose] public section

namespace EndpointMapMultigraph

open Finset

section BallGrowing

variable {V E : Type*} [DecidableEq V] [Fintype E] (end₁ end₂ : E → V)

/-- The edges with both end points in `S`. -/
def innerEdges (S : Finset V) : Finset E :=
  univ.filter fun e => end₁ e ∈ S ∧ end₂ e ∈ S

/-- The edges with one end point in `S` and the other in `U \ S`. -/
def boundaryEdges (U S : Finset V) : Finset E :=
  univ.filter fun e => (end₁ e ∈ S ∧ end₂ e ∈ U \ S) ∨ (end₂ e ∈ S ∧ end₁ e ∈ U \ S)

/-- The vertices of `U` joined by an edge to a vertex of `S`. -/
def nbhdIn (U S : Finset V) : Finset V :=
  U.filter fun y => ∃ e, (end₁ e ∈ S ∧ end₂ e = y) ∨ (end₂ e ∈ S ∧ end₁ e = y)

/-- Start from `{v}` and add, `r` times, the vertices of `U` joined to the ball; `v ∉ U` allowed. -/
def ball (U : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 => ball U v r ∪ nbhdIn end₁ end₂ U (ball U v r)

/-- The next layer of a ball adds the neighbours of the current one inside `U`. -/
theorem ball_succ (U : Finset V) (v : V) (r : ℕ) :
    ball end₁ end₂ U v (r + 1) = ball end₁ end₂ U v r ∪ nbhdIn end₁ end₂ U (ball end₁ end₂ U v r) :=
  rfl

/-- The centre lies in every ball around it. -/
theorem mem_ball_self (U : Finset V) (v : V) (r : ℕ) : v ∈ ball end₁ end₂ U v r := by
  induction r with
  | zero => exact mem_singleton_self v
  | succ r ih => exact mem_union_left _ ih

/-- The balls around a vertex grow with the radius. -/
theorem ball_mono (U : Finset V) (v : V) : Monotone (ball end₁ end₂ U v) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

/-- A ball around a vertex of `U` grown inside `U` stays in `U`. -/
theorem ball_subset {U : Finset V} {v : V} (hv : v ∈ U) (r : ℕ) : ball end₁ end₂ U v r ⊆ U := by
  induction r with
  | zero => exact singleton_subset_iff.mpr hv
  | succ r ih => exact union_subset ih (filter_subset _ _)

/-- Inside all the vertices, the edges leaving `S` form its cut. -/
theorem boundaryEdges_univ [Fintype V] (S : Finset V) :
    boundaryEdges end₁ end₂ univ S = cut end₁ end₂ S := by
  ext e
  simp only [boundaryEdges, cut, mem_filter, mem_univ, true_and, mem_sdiff]
  by_cases h1 : end₁ e ∈ S <;> by_cases h2 : end₂ e ∈ S <;> simp [h1, h2]

namespace Internal

/-- The inner and leaving edges of `S` are distinct inner edges of `S ∪ nbhdIn U S`. -/
private theorem card_innerEdges_add_card_boundaryEdges_le (U S : Finset V) :
    (innerEdges end₁ end₂ S).card + (boundaryEdges end₁ end₂ U S).card
      ≤ (innerEdges end₁ end₂ (S ∪ nbhdIn end₁ end₂ U S)).card := by
  classical
  rw [← card_union_of_disjoint]
  · refine card_le_card fun e he => ?_
    simp only [innerEdges, boundaryEdges, nbhdIn, mem_union, mem_filter, mem_univ, true_and,
      mem_sdiff] at he ⊢
    rcases he with ⟨hs, ht⟩ | ⟨hs, htU, -⟩ | ⟨ht, hsU, -⟩
    · exact ⟨Or.inl hs, Or.inl ht⟩
    · exact ⟨Or.inl hs, Or.inr ⟨htU, e, Or.inl ⟨hs, rfl⟩⟩⟩
    · exact ⟨Or.inr ⟨hsU, e, Or.inr ⟨ht, rfl⟩⟩, Or.inl ht⟩
  · refine disjoint_left.mpr fun e he1 he2 => ?_
    simp only [innerEdges, boundaryEdges, mem_filter, mem_univ, true_and, mem_sdiff] at he1 he2
    rcases he2 with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h he1.2
    · exact h he1.1

/-- A larger vertex set has more inner edges. -/
private theorem innerEdges_mono {S T : Finset V} (h : S ⊆ T) :
    innerEdges end₁ end₂ S ⊆ innerEdges end₁ end₂ T :=
  fun e he => by
    simp only [innerEdges, mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨h he.1, h he.2⟩

/-- For `ε > 0`, `m < (1 + ε) ^ (⌊log_{1+ε} m⌋ + 1)`. -/
private theorem lt_pow_floor_logb_add_one {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (m : ℝ) < (1 + ε) ^ (⌊Real.logb (1 + ε) m⌋₊ + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero]
    positivity
  · have hb : (1 : ℝ) < 1 + ε := by linarith
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    calc (m : ℝ) = (1 + ε) ^ Real.logb (1 + ε) m :=
          (Real.rpow_logb (by linarith) hb.ne' hm').symm
      _ < (1 + ε) ^ ((⌊Real.logb (1 + ε) m⌋₊ + 1 : ℕ) : ℝ) :=
          (Real.rpow_lt_rpow_left_iff hb).mpr (by
            push_cast
            exact Nat.lt_floor_add_one _)
      _ = (1 + ε) ^ (⌊Real.logb (1 + ε) m⌋₊ + 1) := Real.rpow_natCast _ _

end Internal

/-- A ball around `v ∈ U` grown inside `U` is also the ball grown inside itself. -/
theorem ball_ball {U : Finset V} {v : V} (hv : v ∈ U) (r : ℕ) :
    ball end₁ end₂ (ball end₁ end₂ U v r) v r = ball end₁ end₂ U v r := by
  have key : ∀ s ≤ r, ball end₁ end₂ (ball end₁ end₂ U v r) v s = ball end₁ end₂ U v s := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
        rw [ball_succ, ball_succ, ih (by omega)]
        congr 1
        ext y
        simp only [nbhdIn, mem_filter]
        constructor
        · rintro ⟨hy, hex⟩
          exact ⟨ball_subset end₁ end₂ hv r hy, hex⟩
        · rintro ⟨hy, hex⟩
          refine ⟨ball_mono end₁ end₂ U v hs ?_, hex⟩
          rw [ball_succ]
          exact mem_union_right _ (mem_filter.mpr ⟨hy, hex⟩)
  exact key r le_rfl

/-- For `ε > 0`, `|E| < (1+ε)^R`: at some `r ≤ R`, leaving edges are `≤ ε` times inner edges. -/
theorem exists_ball_stop {ε : ℝ} (hε : 0 < ε) {R : ℕ}
    (hR : (Fintype.card E : ℝ) < (1 + ε) ^ R) (U : Finset V) (v : V) :
    ∃ r ≤ R, ((boundaryEdges end₁ end₂ U (ball end₁ end₂ U v r)).card : ℝ)
      ≤ ε * (innerEdges end₁ end₂ (ball end₁ end₂ U v r)).card := by
  by_contra h
  have h' : ∀ r ≤ R, ε * (innerEdges end₁ end₂ (ball end₁ end₂ U v r)).card
      < (boundaryEdges end₁ end₂ U (ball end₁ end₂ U v r)).card := fun r hr => by
    by_contra h''
    exact h ⟨r, hr, not_lt.mp h''⟩
  have hstep : ∀ r, ((innerEdges end₁ end₂ (ball end₁ end₂ U v r)).card : ℝ)
      + (boundaryEdges end₁ end₂ U (ball end₁ end₂ U v r)).card
      ≤ (innerEdges end₁ end₂ (ball end₁ end₂ U v (r + 1))).card := fun r => by
    rw [ball_succ]
    exact_mod_cast Internal.card_innerEdges_add_card_boundaryEdges_le end₁ end₂ U _
  have hgrow : ∀ r, 1 ≤ r → r ≤ R + 1 →
      (1 + ε) ^ (r - 1) ≤ ((innerEdges end₁ end₂ (ball end₁ end₂ U v r)).card : ℝ) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
        intro _
        have h0 := h' 0 (by omega)
        have hpos : (0 : ℝ) < (boundaryEdges end₁ end₂ U (ball end₁ end₂ U v 0)).card :=
          lt_of_le_of_lt (by positivity) h0
        have hone : (1 : ℝ) ≤ (boundaryEdges end₁ end₂ U (ball end₁ end₂ U v 0)).card := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
        have := hstep 0
        simp only [pow_zero, Nat.sub_self]
        linarith [(Nat.cast_nonneg _ :
          (0 : ℝ) ≤ (innerEdges end₁ end₂ (ball end₁ end₂ U v 0)).card)]
    | succ r hr ih =>
        intro hr'
        have h1 := ih (by omega)
        have h2 := h' r (by omega)
        have h3 := hstep r
        have hpow : (1 + ε) ^ (r + 1 - 1) = (1 + ε) * (1 + ε) ^ (r - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        nlinarith
  have hfin := hgrow (R + 1) (by omega) le_rfl
  have hle : ((innerEdges end₁ end₂ (ball end₁ end₂ U v (R + 1))).card : ℝ) ≤
      Fintype.card E := by
    exact_mod_cast card_le_univ _
  simp only [Nat.add_sub_cancel] at hfin
  linarith

/-- The inner edges of `U` contained in no part of `Parts`. -/
def crossingEdges (U : Finset V) (Parts : Finset (Finset V)) : Finset E :=
  (innerEdges end₁ end₂ U).filter fun e => ∀ B ∈ Parts, ¬ (end₁ e ∈ B ∧ end₂ e ∈ B)

/-- `Parts` splits `U` into disjoint balls, each grown inside itself to a radius at most `R`. -/
structure IsBallPartition (U : Finset V) (R : ℕ) (Parts : Finset (Finset V)) : Prop where
  /-- The parts cover `U`. -/
  biUnion_eq : Parts.biUnion id = U
  /-- The parts are pairwise disjoint. -/
  pairwiseDisjoint : (Parts : Set (Finset V)).PairwiseDisjoint id
  /-- Each part is the ball of radius at most `R` around one of its vertices, grown inside it. -/
  exists_ball_eq : ∀ B ∈ Parts, ∃ v ∈ B, ∃ r ≤ R, ball end₁ end₂ B v r = B

/-- For `ε > 0`, `|E| < (1+ε)^R`, a radius-`R` ball partition of `U` cuts `≤ ε |innerEdges U|`. -/
theorem exists_ball_partition {ε : ℝ} (hε : 0 < ε) {R : ℕ}
    (hR : (Fintype.card E : ℝ) < (1 + ε) ^ R) (U : Finset V) :
    ∃ Parts : Finset (Finset V), IsBallPartition end₁ end₂ U R Parts ∧
      ((crossingEdges end₁ end₂ U Parts).card : ℝ) ≤ ε * (innerEdges end₁ end₂ U).card := by
  classical
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
      rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · refine ⟨∅, ⟨by simp, by simp, by simp⟩, ?_⟩
        have : crossingEdges end₁ end₂ (∅ : Finset V) ∅ = ∅ := by
          ext e
          simp [crossingEdges, innerEdges]
        rw [this, card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨r, hr, hstop⟩ := exists_ball_stop end₁ end₂ hε hR U v
        set B := ball end₁ end₂ U v r with hB
        have hBU : B ⊆ U := ball_subset end₁ end₂ hv r
        have hvB : v ∈ B := mem_ball_self end₁ end₂ U v r
        have hlt : (U \ B).card < n := by
          have h1 := card_pos.mpr ⟨v, hvB⟩
          have h2 := card_sdiff_of_subset hBU
          have h3 := card_le_card hBU
          omega
        obtain ⟨Parts, ⟨hunion, hdisj, hrad⟩, hcut⟩ := ih (U \ B).card hlt (U \ B) rfl
        refine ⟨insert B Parts, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [biUnion_insert, hunion, id]
          exact union_sdiff_of_subset hBU
        · rw [coe_insert]
          refine hdisj.insert fun C hC _ => ?_
          have hCsub : C ⊆ U \ B := hunion ▸ subset_biUnion_of_mem id hC
          exact disjoint_of_subset_right hCsub disjoint_sdiff
        · intro C hC
          rcases mem_insert.mp hC with rfl | hC
          · exact ⟨v, hvB, r, hr, ball_ball end₁ end₂ hv r⟩
          · exact hrad C hC
        · have hsub : crossingEdges end₁ end₂ U (insert B Parts)
              ⊆ boundaryEdges end₁ end₂ U B ∪ crossingEdges end₁ end₂ (U \ B) Parts := by
            intro e he
            simp only [crossingEdges, innerEdges, mem_filter, mem_univ, true_and, mem_insert,
              forall_eq_or_imp] at he
            obtain ⟨⟨hs, ht⟩, hnB, hnP⟩ := he
            by_cases hsB : end₁ e ∈ B
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
                Or.inl ⟨hsB, mem_sdiff.mpr ⟨ht, fun htB => hnB ⟨hsB, htB⟩⟩⟩⟩)
            · by_cases htB : end₂ e ∈ B
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
                  Or.inr ⟨htB, mem_sdiff.mpr ⟨hs, hsB⟩⟩⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
                  mem_sdiff.mpr ⟨hs, hsB⟩, mem_sdiff.mpr ⟨ht, htB⟩⟩, hnP⟩)
          have hinner : (innerEdges end₁ end₂ B).card + (innerEdges end₁ end₂ (U \ B)).card
              ≤ (innerEdges end₁ end₂ U).card := by
            rw [← card_union_of_disjoint]
            · exact card_le_card (union_subset (Internal.innerEdges_mono end₁ end₂ hBU)
                (Internal.innerEdges_mono end₁ end₂ sdiff_subset))
            · exact disjoint_left.mpr fun e h1 h2 =>
                (mem_sdiff.mp (mem_filter.mp h2).2.1).2 (mem_filter.mp h1).2.1
          calc ((crossingEdges end₁ end₂ U (insert B Parts)).card : ℝ)
              ≤ ((boundaryEdges end₁ end₂ U B ∪
                  crossingEdges end₁ end₂ (U \ B) Parts).card : ℝ) := by
                exact_mod_cast card_le_card hsub
            _ ≤ (boundaryEdges end₁ end₂ U B).card +
                  (crossingEdges end₁ end₂ (U \ B) Parts).card := by
                exact_mod_cast card_union_le _ _
            _ ≤ ε * (innerEdges end₁ end₂ B).card + ε * (innerEdges end₁ end₂ (U \ B)).card :=
                add_le_add hstop hcut
            _ ≤ ε * (innerEdges end₁ end₂ U).card := by
                rw [← mul_add]
                gcongr
                exact_mod_cast hinner

/-- For `ε > 0`, `|E| < (1+ε)^R`, a radius-`R` ball partition of `V` cuts at most `ε |E|` edges. -/
theorem exists_ball_partition_univ [Fintype V] {ε : ℝ} (hε : 0 < ε) {R : ℕ}
    (hR : (Fintype.card E : ℝ) < (1 + ε) ^ R) :
    ∃ Parts : Finset (Finset V), IsBallPartition end₁ end₂ univ R Parts ∧
      ((crossingEdges end₁ end₂ univ Parts).card : ℝ) ≤ ε * Fintype.card E := by
  obtain ⟨Parts, h1, h2⟩ := exists_ball_partition end₁ end₂ hε hR univ
  refine ⟨Parts, h1, ?_⟩
  have hin : innerEdges end₁ end₂ (univ : Finset V) = univ := by
    ext e
    simp [innerEdges]
  simpa [hin] using h2

/-- For `ε > 0`, a ball partition of `V` of radius `⌊log_{1+ε} |E|⌋ + 1` cuts `≤ ε |E|` edges. -/
theorem exists_ball_partition_univ_logb [Fintype V] {ε : ℝ} (hε : 0 < ε) :
    ∃ Parts : Finset (Finset V),
      IsBallPartition end₁ end₂ univ (⌊Real.logb (1 + ε) (Fintype.card E)⌋₊ + 1) Parts ∧
      ((crossingEdges end₁ end₂ univ Parts).card : ℝ) ≤ ε * Fintype.card E :=
  exists_ball_partition_univ end₁ end₂ hε (Internal.lt_pow_floor_logb_add_one hε _)

end BallGrowing

end EndpointMapMultigraph
