/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.PointCutoff
import MathlibExt.Geometry.MotionIncidences.SkewDirectrices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Light intersections on a surface of degree at least three

Take a family on an irreducible real surface of degree `d > 2`. If a skew
pair has more than `d²` common light neighbors, the other lines meet both
members of the pair. Two such distinct transversals can meet only on
a member of the pair. Otherwise the common-neighbor bound controls the
second moment of the degrees.
-/

namespace MathlibExt.Geometry.MotionIncidences

variable {A B L M : Line} {S T : Finset Line} {d k : ℕ}

private theorem projection_mem (h : IsCompl A.val B.val)
    (hs : L ≠ A → L ≠ B → ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val)
    {x : Fin 4 → ℝ} (hx : x ∈ L.val) : A.val.projection B.val h x ∈ L.val := by
  by_cases ha : L = A
  · subst L
    exact Submodule.projection_apply_mem h _
  by_cases hb : L = B
  · subst L
    rw [Submodule.projection_apply_of_mem_right h hx]
    exact B.val.zero_mem
  obtain ⟨h₁, h₂⟩ := hs ha hb
  obtain ⟨a, ha, b, hb, rfl⟩ := split_transversal h.disjoint h₁ h₂ hx
  rw [map_add, Submodule.projection_apply_of_mem_left h ha.2,
    Submodule.projection_apply_of_mem_right h hb.2, add_zero]
  exact ha.1

private theorem transversal_degree (ht : T ⊆ S) (k : ℕ) (h : IsCompl A.val B.val)
    (hs : ∀ L ∈ T, L ≠ A → L ≠ B → ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val)
    (hl : L ∈ T) (ha : L ≠ A) (hb : L ≠ B) :
    (neighbors T (LightMeet S k) L).card ≤ k + k := by
  classical
  obtain ⟨h₁, h₂⟩ := hs L hl ha hb
  obtain ⟨a, hla, ha0⟩ := (Submodule.ne_bot_iff _).mp (mt disjoint_iff.mpr h₁)
  obtain ⟨b, hlb, hb0⟩ := (Submodule.ne_bot_iff _).mp (mt disjoint_iff.mpr h₂)
  let U := neighbors T (LightMeet S k) L
  have hu : U ⊆ U ∩ starAt T a ∪ U ∩ starAt T b := by
    intro M hm
    obtain ⟨htm, _, x, hx, hx0, _⟩ := mem_neighbors.mp hm
    have hp (N : Line) (hn : N ∈ T) (hxn : x ∈ N.val) :=
      projection_mem h (hs N hn) hxn
    by_cases he : A.val.projection B.val h x = 0
    · have hy := (Submodule.projection_apply_eq_zero_iff h).mp he
      have hb' := contains_intersection hb (x := x) ⟨hx.1, hy⟩ hx0 hx.2 hlb
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm, mem_starAt.mpr ⟨htm, hb'⟩⟩)
    · have ha' := contains_intersection ha (x := A.val.projection B.val h x)
        ⟨hp L hl hx.1, Submodule.projection_apply_mem h x⟩ he (hp M htm hx.2) hla
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hm, mem_starAt.mpr ⟨htm, ha'⟩⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (light_neighbors_through ht hla.1 ha0 k)
      (light_neighbors_through ht hlb.1 hb0 k)))

private theorem transversal_pairs (ht : T ⊆ S) (hk : 0 < k) (h : IsCompl A.val B.val)
    (hs : ∀ L ∈ T, L ≠ A → L ≠ B → ¬Disjoint L.val A.val ∧ ¬Disjoint L.val B.val)
    (ha : A ∈ T) (hb : B ∈ T) :
    (pairs T (LightMeet S k)).card ≤ 4 * T.card * k := by
  classical
  rw [card_pairs]
  calc
    _ ≤ ∑ L ∈ T, (k + k + (if L = A then T.card else 0) +
        (if L = B then T.card else 0)) := by
      refine Finset.sum_le_sum fun L hl => ?_
      have hu : (neighbors T (LightMeet S k) L).card ≤ T.card :=
        Finset.card_le_card fun _ hx => (mem_neighbors.mp hx).1
      split
      · omega
      next hla =>
        split
        · omega
        next hlb => exact (transversal_degree ht k h hs hl hla hlb).trans (by omega)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left ha, ite_eq_left hb, nsmul_eq_mul]
      nlinarith [Nat.mul_le_mul_left T.card hk]

/-- In a subfamily `T ⊆ S` of real projective lines lying on an irreducible
homogeneous surface of degree `d > 2`, there are at most `(d+2)|T|k` ordered
pairs of distinct lines meeting at a point of at most `k` lines of `S`,
provided `k > 0` and `|T| ≤ k²`. -/
public theorem surface_pairs (ht : T ⊆ S) (hk : 0 < k) (htk : T.card ≤ k ^ 2)
    {F : MvPolynomial (Fin 4) ℝ} (hF : F.IsHomogeneous d) (hf : Irreducible F)
    (hd : 2 < d) (hs : ∀ L ∈ T, Contains F L) :
    (pairs T (LightMeet S k)).card ≤ (d + 2) * T.card * k := by
  classical
  by_cases he : ∃ A ∈ T, ∃ B ∈ T, Disjoint A.val B.val ∧
      d * d < (neighbors T (LightMeet S k) A ∩ neighbors T (LightMeet S k) B).card
  · obtain ⟨A, ha, B, hb, h, hc⟩ := he
    refine (transversal_pairs ht hk (complementary h) ?_ ha hb).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    intro L hl hla hlb
    refine skew_directrices h hF hf hd _ hc ?_ (hs L hl) hla hlb
    intro M hm
    obtain ⟨hma, hmb⟩ := Finset.mem_inter.mp hm
    obtain ⟨hm', hma⟩ := mem_neighbors.mp hma
    exact ⟨hs M hm', mt disjoint_comm.mp hma.meet,
      mt disjoint_comm.mp (mem_neighbors.mp hmb).2.meet⟩
  · apply card_pairs_le_of_common htk
    intro A ha B hb hne
    by_cases h : Disjoint A.val B.val
    · exact le_trans (le_of_not_gt fun hc => he ⟨A, ha, B, hb, h, hc⟩) (Nat.le_add_right _ _)
    · exact (incident_codegree ht hF hf (by omega) hs hne h).trans
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)

end MathlibExt.Geometry.MotionIncidences
