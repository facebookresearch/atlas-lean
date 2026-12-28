/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.OldSquarePins
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Uniform rejection-witness link bounds, including a one-over-n saving on all intermediate
pins of higher residual conflicts. Equal labels are never used as two activation coordinates. -/

@[expose] public section

namespace FourFiveColouring

namespace ResidualProfile

open Finset FiniteNibble SurvivalProxy DuplicateDiagrams MarkedTriangleIncidence AlternatingSquare

/-- **Union of witnesses over available roots.** For witness size $k$, take the union of the
size-$k$ witness families of all available labels, using their supports and the current residual
conflicts.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def family {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (k : ℕ) := H.biUnion (fun b => wit s C M H b k)

private theorem pair_rev {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) {b f : E} (hb : b ∈ H) (hf : f ∈ killers s C M H b) :
    b ∈ killers s C M H f := by
  classical
  simp only [FiniteNibble.killers,mem_filter] at hf ⊢
  refine ⟨hb,?_⟩
  rcases hf.2 with rfl | ho | hc
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (fun h => ho h.symm))
  · exact Or.inr (Or.inr (by rwa [pair_comm]))

/-- **Witness-family uniformity.** Every member of the union of size-$k$ witness families has
exactly $k$ elements.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem uniform {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (k : ℕ) {U : Finset E} (hu : U ∈ family s C M H k) : U.card = k := by
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hu
  classical
  unfold wit at h
  split at h
  · rename_i eq
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact (card_pair (mem_erase.mp hf).1.symm).trans eq.symm
  · exact (mem_filter.mp (mem_filter.mp h).1).2.2

private theorem at_one {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (k : ℕ) (x : E) : link (family s C M H k) {x} ⊆ wit s C M H x k := by
  classical
  intro U hu
  obtain ⟨hF,hx⟩ := mem_filter.mp hu
  have hx' := singleton_subset_iff.mp hx
  obtain ⟨b,hb,hU⟩ := mem_biUnion.mp hF
  by_cases h : k = 2
  · simp only [wit,h,ite_true] at hU ⊢
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hU
    rcases mem_insert.mp hx' with rfl | hx'
    · exact mem_image.mpr ⟨f,hf,rfl⟩
    · obtain rfl := mem_singleton.mp hx'
      exact mem_image.mpr ⟨b,mem_erase.mpr ⟨(mem_erase.mp hf).1.symm,
        pair_rev s C M H hb (mem_erase.mp hf).2⟩,pair_comm ..⟩
  · simp only [wit,ite_eq_right h,mem_filter] at hU ⊢
    exact ⟨hU.1,hx'⟩

private theorem sub_res {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) {k : ℕ} (hk : k ≠ 2) : family s C M H k ⊆ FiniteNibble.residual C M H k := by
  intro U hu
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hu
  simp only [wit,ite_eq_right hk,mem_filter] at h
  exact h.1

private theorem sub_base {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) : family (chart V C).support (system B) M H 4 ⊆ system B := by
  intro S hs
  obtain ⟨hI,_,hc⟩ := mem_filter.mp (sub_res _ _ _ _ (by decide : 4 ≠ 2) hs)
  obtain ⟨T,hT,eq⟩ := mem_image.mp hI
  have ss : S ⊆ T := eq ▸ sdiff_subset
  have h4 := AlternatingSquare.uniform B hT
  exact eq_of_subset_of_card_le ss (by omega) ▸ hT

/-- **Residual witness scale.** For $n$ vertices set $D(n)=(696+21L_0)n^3$, with
$L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def D (n : ℕ) := (696 + 21 * SquareCodegrees.constant) * n ^ 3

private theorem scale_le (n : ℕ) : SquareProxy.D n ≤ D n :=
  Nat.mul_le_mul_right _ (by decide : 696 + 5 * SquareCodegrees.constant ≤
    696 + 21 * SquareCodegrees.constant)

/-- **Improved codegrees of higher residual witnesses.** For an old matching on $n>0$ vertices
with at most $n$ colours, let $k=3,4$ and $2\leq|T|<k$. The number of distinct size-$k$
residual-profile witnesses containing $T$, multiplied by $n$, is at most $D(n)^{k-|T|}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem saving {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (k : ℕ) (h3 : 3 ≤ k) (h4 : k ≤ 4) (T : Finset (Label V C))
    (ht : 2 ≤ T.card) (htk : T.card < k) :
    (link (family (chart V C).support (system B) M H k) T).card * Fintype.card V ≤
      D (Fintype.card V) ^ (k - T.card) := by
  classical
  let n := Fintype.card V
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · have hT : T.card = 2 := by omega
    have sub : link (family (chart V C).support (system B) M H 3) T ⊆
        link (FiniteNibble.residual (system B) M H 3) T :=
      filter_subset_filter _ (sub_res _ _ _ _ (by decide))
    have h := (card_le_card sub).trans (OldSquarePins.residual_pair_cap B M H hm hk hn T hT)
    simp only [hT,Nat.reduceSub,pow_one]
    refine (Nat.mul_le_mul_right n h).trans ?_
    dsimp [D,n]
    ring_nf; omega
  · have sub : link (family (chart V C).support (system B) M H 4) T ⊆ link (system B) T :=
      filter_subset_filter _ (sub_base B M H)
    have h := (card_le_card sub).trans
      (SquareCodegrees.pinned_squares B T hk hn (by omega) (by omega))
    rcases (show T.card = 2 ∨ T.card = 3 by omega) with hc | hc
    · rw [hc] at h ⊢
      change _ ≤ SquareCodegrees.constant * n ^ 5 at h
      refine (Nat.mul_le_mul_right n h).trans ?_
      calc
        _ = SquareCodegrees.constant * n ^ 6 := by ring
        _ ≤ D n ^ 2 := by
          simpa only [D,mul_pow,← pow_mul,Nat.reduceMul] using Nat.mul_le_mul_right (n ^ 6)
            (by decide : SquareCodegrees.constant ≤ (696 + 21 * SquareCodegrees.constant) ^ 2)
    · rw [hc] at h ⊢
      change _ ≤ SquareCodegrees.constant * n ^ 2 at h
      refine (Nat.mul_le_mul_right n h).trans ?_
      simp only [Nat.reduceSub,pow_one]
      calc
        _ = SquareCodegrees.constant * n ^ 3 := by ring
        _ ≤ D n := Nat.mul_le_mul_right _ (by decide : SquareCodegrees.constant ≤
          696 + 21 * SquareCodegrees.constant)

/-- **Codegrees for nonempty pins in the residual family.** For an old matching on $n>0$ vertices
with at most $n$ colours, size $2\leq k\leq4$, and $1\leq|T|\leq k$, at most $D(n)^{k-|T|}$
size-$k$ residual witnesses contain $T$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (k : ℕ) (h2 : 2 ≤ k) (h4 : k ≤ 4) (T : Finset (Label V C))
    (ht : T.Nonempty) (htk : T.card ≤ k) :
    (link (family (chart V C).support (system B) M H k) T).card ≤
      D (Fintype.card V) ^ (k - T.card) := by
  classical
  by_cases he : T.card = k
  · have sub : link (family (chart V C).support (system B) M H k) T ⊆ {T} := by
      intro U hu
      obtain ⟨hf,hs⟩ := mem_filter.mp hu
      exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by rw [uniform _ _ _ _ _ hf,he])).symm
    exact (card_le_card sub).trans_eq (by simp [he])
  by_cases h1 : T.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have hj : k ∈ ({2,3,4} : Finset ℕ) := by simp; omega
    exact (card_le_card (at_one _ _ _ _ k x)).trans
      ((SquareProxy.witness_cap B M H hm hk hn x k hj).trans
        (by rw [card_singleton]; exact Nat.pow_le_pow_left (scale_le _) _))
  · have hp := card_pos.mpr ht
    have h := saving B M H hm hk hn k (by omega) h4 T (by omega) (by omega)
    exact (Nat.le_mul_of_pos_right _ hn).trans h

end ResidualProfile

attribute [inherit_doc ResidualProfile.D] ResidualProfile.D.eq_1

end FourFiveColouring
