/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TwinSquareTail
public import MathlibExt.Combinatorics.FourFiveColouring.NibbleSquareEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Charge the intersection of two actual single-blocker rows to direct overlaps and
historically realized square diagrams, without ever counting rejected hits as selections. -/

@[expose] public section

namespace FourFiveColouring

namespace SharedRowCharge

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare JointOverlap RequestRows
open DuplicateDiagrams TwinSquareRows

private theorem witness {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (e b : Label V C)
    (hk : b ∈ killers (chart V C).support (system B) M H e) (hnd : b ∉ direct H e) :
    ∃ R ∈ triples (system B) e, b ∈ R ∧ R.erase b ⊆ M := by
  classical
  simp only [FiniteNibble.killers,mem_filter] at hk
  have dis : Disjoint ((chart V C).support e) ((chart V C).support b) := by
    by_contra h
    exact hnd (mem_filter.mpr ⟨hk.1,h⟩)
  have ne : b ≠ e := by
    rintro rfl
    obtain ⟨x,hx⟩ : ((chart V C).support b).Nonempty := card_pos.mp (by rw [support_eq,
      MarkedTriangleDegrees.card_gadgetSupport b.three b.inside b.different]; decide)
    exact disjoint_left.mp dis hx hx
  have hr := ((hk.2.resolve_left ne).resolve_left (not_not_intro dis))
  obtain ⟨T,hT,eq⟩ := mem_image.mp (mem_filter.mp hr).1
  have sub : ({e,b} : Finset _) ⊆ T := eq ▸ sdiff_subset
  refine ⟨T.erase e,mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,sub (mem_insert_self ..)⟩,rfl⟩,
    mem_erase.mpr ⟨ne,sub (mem_insert_of_mem (mem_singleton_self b))⟩,?_⟩
  intro x hx
  obtain ⟨hxb,hxe'⟩ := mem_erase.mp hx
  obtain ⟨hxe,hxT⟩ := mem_erase.mp hxe'
  by_contra hM
  have hpair : x ∈ ({e,b} : Finset _) := eq ▸ mem_sdiff.mpr ⟨hxT,hM⟩
  exact hxb (mem_singleton.mp ((mem_insert.mp hpair).resolve_left hxe))

/-- **Twin diagrams witnessed inside a history.** For rooted triple families at $e,a$, count
ordered twin diagrams with $k$ required labels whose required set is contained in $X$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def tally {V C : Type*} [DecidableEq V] [DecidableEq C] (B X : Finset (Label V C))
    (e a : Label V C) (k : ℕ) : ℕ :=
  ((diagrams (triples (system B) e) (triples (system B) a) k).filter (fun u => need u ⊆ X)).card

/-- **Charging the intersection of two blocker rows.** For support-disjoint roots, at most $n$
colours on $n$ vertices, and an old matching $M\subseteq X$, the count of common single blockers
is at most $24576n^2$ plus the three twin-diagram tallies inside $X$ for $k=2,3,4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem bound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H X : Finset (Label V C)) (hm : Matching (chart V C).support M) (hX : M ⊆ X)
    (hk : Fintype.card C ≤ Fintype.card V) {e a : Label V C}
    (hd : Disjoint ((chart V C).support e) ((chart V C).support a)) :
    (killers (chart V C).support (system B) M H e ∩
      killers (chart V C).support (system B) M H a).card ≤
      24576 * Fintype.card V ^ 2 + tally B X e a 2 + tally B X e a 3 + tally B X e a 4 := by
  classical
  let F := triples (system B) e
  let G := triples (system B) a
  let K := killers (chart V C).support (system B) M H
  let D := direct H; let W := via (OldColouring.colour M) H
  let small := (D e ∩ D a ∪ D e ∩ W a) ∪ D a ∩ W e
  let J (k : ℕ) := (diagrams F G k).filter fun u => need u ⊆ X
  let P (k : ℕ) := (J k).image Prod.fst
  have small_le : small.card ≤ 24576 * Fintype.card V ^ 2 := by
    have mixed (x y : Label V C) := direct_via (OldColouring.degree_le_two hm)
      (OldColouring.symmetric hm) hk H x y
    exact (card_union_le ..).trans ((Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add (both_direct H hk hd) (mixed e a))) _).trans
      ((Nat.add_le_add_left (mixed a e) _).trans_eq (by ring)))
  have alt {x y : Label V C} (hy : y ∈ K x) (hn : y ∉ D x) : y ∈ W x :=
    (mem_union.mp (killers_subset B H M hm x hy)).resolve_left hn
  have sub : K e ∩ K a ⊆ small ∪ (P 2 ∪ P 3 ∪ P 4) := by
    intro b hb
    obtain ⟨he,ha⟩ := mem_inter.mp hb
    by_cases h₁ : b ∈ D e
    · by_cases h₂ : b ∈ D a
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h₁,h₂⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h₁,alt ha h₂⟩)))
    by_cases h₂ : b ∈ D a
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h₂,alt he h₁⟩))
    obtain ⟨R,hr,hbR,hRX⟩ := witness B M H e b he h₁
    obtain ⟨S,hs,hbS,hSX⟩ := witness B M H a b ha h₂
    let u : Row (Label V C) := (b,R,S)
    have hu : need u ⊆ X := by
      intro x hx
      obtain ⟨hne,hmem⟩ := mem_erase.mp hx
      exact hX ((mem_union.mp hmem).elim (fun h => hRX (mem_erase.mpr ⟨hne,h⟩))
        (fun h => hSX (mem_erase.mpr ⟨hne,h⟩)))
    have hC : ∀ T ∈ system B, T.card = 4 := fun _ h => uniform B h
    have hcR : R.card = 3 := triples_uniform _ hC _ _ hr
    have hcS : S.card = 3 := triples_uniform _ hC _ _ hs
    have hi : 0 < (R ∩ S).card := card_pos.mpr ⟨b,mem_inter.mpr ⟨hbR,hbS⟩⟩
    have hmax := card_union_add_card_inter R S
    have hmin : R.card ≤ (R ∪ S).card := card_le_card subset_union_left
    have grad : (need u).card = 2 ∨ (need u).card = 3 ∨ (need u).card = 4 := by
      have hcard : (need u).card = (R ∪ S).card - 1 := card_erase_of_mem (mem_union_left _ hbR)
      omega
    have put (k : ℕ) (h : (need u).card = k) : b ∈ P k := mem_image.mpr ⟨u,mem_filter.mpr
      ⟨mem_diagrams.mpr ⟨hr,hs,hbR,hbS,h⟩,hu⟩,rfl⟩
    apply mem_union_right
    rcases grad with h | h | h
    · exact mem_union_left _ (mem_union_left _ (put 2 h))
    · exact mem_union_left _ (mem_union_right _ (put 3 h))
    · exact mem_union_right _ (put 4 h)
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small_le
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))))
  have hp (k : ℕ) : (P k).card ≤ tally B X e a k := card_image_le
  have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
  change (K e ∩ K a).card ≤ _
  omega

end SharedRowCharge

end FourFiveColouring
