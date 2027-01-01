/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareBlockerExcess

public import MathlibExt.Combinatorics.FourFiveColouring.RealizedOutside
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Load bounds for the original, not deduplicated, rooted square strata. -/

@[expose] public section

namespace FourFiveColouring

namespace TrackedRows

open Finset FiniteNibble OutsideSandwich MarkedTriangleIncidence AlternatingSquare DuplicateDiagrams

/-- **Undecided slots in an original conflict.** For root $e$, old set $M$ and original conflict
$U$, the slots form $U\setminus(\{e\}\cup M)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def slots {E : Type*} [DecidableEq E] (e : E) (M U : Finset E) := U.erase e \ M

/-- **Original rooted conflicts of a fixed grade.** Select the original squares $U$ through $e$
with exactly $j$ old labels other than $e$ and all undecided slots available. Different original
squares are counted separately.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def stratum {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (e : Label V C) (j : ℕ) := (system B).filter fun U =>
  e ∈ U ∧ ((U.erase e) ∩ M).card = j ∧ slots e M U ⊆ H

/-- **Number of undecided slots.** An original row in grade $j$ has $3-j$ undecided slots.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem slot_card {V C : Type*} [DecidableEq V] [DecidableEq C]
    {B M H U : Finset (Label V C)} {e : Label V C} {j : ℕ} (h : U ∈ stratum B M H e j) :
    (slots e M U).card = 3 - j := by
  obtain ⟨hS,he,hj,_⟩ := mem_filter.mp h
  have h₄ := uniform B hS
  have h₃ := card_erase_of_mem he
  have hsum := card_sdiff_add_card_inter (U.erase e) M
  unfold slots
  omega

private theorem one_slot {V C : Type*} [DecidableEq V] [DecidableEq C]
    {B M H U : Finset (Label V C)} {e b : Label V C} (h : U ∈ stratum B M H e 2)
    (hb : b ∈ slots e M U) : slots e M U = {b} := by
  obtain ⟨f,eq⟩ := card_eq_one.mp (show (slots e M U).card = 1 from slot_card h)
  have heq : b = f := mem_singleton.mp (eq ▸ hb)
  exact heq ▸ eq

/- With two old slots, the one live slot of a surviving root is an actual single blocker. -/
private theorem last_blocker {V C : Type*} [DecidableEq V] [DecidableEq C]
    {B M H U : Finset (Label V C)} {e b : Label V C} (heH : e ∈ H) (hem : e ∉ M)
    (h : U ∈ stratum B M H e 2) (hb : b ∈ slots e M U) :
    b ∈ killers (chart V C).support (system B) M H e := by
  classical
  obtain ⟨hS,he,_,sub⟩ := mem_filter.mp h
  have eq := one_slot h hb
  have ne : b ≠ e := (mem_erase.mp (mem_sdiff.mp hb).1).1
  have hr : U \ M = {e,b} := by
    have hs : (U \ M).erase e = slots e M U := by ext x; simp [slots,and_assoc]
    rw [← eq,← hs,insert_erase (mem_sdiff.mpr ⟨he,hem⟩)]
  simp only [killers,mem_filter]
  refine ⟨sub hb,Or.inr (Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨U,hS,hr⟩,?_,card_pair ne.symm⟩))⟩
  exact insert_subset heH (singleton_subset_iff.mpr (sub hb))

/-- **Incidence cap for one undecided slot.** At grades zero and one take $L_0 n^5$ and $21L_0n^2$
respectively; at every other grade take $441$, with $L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def slotCap (n j : ℕ) := if j = 0 then SquareCodegrees.constant * n ^ 5 else
  if j = 1 then 21 * SquareCodegrees.constant * n ^ 2 else 441

/-- **Original rows using a specified slot.** For a matching on $n>0$ vertices with at most $n$
colours and $j\leq2$, the number of grade-$j$ rows at a fixed root using a prescribed label as an
undecided slot is at most the grade's slot-incidence cap.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem slot_bound {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (e b : Label V C)
    (j : ℕ) (hj : j ≤ 2) : ((stratum B M H e j).filter fun U => b ∈ slots e M U).card ≤
      slotCap (Fintype.card V) j := by
  classical
  let I := (stratum B M H e j).filter fun U => b ∈ slots e M U
  by_cases hem : I.Nonempty
  · obtain ⟨U₀,h₀⟩ := hem
    have hb₀ := (mem_filter.mp h₀).2
    have be : b ≠ e := (mem_erase.mp (mem_sdiff.mp hb₀).1).1
    have bm : b ∉ M := (mem_sdiff.mp hb₀).2
    have inS {U : Finset (Label V C)} (h : U ∈ I) : U ∈ system B ∧ {e,b} ⊆ U := by
      obtain ⟨hs,hb⟩ := mem_filter.mp h
      obtain ⟨hS,he,_⟩ := mem_filter.mp hs
      exact ⟨hS,insert_subset he (singleton_subset_iff.mpr (mem_erase.mp (mem_sdiff.mp hb).1).2)⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · have sub : I ⊆ link (system B) {e,b} := fun _ h => mem_filter.mpr (inS h)
      have hcard := card_pair be.symm
      exact (card_le_card sub).trans ((SquareCodegrees.pinned_squares B {e,b} hk hn
        (by omega) (by omega)).trans_eq (by rw [hcard]; rfl))
    · have sub : I ⊆ OldSquarePins.mixed B M e b := by
        intro U h
        obtain ⟨hS,ss⟩ := inS h
        have hcard := (mem_filter.mp (mem_filter.mp h).1).2.2.1
        obtain ⟨g,hg⟩ := card_pos.mp (show 0 < ((U.erase e) ∩ M).card by omega)
        obtain ⟨hU,hM⟩ := mem_inter.mp hg
        obtain ⟨hne,hgU⟩ := mem_erase.mp hU
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hS,ss⟩,g,hM,hgU,hne,fun eq => bm (eq ▸ hM)⟩
      exact (card_le_card sub).trans (OldSquarePins.mixed_cap B M hm hk hn e b be.symm)
    · let G := OldSquarePins.old M e b
      have sub : I ⊆ (G.powersetCard 2).image (fun P => insert e (insert b P)) := by
        intro U h
        obtain ⟨hS,ss⟩ := inS h
        obtain ⟨hs,hb⟩ := mem_filter.mp h
        have hc := (mem_filter.mp hs).2.2.1
        let P := (U.erase e) ∩ M
        have incl : P ⊆ G := by
          intro g hg
          obtain ⟨hm',hM⟩ := mem_inter.mp hg
          obtain ⟨hne,hgU⟩ := mem_erase.mp hm'
          exact OldSquarePins.mem_old (mem_filter.mp hS).2 (ss (mem_insert_self ..))
            (ss (mem_insert_of_mem (mem_singleton_self b))) hgU be.symm hne.symm
            (fun eq => bm (eq.symm ▸ hM)) hM
        have eq := one_slot hs hb
        have part : insert b P = U.erase e := by
          have heq : ({b} : Finset _) ∪ P = U.erase e := by
            rw [← eq]; exact sdiff_union_inter ..
          simpa only [singleton_union] using heq
        exact mem_image.mpr ⟨P,mem_powersetCard.mpr ⟨incl,hc⟩,
          part ▸ insert_erase (ss (mem_insert_self ..))⟩
      have hG := OldSquarePins.card_old M hm e b
      refine (card_le_card sub).trans (card_image_le.trans ?_)
      rw [card_powersetCard]
      exact (Nat.choose_le_pow G.card 2).trans (Nat.pow_le_pow_left hG 2)
  · change I.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    exact Nat.zero_le _

private theorem Kcap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (b : Label V C) :
    (killers (chart V C).support (system B) M H b).card ≤ SquareProxy.D (Fintype.card V) :=
  (card_le_card (killers_subset B H M hm b)).trans
    ((JointOverlap.blockers_size (OldColouring.degree_le_two hm) hk H b).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))

private theorem rev {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) {x g : E} (hx : x ∈ H) (hg : g ∈ killers s C M H x) :
    x ∈ killers s C M H g := by
  classical
  simp only [killers,mem_filter] at hg ⊢
  rcases hg.2 with rfl | h | h
  · exact ⟨hx,Or.inl rfl⟩
  · exact ⟨hx,Or.inr (Or.inl (fun d => h d.symm))⟩
  · exact ⟨hx,Or.inr (Or.inr (by rwa [pair_comm]))⟩

/-- **Cap on an outside-blocker column.** Multiply the slot-incidence cap by the common-blocker
cap $\tau$ at grade two and by the square blocker scale at all other grades.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def columnCap (n j : ℕ) (τ : ℝ) :=
  (if j = 2 then τ else (SquareProxy.D n : ℝ)) * slotCap n j

/-- **Column bound for original rows.** Let $e$ be available but not old, with an old matching,
$n>0$ vertices and at most $n$ colours. If the common blocker count of $e$ with each
support-disjoint available label is at most $\tau\geq0$, then for $j\leq2$ the number of rows
whose outside blocker set contains a given label is bounded by the corresponding column cap.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem outside_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (e : Label V C)
    (he : e ∈ H) (hem : e ∉ M) (j : ℕ) (hj : j ≤ 2) (τ : ℝ) (hτ : 0 ≤ τ) :
    let K := killers (chart V C).support (system B) M H
    (∀ g ∈ H, Disjoint ((chart V C).support e) ((chart V C).support g) →
      ((K e ∩ K g).card : ℝ) ≤ τ) → ∀ g,
      (((stratum B M H e j).filter (fun U => g ∈ outside K e (slots e M U))).card : ℝ) ≤
        columnCap (Fintype.card V) j τ := by
  classical
  intro K bound g
  let I := stratum B M H e j
  let X := I.filter (fun U => g ∈ outside K e (slots e M U))
  let row (b : Label V C) := I.filter (fun U => b ∈ slots e M U)
  let A := if j = 2 then K e ∩ K g else K g
  have rb (b : Label V C) (_ : b ∈ A) : (row b).card ≤ slotCap (Fintype.card V) j :=
    slot_bound B M H hm hk hn e b j hj
  have lift {U : Finset (Label V C)} (hu : U ∈ X) :
      ∃ b ∈ slots e M U, g ∈ K b ∧ b ∈ K g := by
    obtain ⟨hI,hout⟩ := mem_filter.mp hu
    obtain ⟨b,hb,hg⟩ := mem_biUnion.mp (mem_sdiff.mp hout).1
    have sub := (mem_filter.mp hI).2.2.2
    exact ⟨b,hb,hg,rev _ _ _ _ (sub hb) hg⟩
  have sub : X ⊆ A.biUnion row := by
    intro U hU
    obtain ⟨b,hb,_,hg⟩ := lift hU
    refine mem_biUnion.mpr ⟨b,?_,mem_filter.mpr ⟨(mem_filter.mp hU).1,hb⟩⟩
    by_cases h : j = 2
    · have hI : U ∈ stratum B M H e 2 := h ▸ (mem_filter.mp hU).1
      simpa only [A,ite_eq_left h] using mem_inter.mpr ⟨last_blocker he hem hI hb,hg⟩
    · simpa only [A,ite_eq_right h] using hg
  have nn : 0 ≤ columnCap (Fintype.card V) j τ := by unfold columnCap; split <;> positivity
  by_cases no : X.Nonempty
  · obtain ⟨U,hU⟩ := no
    obtain ⟨b,_,hg,_⟩ := lift hU
    have hgH : g ∈ H := by simp only [K,killers,mem_filter] at hg; exact hg.1
    have dis : Disjoint ((chart V C).support e) ((chart V C).support g) := by
      by_contra ho
      apply (mem_sdiff.mp (mem_filter.mp hU).2).2
      simp only [K,killers,mem_filter]
      exact ⟨hgH,Or.inr (Or.inl ho)⟩
    have hcard : (A.card : ℝ) ≤ if j = 2 then τ else (SquareProxy.D (Fintype.card V) : ℝ) := by
      by_cases h : j = 2
      · simpa only [A,ite_eq_left h] using bound g hgH dis
      · simp only [A,ite_eq_right h]
        exact_mod_cast Kcap B M H hm hk g
    have h := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ rb)
    exact (show (X.card : ℝ) ≤ A.card * (slotCap (Fintype.card V) j : ℝ) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))
  · change (X.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero]
    exact nn

/-- **Outside blockers per original row.** For an old matching on $n$ vertices with at most $n$
colours, each original rooted row has at most three times the square blocker scale in its outside
blocker set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem outside_size {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (e : Label V C) (j : ℕ) {U : Finset (Label V C)}
    (hU : U ∈ stratum B M H e j) :
    (outside (killers (chart V C).support (system B) M H) e (slots e M U)).card ≤
      3 * SquareProxy.D (Fintype.card V) := by
  apply (card_le_card sdiff_subset).trans
  refine (card_biUnion_le_card_mul _ _ _ (fun b _ => Kcap B M H hm hk b)).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [slot_card hU]; omega

end TrackedRows

attribute [inherit_doc TrackedRows.columnCap] TrackedRows.columnCap.eq_1
attribute [inherit_doc TrackedRows.slotCap] TrackedRows.slotCap.eq_1
attribute [inherit_doc TrackedRows.slots] TrackedRows.slots.eq_1
attribute [inherit_doc TrackedRows.stratum] TrackedRows.stratum.eq_1

end FourFiveColouring
