/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Minimum panel edits for two tail-count gains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle scores, p. 24; §3.5.4, Definition 3.29, p. 71. Vadhan studies bounded
oracle scores and deviation thresholds. The two-threshold upgrade protocol and its sharp joint
cost are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedThresholdPanelRepair
open Finset
variable {I A : Type*} [DecidableEq I] [LinearOrder A]

/-- **Eligible positions for a threshold gain.** A baseline score strictly below
the cutoff is replaced by its own permitted upgrade reaching or exceeding it. Restrict
to the supplied finite panel. One position may cross both cutoffs at once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle scores, p. 24; §3.5.4, Definition 3.29, p. 71. Vadhan tests sampled oracle
values against accuracy thresholds. This panel-edit model tracks tail counts of individual
scores. -/
def eligible (P : Finset I) (x y : I → A) (t : A) := P.filter (fun i ↦ x i<t ∧ t≤y i)

/-- **Joint cost for two threshold-count gains.** Each score has one allowed
upgrade, no smaller than its baseline. To gain at least $s,t$ threshold exceedances
using at most $k$ changed positions, the individual eligibility counts must suffice,
$k$ must cover each gain separately, and $s+t$ cannot exceed $k$ plus the number
eligible at both cutoffs. These tests suffice for one panel, not just two separately
chosen repairs. Equal thresholds and zero target gains are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle scores, p. 24; §3.5.4, Definition 3.29, p. 71. Vadhan studies threshold
guarantees for finite sampling. The exact common edit-budget criterion for paired exceedance
gains is proved here. -/
theorem budget (P : Finset I) (x y : I → A) (up : ∀ i ∈ P, x i ≤ y i) (l h : A) (s t k : ℕ) :
    let E := eligible P x y l; let F := eligible P x y h
    let tail := fun (z : I → A) u ↦ (P.filter (fun i ↦ u≤z i)).card
    let read := fun (U : Finset I) i ↦ if i ∈ U then y i else x i
    (∃ U ⊆ P,U.card≤k ∧ tail x l+s≤tail (read U) l ∧ tail x h+t≤tail (read U) h) ↔
      s≤E.card ∧ t≤F.card ∧ s≤k ∧ t≤k ∧ s+t≤k+(E ∩ F).card := by
  classical
  intro E F tail read
  have gain U u : tail (read U) u=tail x u+(U ∩ eligible P x y u).card := by
    let H := P.filter (fun i ↦ u≤x i)
    have eq : P.filter (fun i ↦ u≤read U i)=H ∪ (U ∩ eligible P x y u) := by
      ext i; by_cases mem : i ∈ U <;> by_cases base : u≤x i <;>
        simp [read,H,eligible,mem,base] <;> grind
    have dis : Disjoint H (U ∩ eligible P x y u) := by
      rw [disjoint_left]; intro i hi hj
      exact (mem_filter.mp (mem_inter.mp hj).2).2.1.not_ge (mem_filter.mp hi).2
    change (P.filter _).card=_; rw [eq]; exact card_union_of_disjoint dis
  simp_rw [gain]; change (∃ U ⊆ P,U.card≤k ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨U,_,size,sl,tl⟩
    have a : s≤(U ∩ E).card := Nat.le_of_add_le_add_left sl
    have b : t≤(U ∩ F).card := Nat.le_of_add_le_add_left tl
    have ub := card_le_card (show U ∩ E ⊆ U from inter_subset_left)
    have vb := card_le_card (show U ∩ F ⊆ U from inter_subset_left)
    have ee := card_le_card (show U ∩ E ⊆ E from inter_subset_right)
    have ff := card_le_card (show U ∩ F ⊆ F from inter_subset_right)
    have sum := card_union_add_card_inter (U ∩ E) (U ∩ F)
    have union : (U ∩ E) ∪ (U ∩ F) ⊆ U := by grind
    have cap : (U ∩ E) ∩ (U ∩ F) ⊆ E ∩ F := by grind
    have g := card_le_card union; have j := card_le_card cap; omega
  · rintro ⟨se,tf,sk,tk,room⟩; let C := E ∩ F; let c := C.card
    let m := min c (max s t)
    obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (s := C) (n := m) (min_le_left ..)
    have extra (G : Finset I) (v : ℕ) (vc : v≤G.card) (cg : C ⊆ G) :
        ∃ H ⊆ G \ W,H.card=v-m := by
      apply exists_subset_card_eq; rw [card_sdiff_of_subset (sub.trans cg),sz]; omega
    obtain ⟨L,el,ll⟩ := extra E s se inter_subset_left
    obtain ⟨H,fh,hh⟩ := extra F t tf inter_subset_right
    let U := W ∪ L ∪ H
    have we : W ⊆ E := sub.trans inter_subset_left; have wf : W ⊆ F := sub.trans inter_subset_right
    have le : L ⊆ E := el.trans sdiff_subset; have hf : H ⊆ F := fh.trans sdiff_subset
    have ep : E ⊆ P := filter_subset ..; have fp : F ⊆ P := filter_subset ..
    have upan : U ⊆ P := union_subset (union_subset (we.trans ep) (le.trans ep)) (hf.trans fp)
    have wb : W ∪ L ⊆ U ∩ E := by dsimp [U]; grind
    have wh : W ∪ H ⊆ U ∩ F := by dsimp [U]; grind
    have disL : Disjoint W L := by
      rw [disjoint_left]; intro i wi li; exact (mem_sdiff.mp (el li)).2 wi
    have disH : Disjoint W H := by
      rw [disjoint_left]; intro i wi hi; exact (mem_sdiff.mp (fh hi)).2 wi
    have left := card_le_card wb; have right := card_le_card wh
    rw [card_union_of_disjoint disL,sz,ll] at left; rw [card_union_of_disjoint disH,sz,hh] at right
    have num := card_union_le (W ∪ L) H; rw [card_union_of_disjoint disL,sz,ll,hh] at num
    refine ⟨U,upan,?_,?_,?_⟩
    · change (W ∪ L ∪ H).card≤k; dsimp [m,c,C] at num; omega
    · change tail x l+s≤tail x l+(U ∩ E).card; omega
    · change tail x h+t≤tail x h+(U ∩ F).card; omega

end MathlibExt.Probability.PairedThresholdPanelRepair
