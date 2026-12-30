/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Conditional laws of uniform subsets -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Uniform sampling with parts of the sample exposed -/

section
open Finset

/-- **Completions after revealing the outside set.** Fix $A\subseteq U$, $F\subseteq U\setminus
A$, and $|F|\le m$. For any property $P$, the number of $m$-subsets $H$ with $H\setminus A=F$ and
$P(H)$ equals the number of $(m-|F|)$-subsets $T$ of $A$ with $P(F\cup T)$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70)–(74))][kahn2023shamir]. -/
lemma fixed_outside_count {α : Type*} [DecidableEq α] {U A F : Finset α} (hA : A ⊆ U)
    (hF : F ⊆ U \ A) {m : ℕ} (hm : F.card ≤ m) (P : Finset α → Prop) [DecidablePred P] :
    ((U.powersetCard m).filter (fun H => H \ A = F ∧ P H)).card =
      ((A.powersetCard (m - F.card)).filter (fun T => P (F ∪ T))).card := by
  symm
  apply card_bij (fun T _ => F ∪ T)
  · intro T hT
    obtain ⟨hcard, hP⟩ := mem_filter.mp hT
    obtain ⟨hTA, hTk⟩ := mem_powersetCard.mp hcard
    have hd : Disjoint F A := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hF hx)).2
    have hdT := disjoint_of_subset_right hTA hd
    have he : (F ∪ T) \ A = F := by
      ext x
      simp only [mem_sdiff, mem_union]
      grind [disjoint_left.mp hd]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hF.trans sdiff_subset) (hTA.trans hA),
      by rw [card_union_of_disjoint hdT, hTk]; omega⟩, he, hP⟩
  · intro T hT S hS he
    have ht := (mem_powersetCard.mp (mem_filter.mp hT).1).1
    have hs := (mem_powersetCard.mp (mem_filter.mp hS).1).1
    have hd : Disjoint F A := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hF hx)).2
    simpa [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd,
      inter_eq_left.mpr ht, inter_eq_left.mpr hs] using congrArg (· ∩ A) he
  · intro H hH
    obtain ⟨hHU, hFA, hP⟩ := mem_filter.mp hH
    obtain ⟨_, hcard⟩ := mem_powersetCard.mp hHU
    have hsum := card_sdiff_add_card_inter H A
    rw [hFA, hcard] at hsum
    have he : F ∪ (H ∩ A) = H := hFA ▸ sdiff_union_inter H A
    have hp' : P (F ∪ H ∩ A) := by rw [he]; exact hP
    exact ⟨H ∩ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩, hp'⟩, he⟩

/-- **Two orders for generating an edge sample.** For $t\le m$, sum a statistic $g(H,T)$ over
$m$-subsets $H$ of a finite pool $U$ and $t$-subsets $T$ of $H$. The same sum is obtained by first
taking an $(m-t)$-subset $F$ of $U$ and then a $t$-subset $T$ of $U\setminus F$, evaluating
$g(F\cup T,T)$. The statistic may take values in any additive commutative monoid.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 9, viewpoints (A) and
(B))][kahn2023shamir]. -/
lemma two_viewpoint_sum {α R : Type*} [DecidableEq α] [AddCommMonoid R] (U : Finset α)
    {m t : ℕ} (ht : t ≤ m) (g : Finset α → Finset α → R) :
    (∑ H ∈ U.powersetCard m, ∑ T ∈ H.powersetCard t, g H T) =
      ∑ F ∈ U.powersetCard (m - t), ∑ T ∈ (U \ F).powersetCard t, g (F ∪ T) T := by
  let L := (U.powersetCard m).sigma (fun H => H.powersetCard t)
  let R' := (U.powersetCard (m - t)).sigma (fun F => (U \ F).powersetCard t)
  let cut := fun z : (Σ _ : Finset α, Finset α) => (⟨z.1 \ z.2, z.2⟩ : Σ _ : Finset α, Finset α)
  let join := fun z : (Σ _ : Finset α, Finset α) => (⟨z.1 ∪ z.2, z.2⟩ : Σ _ : Finset α, Finset α)
  have hcut z (hz : z ∈ L) : cut z ∈ R' ∧ join (cut z) = z := by
    obtain ⟨hH, hT⟩ := mem_sigma.mp hz
    obtain ⟨hU, hm⟩ := mem_powersetCard.mp hH
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
    refine ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans hU, ?_⟩,
      mem_powersetCard.mpr ⟨?_, hc⟩⟩, ?_⟩
    · simp [cut, card_sdiff_of_subset hsub, hc, hm]
    · exact fun x hx => mem_sdiff.mpr ⟨hU (hsub hx), fun he => (mem_sdiff.mp he).2 hx⟩
    · cases z; simp [cut, join, sdiff_union_of_subset hsub]
  have hjoin z (hz : z ∈ R') : join z ∈ L ∧ cut (join z) = z := by
    obtain ⟨hF, hT⟩ := mem_sigma.mp hz
    obtain ⟨hU, hm⟩ := mem_powersetCard.mp hF
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
    have hd : Disjoint z.1 z.2 := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hsub hy)).2 hx
    refine ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset hU (hsub.trans sdiff_subset), ?_⟩,
      mem_powersetCard.mpr ⟨subset_union_right, hc⟩⟩, ?_⟩
    · change (z.1 ∪ z.2).card = m
      rw [card_union_of_disjoint hd, hm, hc, Nat.sub_add_cancel ht]
    · cases z; simp [cut, join, union_sdiff_cancel_right hd]
  rw [← sum_sigma (U.powersetCard m) (fun H => H.powersetCard t)
        (fun z : Σ _ : Finset α, Finset α => g z.1 z.2),
      ← sum_sigma (U.powersetCard (m - t)) (fun F => (U \ F).powersetCard t)
        (fun z : Σ _ : Finset α, Finset α => g (z.1 ∪ z.2) z.2)]
  apply sum_bij (fun z _ => cut z) (fun z hz => (hcut z hz).1)
  · intro x hx y hy h
    exact (hcut x hx).2.symm.trans ((congrArg join h).trans (hcut y hy).2)
  · intro z hz
    exact ⟨join z, (hjoin z hz).1, (hjoin z hz).2⟩
  · intro z hz
    exact (congrArg (fun a => g a.1 a.2) (hcut z hz).2).symm

end

/-! ## Removing a conditioning on the outside edge set -/

section
open Finset

open Classical in
/-- **Combining bounds on finite conditioning classes.** Partition a finite sample space $L$
according to a function $f$. If, in every nonempty class, the number of outcomes satisfying a
property is at most $q$ times the size of that class, the number in the whole space is at most
$q|L|$. The assertion is a count identity followed by an inequality, with no conditional
probabilities at empty classes.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 6, after (64))][kahn2023shamir]. -/
lemma combine_fiber_bounds {α β : Type*} [DecidableEq β] (L : Finset α) (f : α → β)
    (P : α → Prop) [DecidablePred P] (q : ℝ)
    (h : ∀ z ∈ L.image f, ((L.filter (fun x => f x = z ∧ P x)).card : ℝ) ≤
      q * (L.filter (fun x => f x = z)).card) : ((L.filter P).card : ℝ) ≤ q * L.card := by
  classical
  let I := L.image f
  have hp : ∑ z ∈ I, ((L.filter (fun x => f x = z ∧ P x)).card : ℝ) = (L.filter P).card := by
    have he (z : β) : L.filter (fun x => f x = z ∧ P x) =
        (L.filter P).filter (fun x => f x = z) := by
      ext x; simp only [mem_filter]; tauto
    have hcover : (L.filter P).filter (fun x => f x ∈ I) = L.filter P :=
      filter_eq_self.mpr fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1
    simp only [he, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, hcover]
  have htot : ∑ z ∈ I, ((L.filter (fun x => f x = z)).card : ℝ) = L.card := by
    have hcover : L.filter (fun x => f x ∈ I) = L :=
      filter_eq_self.mpr fun x hx => mem_image_of_mem _ hx
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, hcover]
  rw [← hp, ← htot, mul_sum]
  exact sum_le_sum h

open Classical in
/-- **Transfer of a uniform layer bound to an induced pool.** Let $A\subseteq K$ be finite pools
and draw an $m$-subset $H$ of $K$. Suppose an event on $H$ can hold only if its restriction
$G=H\cap A$ satisfies $P$, and its size satisfies a predicate $J$. If the fraction satisfying
$P$ is at most $q\ge0$ on every feasible layer of $A$ whose size satisfies $J$, the original
event has probability at most $q$. Probabilities of empty layers are interpreted as zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 6, after (64))][kahn2023shamir]. -/
lemma restriction_layer_bound {α : Type*} [DecidableEq α] (K A : Finset α) (hA : A ⊆ K) (m : ℕ)
    (P E : Finset α → Prop) [DecidablePred P] [DecidablePred E] (J : ℕ → Prop) {q : ℝ} (hq : 0 ≤ q)
    (hpush : ∀ H ∈ K.powersetCard m, E H → J (H ∩ A).card ∧ P (H ∩ A))
    (hlayer : ∀ j, j ≤ A.card → J j → (((A.powersetCard j).filter P).card : ℝ) /
      (A.powersetCard j).card ≤ q) :
    (((K.powersetCard m).filter E).card : ℝ) / (K.powersetCard m).card ≤ q := by
  classical
  let L := K.powersetCard m
  rcases eq_empty_or_nonempty L with hnil | hpos
  · change ((L.filter E).card : ℝ) / L.card ≤ q; simpa [hnil] using hq
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hpos))).mpr
  apply combine_fiber_bounds L (fun H => H \ A) E q
  intro F hF
  obtain ⟨H₀, h₀, rfl⟩ := mem_image.mp hF
  let F := H₀ \ A
  let j := m - F.card
  obtain ⟨h₀K, h₀m⟩ := mem_powersetCard.mp h₀
  have hFK : F ⊆ K \ A := sdiff_subset_sdiff h₀K Subset.rfl
  have hFm : F.card ≤ m := (card_le_card sdiff_subset).trans_eq h₀m
  have hsz : (H₀ ∩ A).card = j := by
    have hc := card_sdiff_add_card_inter H₀ A
    change F.card + (H₀ ∩ A).card = H₀.card at hc
    dsimp only [j]; omega
  have hjA : j ≤ A.card := hsz ▸ card_le_card inter_subset_right
  let B := L.filter (fun H => H \ A = F ∧ E H)
  let D := L.filter (fun H => H \ A = F)
  have hden : D.card = (A.powersetCard j).card := by
    simpa only [and_true, filter_true, D, L, j] using
      fixed_outside_count hA hFK hFm (fun _ => True)
  change (B.card : ℝ) ≤ q * D.card
  rcases eq_empty_or_nonempty B with hnil | ⟨H, hH⟩
  · simp only [hnil, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hL, hkey, hev⟩ := mem_filter.mp hH
  have hh := card_sdiff_add_card_inter H A
  rw [hkey, (mem_powersetCard.mp hL).2] at hh
  have hj : (H ∩ A).card = j := by dsimp only [j]; omega
  have hbound := hlayer j hjA (hj ▸ (hpush H hL hev).1)
  have hsub : B ⊆ L.filter (fun S => S \ A = F ∧ P (S ∩ A)) := by
    intro S hS
    obtain ⟨hS, hk, hp⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hS, hk, (hpush S hS hp).2⟩
  have hcnt := card_le_card hsub
  rw [fixed_outside_count hA hFK hFm (fun S => P (S ∩ A))] at hcnt
  have htest : (A.powersetCard j).filter (fun T => P ((F ∪ T) ∩ A)) =
      (A.powersetCard j).filter P := by
    apply filter_congr
    intro T hT
    have hd : Disjoint F A := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hFK hx)).2
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd,
      inter_eq_left.mpr (mem_powersetCard.mp hT).1, empty_union]
  rw [hden]
  have hpos : (0 : ℝ) < (A.powersetCard j).card := by simp [Nat.choose_pos hjA]
  apply le_trans _ ((div_le_iff₀ hpos).mp hbound)
  exact Nat.cast_le.mpr (hcnt.trans_eq (congrArg card htest))

end

end MathlibExt.Combinatorics.Shamir
