/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coupled paths of distinct edge deletions -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Ordered paths of sampling without replacement -/

section
open Finset

/-- **Ordered paths of distinct deletions.** For a finite initial pool $U$, take all lists of $t$
successive draws from $U$ without replacement. At $t=0$ this consists of the empty list alone;
there are no such paths if $t>|U|$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
@[expose] def deletionPaths {α : Type*} [DecidableEq α] (U : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | t + 1 => U.biUnion fun e => (deletionPaths (U.erase e) t).image (List.cons e)

/-- **Pool after a deletion list.** Starting from $U$, erase each object in the list in order.
Erasing an absent object has no effect, and the empty list returns $U$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
@[expose] def remaining {α : Type*} [DecidableEq α] (U : Finset α) : List α → Finset α
  | [] => U
  | e :: es => remaining (U.erase e) es

/-- **Splitting a path sum at the first deletion.** For any statistic in an additive commutative
monoid, the sum over ordered paths of $t+1$ deletions from $U$ equals the sum over $e\in U$ and
paths of $t$ deletions from $U\setminus\{e\}$, with $e$ prepended before evaluating the statistic.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
lemma sum_deletionPaths_succ {α R : Type*} [DecidableEq α] [AddCommMonoid R] (U : Finset α)
    (t : ℕ) (f : List α → R) : (∑ L ∈ deletionPaths U (t + 1), f L) =
      ∑ e ∈ U, ∑ L ∈ deletionPaths (U.erase e) t, f (e :: L) := by
  have hdis : (U : Set α).PairwiseDisjoint (fun e =>
      (deletionPaths (U.erase e) t).image (List.cons e)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro l hi hj
    obtain ⟨s, _, he⟩ := mem_image.mp hi
    obtain ⟨r, _, he'⟩ := mem_image.mp hj
    exact hij (List.cons.inj (he.trans he'.symm)).1
  rw [deletionPaths, sum_biUnion hdis]
  apply sum_congr rfl
  intro e _
  exact sum_image (fun a _ b _ h => (List.cons.inj h).2)

/-- **Number of ordered deletion paths.** From a finite set of size $N$, the number of ordered
deletion paths of length $t$ is the falling factorial $(N)_t$, equal to one if $t=0$ and zero if
$t>N$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
lemma count_deletionPaths {α : Type*} [DecidableEq α] (U : Finset α) (t : ℕ) :
    (deletionPaths U t).card = U.card.descFactorial t := by
  induction t generalizing U with
  | zero => simp [deletionPaths]
  | succ t ih =>
    have h := sum_deletionPaths_succ U t (fun _ => (1 : ℕ))
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ih] at h
    rw [h]
    have he (e : α) (heU : e ∈ U) : (U.erase e).card.descFactorial t =
        (U.card - 1).descFactorial t := by rw [card_erase_of_mem heU]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, Nat.cast_id]
    cases hc : U.card with
    | zero => simp [Nat.descFactorial_succ]
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

/-- **Deletions never enlarge the pool.** For any finite set $U$ and any list of objects, the set
remaining after erasing the list is a subset of $U$. The list need not be a legal path.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
lemma remaining_subset {α : Type*} [DecidableEq α] (U : Finset α) (L : List α) :
    remaining U L ⊆ U := by
  induction L generalizing U with
  | nil => exact Subset.rfl
  | cons e L ih => exact (ih (U.erase e)).trans (erase_subset _ _)

-- Every fixed residual graph of size m occurs on the same number of deletion paths. This
-- identity relates path probabilities to the fixed-size model even for predicates of the endpoint.
open Classical in
private lemma paths_to_layer {α : Type*} [DecidableEq α] (U : Finset α) (t m : ℕ)
    (ht : m + t = U.card)
    (P : Finset α → Prop) [DecidablePred P] :
    ((deletionPaths U t).filter (fun L => P (remaining U L))).card =
      ((U.powersetCard m).filter P).card * t.factorial := by
  classical
  have point (V : Finset α) (t : ℕ) (S : Finset α) (hs : S ⊆ V) (h : S.card + t = V.card) :
      ((deletionPaths V t).filter (fun L => remaining V L = S)).card = t.factorial := by
    induction t generalizing V with
    | zero =>
      have he : S = V := eq_of_subset_of_card_le hs (by omega)
      rw [card_filter, deletionPaths, sum_singleton, remaining, he, ite_eq_left rfl]
      rfl
    | succ t ih =>
      rw [card_filter, sum_deletionPaths_succ]
      have inner (e : α) (he : e ∈ V) :
          (∑ L ∈ deletionPaths (V.erase e) t, if remaining V (e :: L) = S then 1 else 0) =
            (if e ∈ S then 0 else t.factorial) := by
        by_cases heS : e ∈ S
        · have hne (L : List α) : remaining V (e :: L) ≠ S := fun heq =>
            notMem_erase e V (remaining_subset (V.erase e) L (heq.symm ▸ heS))
          simp [hne, heS]
        · rw [ite_eq_right heS]
          change (∑ L ∈ deletionPaths (V.erase e) t,
            if remaining (V.erase e) L = S then 1 else 0) = _
          rw [← card_filter]
          apply ih
          · exact fun x hx => mem_erase.mpr ⟨fun heq => heS (heq ▸ hx), hs hx⟩
          · rw [card_erase_of_mem he]; omega
      rw [sum_congr rfl inner]
      have he : V.filter (fun e => e ∉ S) = V \ S := by ext; simp
      have hsum := sum_filter (s := V) (fun e => e ∉ S) (fun _ => t.factorial)
      simp only [he, ite_not, sum_const, nsmul_eq_mul, Nat.cast_id, card_sdiff_of_subset hs] at hsum
      rw [← hsum, show V.card - S.card = t + 1 by omega, Nat.factorial_succ]
  have sz (V : Finset α) (k : ℕ) (L : List α) (hL : L ∈ deletionPaths V k) :
      (remaining V L).card + k = V.card := by
    induction k generalizing V L with
    | zero => obtain rfl := mem_singleton.mp hL; simp [remaining]
    | succ k ih =>
      obtain ⟨e, he, hz⟩ := mem_biUnion.mp hL
      obtain ⟨ys, hys, rfl⟩ := mem_image.mp hz
      have h := ih (V.erase e) ys hys
      rw [card_erase_of_mem he] at h
      have hpos := card_pos.mpr ⟨e, he⟩
      change (remaining (V.erase e) ys).card + (k + 1) = V.card
      omega
  let B := (U.powersetCard m).filter P
  have hm (L : List α) (hL : L ∈ deletionPaths U t) : remaining U L ∈ U.powersetCard m :=
    mem_powersetCard.mpr ⟨remaining_subset U L, by have h := sz U t L hL; omega⟩
  have heq : (deletionPaths U t).filter (fun L => P (remaining U L)) =
      (deletionPaths U t).filter (fun L => remaining U L ∈ B) := filter_congr fun L hL => by
    simp only [B, mem_filter, hm L hL, true_and]
  rw [heq, ← sum_card_fiberwise_eq_card_filter]
  have hf (S : Finset α) (hS : S ∈ B) := (mem_powersetCard.mp (mem_filter.mp hS).1)
  rw [sum_congr rfl (fun S hS => point U t S (hf S hS).1 ((hf S hS).2 ▸ ht))]
  simp [B]

end

/-! ## Prefix probabilities along the uniform deletion process -/

section
open Finset

/-- **A prefix is a legal deletion path.** For a legal path of $t$ deletions from a finite set $U$
and $s\le t$, its first $s$ entries form a legal path of $s$ deletions from the same pool.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
lemma prefix_valid {α : Type*} [DecidableEq α] (U : Finset α) (L : List α) {t : ℕ}
    (hL : L ∈ deletionPaths U t) {s : ℕ} (hs : s ≤ t) : L.take s ∈ deletionPaths U s := by
  induction s generalizing t U L with
  | zero => simp [deletionPaths]
  | succ s ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨e, he, htail⟩ := mem_biUnion.mp hL
    obtain ⟨xs, hxs, rfl⟩ := mem_image.mp htail
    exact mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨xs.take s, ih (U.erase e) xs hxs (by omega), rfl⟩⟩

/-- **Size after a legal path.** If a path of $t$ successive deletions without replacement starts
at the finite set $U$, the number of objects left plus $t$ is exactly $|U|$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, deletion
process)][kahn2023shamir]. -/
lemma size_remaining {α : Type*} [DecidableEq α] (U : Finset α) (L : List α) {t : ℕ}
    (hL : L ∈ deletionPaths U t) : (remaining U L).card + t = U.card := by
  induction t generalizing U L with
  | zero => obtain rfl := mem_singleton.mp hL; simp [remaining]
  | succ t ih =>
    obtain ⟨e, he, htail⟩ := mem_biUnion.mp hL
    obtain ⟨xs, hxs, rfl⟩ := mem_image.mp htail
    have h := ih (U.erase e) xs hxs
    rw [card_erase_of_mem he] at h
    have hpos := card_pos.mpr ⟨e, he⟩
    change (remaining (U.erase e) xs).card + (t + 1) = U.card
    omega

private lemma count_extensions_of_prefix {α : Type*} [DecidableEq α] (U : Finset α) (L : List α)
    {s : ℕ} (hL : L ∈ deletionPaths U s) (r : ℕ) :
    ((deletionPaths U (s + r)).filter (fun w => w.take s = L)).card =
      (U.card - s).descFactorial r := by
  induction s generalizing L U with
  | zero => obtain rfl := mem_singleton.mp hL; simp [count_deletionPaths]
  | succ s ih =>
    obtain ⟨e, he, hh⟩ := mem_biUnion.mp hL
    obtain ⟨xs, hxs, rfl⟩ := mem_image.mp hh
    rw [card_filter, show s + 1 + r = s + r + 1 by omega, sum_deletionPaths_succ]
    have heq (x : α) : (∑ ys ∈ deletionPaths (U.erase x) (s + r),
      if (x :: ys).take (s + 1) = e :: xs then 1 else 0) =
        if x = e then (U.card - (s + 1)).descFactorial r else 0 := by
      by_cases hx : x = e
      · subst x
        simp only [List.take_succ_cons, List.cons.injEq, true_and, ↓reduceIte, ← card_filter]
        rw [ih (U.erase e) xs hxs, card_erase_of_mem he]
        congr 1; omega
      · simp [hx]
    rw [sum_congr rfl (fun x _ => heq x)]
    simp [he]

open Classical in
/-- **Prefix law for uniform deletion paths.** For $s\le t\le |U|$, the probability that the first
$s$ deletions of a uniform ordered $t$-path satisfy a specified property equals its probability
for a uniform ordered $s$-path. Every prefix has the same number of completions.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (17)–(19))][kahn2023shamir]. -/
lemma prefix_probability {α : Type*} [DecidableEq α] (U : Finset α) {t s : ℕ}
    (hs : s ≤ t) (ht : t ≤ U.card) (P : List α → Prop) [DecidablePred P] :
    (((deletionPaths U t).filter (fun w => P (w.take s))).card : ℝ) / (deletionPaths U t).card =
      (((deletionPaths U s).filter P).card : ℝ) / (deletionPaths U s).card := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  let F := deletionPaths U (s + r)
  let G := deletionPaths U s
  have hcount (B : Finset (List α)) (hB : B ⊆ G) :
      (F.filter (fun w => w.take s ∈ B)).card = B.card * (U.card - s).descFactorial r := by
    rw [← sum_card_fiberwise_eq_card_filter]
    rw [sum_congr rfl (fun L hL => count_extensions_of_prefix U L (hB hL) r)]
    simp
  have hmem (w : List α) (hw : w ∈ F) : w.take s ∈ G := prefix_valid U w hw (Nat.le_add_right s r)
  have hden := hcount G Subset.rfl
  have hd : F.filter (fun w => w.take s ∈ G) = F := filter_eq_self.mpr hmem
  rw [hd] at hden
  have hnum := hcount (G.filter P) (filter_subset P G)
  have he : F.filter (fun w => w.take s ∈ G.filter P) = F.filter (fun w => P (w.take s)) :=
    filter_congr fun w hw => by simp only [mem_filter, hmem w hw, true_and]
  rw [he] at hnum
  change ((F.filter _).card : ℝ) / F.card = _
  rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
  have hpos : 0 < (U.card - s).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  exact mul_div_mul_right _ _ (by exact_mod_cast hpos.ne')

open Classical in
/-- **Law of the undeleted set.** If $m+t=|U|$, the undeleted set after a uniform ordered $t$-path
is a uniform $m$-subset of $U$. The identity holds for every predicate on that set.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 2, (6)–(11))][kahn2023shamir]. -/
lemma endpoint_probability {α : Type*} [DecidableEq α] (U : Finset α) {t m : ℕ}
    (h : m + t = U.card) (P : Finset α → Prop) [DecidablePred P] :
    (((deletionPaths U t).filter (fun w => P (remaining U w))).card : ℝ) /
      (deletionPaths U t).card =
      (((U.powersetCard m).filter P).card : ℝ) / (U.powersetCard m).card := by
  have hD := paths_to_layer U t m h (fun _ => True)
  simp only [filter_true] at hD
  rw [paths_to_layer U t m h P, hD, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_ne_zero t))

end

/-! ## Uniform layer bounds along one ordered deletion path -/

section
open Finset

open Classical in
/-- **Transferring a family of layer bounds to one deletion path.** Begin with a finite set $K$,
remove $T\leq |K|$ elements in uniformly random order without replacement, and fix a finite
index set $I$. Suppose each indexed event has probability at most $q$ on every uniform layer
of size $m$ with $|K|-T\leq m\leq |K|$. The probability that any of these events occurs at
any prefix, including both endpoints, is at most $(T+1)|I|q$. Events may depend on the layer
size. No independence among times or indices is assumed.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, proof of (20))][kahn2023shamir];
the finite union bound is derived here. -/
lemma path_layer_union {α ι : Type*} [DecidableEq α] (K : Finset α) {T : ℕ} (hT : T ≤ K.card)
    (I : Finset ι) (P : ι → ℕ → Finset α → Prop) {q : ℝ}
    (h : ∀ m, K.card - T ≤ m → m ≤ K.card → ∀ i ∈ I,
      (((K.powersetCard m).filter (P i m)).card : ℝ) / (K.powersetCard m).card ≤ q) :
    let F := deletionPaths K T
    ((F.filter (fun w => ∃ s ≤ T, ∃ i ∈ I, let H := remaining K (w.take s)
      P i H.card H)).card : ℝ) / F.card ≤ (T + 1 : ℝ) * I.card * q := by
  classical
  let F := deletionPaths K T
  let J := range (T + 1) ×ˢ I
  let B := fun z : ℕ × ι => F.filter (fun w =>
    P z.2 (K.card - z.1) (remaining K (w.take z.1)))
  have hup (z : ℕ × ι) (hz : z ∈ J) : ((B z).card : ℝ) / F.card ≤ q := by
    obtain ⟨hs, hi⟩ := mem_product.mp hz
    have hsT : z.1 ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hs)
    let m := K.card - z.1
    have hsize : m + z.1 = K.card := Nat.sub_add_cancel (hsT.trans hT)
    have hp := prefix_probability K hsT hT (fun w => P z.2 m (remaining K w))
    exact (hp.trans (endpoint_probability K hsize (P z.2 m))).trans_le
      (h m (Nat.sub_le_sub_left hsT _) (Nat.sub_le ..) z.2 hi)
  let E := F.filter (fun w => ∃ s ≤ T, ∃ i ∈ I, let H := remaining K (w.take s)
    P i H.card H)
  have hsub : E ⊆ J.biUnion B := by
    intro w hw
    obtain ⟨hw, s, hs, i, hi, he⟩ := mem_filter.mp hw
    have hc := size_remaining K (w.take s) (prefix_valid K w hw hs)
    refine mem_biUnion.mpr ⟨(s, i), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hs), hi⟩, ?_⟩
    exact mem_filter.mpr ⟨hw, (show K.card - s = (remaining K (w.take s)).card by omega) ▸ he⟩
  have hcount := (card_le_card hsub).trans card_biUnion_le
  have hu : (E.card : ℝ) / F.card ≤ ∑ z ∈ J, ((B z).card : ℝ) / F.card := by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
  exact (hu.trans (sum_le_sum hup)).trans_eq (by simp [J, Nat.cast_mul])

end

end MathlibExt.Combinatorics.Shamir
