/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike
public import Mathlib.Data.Finset.Sort

/-!
# Translation-normalized and reflection-reduced turnpike answers

Every arbitrary integer realization can be shifted into the returned family without
altering its distances. Reflection in the common diameter pairs members of this family.
Keep the lexicographically smaller coordinate list in each such orbit without identifying
unrelated homometric solutions.
-/

public section
namespace Cslib.Algorithms.Lean.Turnpike
open Int.Turnpike Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **Remove only the translation degree of freedom.** Subtract the actual minimum
of a nonempty set. The unique empty set is unchanged.

Source: original-set normalization defined here. -/
def normalize (P : Finset ℤ) : Finset ℤ := if h : P.Nonempty then shift (-P.min' h) P else ∅

/-- **Normalization preserves cardinality and the original distance multiset.** Thus
no unnormalized integer solution is lost by making zero the least point.

Source: consequence proved here from translation invariance of the ordered-pair spectrum. -/
theorem normalize_spec (P : Finset ℤ) : Normalized (normalize P) ∧
    (normalize P).card = P.card ∧ distances (normalize P) = distances P := by
  by_cases ne : P.Nonempty
  · rw [normalize,dite_eq_left ne]; refine ⟨⟨fun _ => ?_,?_⟩,?_,distances_shift ..⟩
    · exact mem_image.mpr ⟨_,min'_mem _ _,neg_add_cancel _⟩
    · intro z m; obtain ⟨x,h,rfl⟩ := mem_image.mp m
      have := min'_le P x h; change 0 ≤ -P.min' ne + x; omega
    · unfold shift; apply card_image_of_injective; intro a b eq; exact add_left_cancel eq
  · obtain rfl := not_nonempty_iff_eq_empty.mp ne; simp [normalize,Normalized]

/-- **The enumerator decides realizability with no origin assumed.** Every arbitrary
integer realization is represented by its translate, while every enumerated set itself
is already such a realization. No reflection quotient or uniqueness promise is needed.

Source: completeness after quotienting translations, proved here. -/
theorem exists_iff (n : ℕ) (D : Multiset ℕ) : (reconstruct n D).Nonempty ↔
    ∃ P : Finset ℤ, P.card = n ∧ distances P = D := by
  constructor
  · rintro ⟨P,m⟩; exact ⟨P,((mem_reconstruct ..).mp m).2⟩
  · rintro ⟨P,size,data⟩; obtain ⟨ok,c,d⟩ := normalize_spec P
    exact ⟨_,(mem_reconstruct ..).mpr ⟨ok,c.trans size,d.trans data⟩⟩

/-- **Closure of all exact answers under diameter reflection.** For empty data this
also handles both possible cardinalities zero and one, without introducing a second
copy of either solution.

Source: proved here from the true-diameter and full spectrum identities. -/
theorem mirror_mem {n : ℕ} {D : Multiset ℕ} {P : Finset ℤ} (m : P ∈ reconstruct n D) :
    mirror (peak D : ℤ) P ∈ reconstruct n D := by
  obtain ⟨norm,size,data⟩ := (mem_reconstruct ..).mp m
  let W : ℤ := peak D
  have c : (mirror W P).card = P.card := by
    unfold mirror; apply card_image_of_injective; intro a b h; change W-a = W-b at h; omega
  apply (mem_reconstruct ..).mpr; refine ⟨?_,c.trans size,(distances_mirror W P).trans data⟩
  by_cases ne : P.Nonempty
  · have mx : W = P.max' ne := by dsimp [W]; rw [← data]; exact peak_eq_max norm ne
    refine ⟨fun _ => mem_image.mpr ⟨W,mx ▸ max'_mem P ne,sub_self _⟩,?_⟩
    intro y mem; obtain ⟨x,h,rfl⟩ := mem_image.mp mem; have := le_max' P x h; omega
  · obtain rfl := not_nonempty_iff_eq_empty.mp ne; simp [mirror,Normalized]

/-- **One representative per reflection orbit, not one per spectrum.** Keep the member
whose increasing coordinate list is lexicographically no greater than its reflection's.
Symmetric sets are kept once.

Source: optional orientation convention defined here. -/
def representatives (n : ℕ) (D : Multiset ℕ) :=
  (reconstruct n D).filter (fun P => P.sort ≤ (mirror (peak D) P).sort)

/-- **Each mirror orbit contributes exactly one set to the reduced output.** This
does not collapse two solutions unless their coordinates agree directly or after the
specified reflection.

Source: orbit certification proved here using the involutivity of integer reflection. -/
theorem unique_representative {n : ℕ} {D : Multiset ℕ} {P : Finset ℤ} (m : P ∈ reconstruct n D) :
    ∃! Q, Q ∈ representatives n D ∧ (Q = P ∨ Q = mirror (peak D) P) := by
  let W : ℤ := peak D; let R := mirror W P
  have invol : mirror W R = P := mirror_twice ..
  have ordered {A B : Finset ℤ} (le : A.sort ≤ B.sort) (ge : B.sort ≤ A.sort) : A = B := by
    have eq := congrArg List.toFinset (le_antisymm le ge); simpa using eq
  by_cases keep : P.sort ≤ R.sort
  · refine ⟨P,⟨mem_filter.mpr ⟨m,keep⟩,.inl rfl⟩,?_⟩
    rintro Q ⟨valid,rfl|rfl⟩; · rfl
    have le : R.sort ≤ (mirror W R).sort := (mem_filter.mp valid).2
    rw [invol] at le; exact ordered le keep
  · have rev : R.sort ≤ P.sort := le_of_not_ge keep
    refine ⟨R,⟨mem_filter.mpr ⟨mirror_mem m,by
        change R.sort ≤ (mirror W R).sort; rw [invol]; exact rev⟩,
      .inr rfl⟩,?_⟩
    rintro Q ⟨valid,rfl|rfl⟩
    · exact (keep (mem_filter.mp valid).2).elim
    · rfl


/-- **Translation-normalized output describes all unnormalized realizations.** A given
integer set has the prescribed size and exact distance multiset if and only if it is an
actual translate of one of the enumerated sets. This covers the empty set as well; no
bounded interval for the original (untranslated) coordinates is assumed.

Source: coordinate recovery from the normalized turnpike theorem, proved here. -/
theorem translates_iff (n : ℕ) (D : Multiset ℕ) (P : Finset ℤ) :
    (P.card = n ∧ distances P = D) ↔ ∃ Q ∈ reconstruct n D, ∃ a : ℤ, P = shift a Q := by
  constructor
  · rintro ⟨size,data⟩; obtain ⟨norm,card,spec⟩ := normalize_spec P
    refine ⟨normalize P,(mem_reconstruct ..).mpr ⟨norm,card.trans size,spec.trans data⟩,?_⟩
    by_cases ne : P.Nonempty
    · refine ⟨P.min' ne,?_⟩; rw [normalize,dite_eq_left ne]
      change P = (P.image fun x => -P.min' ne + x).image (fun x => P.min' ne + x)
      simp only [Finset.image_image,Function.comp_def,add_neg_cancel_left,Finset.image_id']
    · obtain rfl := not_nonempty_iff_eq_empty.mp ne
      refine ⟨0, ?_⟩; simp [normalize,shift,Finset.vadd_finset_def]
  · rintro ⟨Q,m,a,rfl⟩; obtain ⟨_,size,data⟩ := (mem_reconstruct ..).mp m
    have card : (shift a Q).card = Q.card := by
      unfold shift; exact card_image_of_injective _ (fun _ _ h => add_left_cancel h)
    exact ⟨card.trans size,(distances_shift a Q).trans data⟩

end Cslib.Algorithms.Lean.Turnpike
