/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import MathlibExt.GroupTheory.BraidGroupShared
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Data.Set.Finite.List
import MathlibExt.Computability.FiniteReachability
import MathlibExt.GroupTheory.BraidMonoid

/-!
# The conjugacy problem for braid groups (Kourovka Notebook Problem 1.11)

This file proves that the conjugacy problem in the braid group `Bₙ` is solvable. The problem asks
for `n > 4`; the proof works for every `n`.

`Bₙ` is `BraidGroup n` of `BraidGroupShared`, the Artin group of type `A_{n-1}`, i.e. Artin's
presentation on `σ₁, …, σₙ₋₁`. Solvability of the conjugacy problem is `ComputablePred` on pairs of
braid words `List (Fin (n - 1) × Bool)`, the encoding used for word problems elsewhere in the
library (`WordProblemSolvable`).

## Proof outline

* Let `T` be the full twist, a central positive braid. The product of `T` with any letter `σᵢ` or
  `σᵢ⁻¹` is a positive braid. So a primitive recursive function sends a pair `(u, v)` of braid words
  to positive words for the braids `T x` and `T y`, where `x = T ^ N u` and `y = T ^ N v` and where
  `N` is the sum of the lengths of `u` and `v`. The braids `u` and `v` are conjugate if and only if
  `x` and `y` are.
* By `CoxeterMatrix.ArtinMonoid.isConj_toArtinGroup_A_iff`, the positive braids `x` and `y` are
  conjugate if and only if cyclic shifts of positive braids lead from `T x` to `T y`. In terms of
  words, this holds if and only if the word for `T y` can be reached from the word for `T x` by two
  kinds of moves: moving the first letter to the end, and applying a braid relation to the first two
  or three letters.
* These moves keep the length of a word, so only finitely many words can be reached from a given
  one. Hence reachability is computable (`MetaMathlibExt.ComputablePred.reflTransGen`).

The statement asks only for computability, so the proof does not look for an efficient algorithm.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.11 (E. Artin;
M. D. Greendlinger) (not read; unverified). UnsolvedMath record UM-00700009 (`KOU-1.11`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11Wanted

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

/-- The braid word `w` (a list of letters `(i, b)`: `σᵢ` if `b`, `σᵢ⁻¹` otherwise) as an element
of `Bₙ`. -/
def braidOfWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) : BraidGroup n :=
  FreeGroup.lift (CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A (n - 1))) (FreeGroup.mk w)

/-- Kourovka 1.11 (E. Artin): for every `n > 4` the conjugacy problem in `Bₙ` is solvable: the
predicate "the braid words `u` and `v` represent conjugate elements of `Bₙ`" is computable. -/
def braidConjugacyProblemSolvable : Prop :=
  ∀ n : ℕ, 4 < n → ComputablePred fun uv : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
    IsConj (braidOfWord n uv.1) (braidOfWord n uv.2)

end MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11Wanted

end

namespace MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11Wanted

open Relation CoxeterMatrix CoxeterMatrix.ArtinMonoid

variable {m : ℕ}

local notation "ι" => toArtinGroup (CoxeterMatrix.A _)

/-! ### Moves on positive words -/

-- The positive braid that a word represents.
private def val (w : List (Fin m)) : (CoxeterMatrix.A m).ArtinMonoid :=
  (w.map (of (CoxeterMatrix.A m))).prod

private lemma val_cons (i : Fin m) (w : List (Fin m)) : val (i :: w) = of _ i * val w := by
  simp [val]

private lemma val_append (v w : List (Fin m)) : val (v ++ w) = val v * val w := by simp [val]

-- Exchange the first two letters if they commute.
private def swapHead : List (Fin m) → List (Fin m)
  | i :: j :: w => if (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i then j :: i :: w else i :: j :: w
  | w => w

-- Apply the braid relation of length `3` to the first three letters if possible.
private def braidHead : List (Fin m) → List (Fin m)
  | i :: j :: k :: w =>
    if ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧ k = i then j :: i :: j :: w else i :: j :: k :: w
  | w => w

-- Move the first letter to the end, or apply a braid relation at the front.
private def moves (w : List (Fin m)) : List (List (Fin m)) :=
  [w.tail ++ w.take 1, swapHead w, braidHead w]

private abbrev Reach : List (Fin m) → List (Fin m) → Prop :=
  ReflTransGen fun v w => w ∈ moves v

private lemma mem_moves {v w : List (Fin m)} :
    w ∈ moves v ↔ w = v.tail ++ v.take 1 ∨ w = swapHead v ∨ w = braidHead v := by
  simp [moves]

private lemma val_swapHead (w : List (Fin m)) : val (swapHead w) = val w := by
  match w with
  | [] | [_] => rfl
  | i :: j :: w =>
    rw [swapHead]
    split_ifs with h
    · simp only [val_cons, ← mul_assoc, (commute_of_of_A h).eq]
    · rfl

private lemma val_braidHead (w : List (Fin m)) : val (braidHead w) = val w := by
  match w with
  | [] | [_] | [_, _] => rfl
  | i :: j :: k :: w =>
    rw [braidHead]
    split_ifs with h
    · obtain ⟨h, rfl⟩ := h
      simp only [val_cons, ← mul_assoc, of_mul_of_mul_of_A h]
    · rfl

private lemma Reach.length_eq {v w : List (Fin m)} (h : Reach v w) : w.length = v.length := by
  have hval : ∀ {p q : List (Fin m)}, val p = val q → p.length = q.length := fun h => by
    simpa [val] using congrArg length h
  induction h with
  | refl => rfl
  | @tail u _ _ h ih =>
    rw [← ih]
    obtain rfl | rfl | rfl := mem_moves.1 h
    · cases u <;> simp
    · exact hval (val_swapHead u)
    · exact hval (val_braidHead u)

private lemma reach_append_comm (v w : List (Fin m)) : Reach (v ++ w) (w ++ v) := by
  induction v generalizing w with
  | nil => rw [List.nil_append, List.append_nil]
  | cons a v ih =>
    refine .head (mem_moves.2 (.inl rfl)) ?_
    simpa using ih (w ++ [a])

private lemma swapHead_swapHead (w : List (Fin m)) : swapHead (swapHead w) = w := by
  match w with
  | [] | [_] => rfl
  | i :: j :: w =>
    by_cases h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i
    · rw [swapHead, ite_eq_left h, swapHead, ite_eq_left (Or.symm h)]
    · rw [swapHead, ite_eq_right h, swapHead, ite_eq_right h]

private lemma braidHead_braidHead (w : List (Fin m)) : braidHead (braidHead w) = w := by
  match w with
  | [] | [_] | [_, _] => rfl
  | i :: j :: k :: w =>
    by_cases h : ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧ k = i
    · rw [braidHead, ite_eq_left h, braidHead, ite_eq_left ⟨Or.symm h.1, rfl⟩, h.2]
    · rw [braidHead, ite_eq_right h, braidHead, ite_eq_right h]

private lemma Reach.symm {v w : List (Fin m)} (h : Reach v w) : Reach w v := by
  induction h with
  | refl => exact .refl
  | @tail u _ _ h ih =>
    refine .trans ?_ ih
    obtain rfl | rfl | rfl := mem_moves.1 h
    · cases u with
      | nil => exact .refl
      | cons a u => exact reach_append_comm u [a]
    · exact .single (mem_moves.2 (.inr (.inl (swapHead_swapHead u).symm)))
    · exact .single (mem_moves.2 (.inr (.inr (braidHead_braidHead u).symm)))

-- The congruence of the words whose extensions by any word can be reached from each other.
private def reachCon (m : ℕ) : Con (FreeMonoid (Fin m)) where
  r v w := ∀ u, Reach (v.toList ++ u) (w.toList ++ u)
  iseqv := ⟨fun _ _ => .refl, fun h u => (h u).symm, fun h h' u => (h u).trans (h' u)⟩
  mul' {v v' w w'} h h' u := by
    -- rotate the word to apply `h'` at the front, then rotate it back
    have h₁ := (h (w.toList ++ u)).trans (reach_append_comm _ _)
    have h₂ := (h' (u ++ v'.toList)).trans (.trans (by rw [List.append_assoc])
      (reach_append_comm (w'.toList ++ u) v'.toList))
    rw [List.append_assoc] at h₁
    simpa only [FreeMonoid.toList_mul, List.append_assoc] using h₁.trans h₂

-- Words for the same positive braid can be reached from each other.
private lemma reach_of_val_eq {v w : List (Fin m)} (h : val v = val w) : Reach v w := by
  rw [val, val, prod_map_of, prod_map_of, PresentedMonoid.mk_eq_mk_iff] at h
  have key : conGen (CoxeterMatrix.A m).artinMonoidRel ≤ reachCon m := by
    refine Con.conGen_le.2 ?_
    rintro _ _ ⟨i, j, hij, -, rfl, rfl⟩ u
    have hA : CoxeterMatrix.A m i j = if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 :=
      ite_eq_right hij
    rw [hA]
    split_ifs with h
    · refine .single (mem_moves.2 (.inr (.inr ?_)))
      change j :: i :: j :: u = braidHead (i :: j :: i :: u)
      rw [braidHead, ite_eq_left ⟨Or.symm h, rfl⟩]
    · refine .single (mem_moves.2 (.inr (.inl ?_)))
      change j :: i :: u = swapHead (i :: j :: u)
      rw [swapHead, ite_eq_left (by omega)]
  simpa using key h []

-- Reachability of words is equivalence of the positive braids up to cyclic shifts.
private lemma reach_iff_eqvGen {v w : List (Fin m)} : Reach v w ↔
    EqvGen (fun a b => ∃ c d, a = c * d ∧ b = d * c) (val v) (val w) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail u _ _ h ih =>
      refine ih.trans _ _ _ ?_
      obtain rfl | rfl | rfl := mem_moves.1 h
      · refine .rel _ _ ⟨val (u.take 1), val u.tail, ?_, val_append _ _⟩
        rw [← val_append]
        cases u <;> rfl
      · rw [val_swapHead]; exact .refl _
      · rw [val_braidHead]; exact .refl _
  · suffices H : ∀ x y : (CoxeterMatrix.A m).ArtinMonoid,
        EqvGen (fun a b => ∃ c d, a = c * d ∧ b = d * c) x y →
        ∀ v w, val v = x → val w = y → Reach v w from fun h => H _ _ h _ _ rfl rfl
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨c, d, rfl, rfl⟩ := h
      intro v w hv hw
      obtain ⟨c, rfl⟩ := exists_prod_map_of_eq c
      obtain ⟨d, rfl⟩ := exists_prod_map_of_eq d
      exact ((reach_of_val_eq (hv.trans (val_append c d).symm)).trans (reach_append_comm c d)).trans
        (reach_of_val_eq ((val_append d c).trans hw.symm))
    | refl x => exact fun v w hv hw => reach_of_val_eq (hv.trans hw.symm)
    | symm x y _ ih => exact fun v w hv hw => (ih w v hw hv).symm
    | trans x y z _ _ ih ih' =>
      intro v w hv hw
      obtain ⟨u, hu⟩ := exists_prod_map_of_eq y
      exact (ih v u hv hu).trans (ih' u w hu hw)

/-! ### Reachability is computable -/

private lemma primrec_moves : Primrec (moves (m := m)) := by
  -- the moves at the front depend only on the first letters, i.e. on elements of a finite type
  have hget (k : ℕ) : Primrec fun w : List (Fin m) => w[k]? :=
    Primrec.list_getElem?.comp Primrec.id (Primrec.const k)
  have hdrop (k : ℕ) : Primrec fun w : List (Fin m) => w.drop k :=
    Primrec.list_drop.comp (Primrec.const k) Primrec.id
  have h₁ : Primrec fun w : List (Fin m) => w.tail ++ w.take 1 :=
    Primrec.list_append.comp Primrec.list_tail
      (Primrec.list_take.comp (Primrec.const 1) Primrec.id)
  have h₂ : Primrec (swapHead (m := m)) := by
    let t (p : Option (Fin m) × Option (Fin m)) : List (Fin m) :=
      swapHead (p.1.toList ++ p.2.toList)
    refine (Primrec.list_append.comp ((Primrec.dom_finite t).comp ((hget 0).pair (hget 1)))
      (hdrop 2)).of_eq fun w => ?_
    match w with
    | [] | [_] => rfl
    | i :: j :: w =>
      change swapHead [i, j] ++ w = swapHead (i :: j :: w)
      rw [swapHead, swapHead]
      split_ifs <;> rfl
  have h₃ : Primrec (braidHead (m := m)) := by
    let t (p : Option (Fin m) × Option (Fin m) × Option (Fin m)) : List (Fin m) :=
      braidHead (p.1.toList ++ (p.2.1.toList ++ p.2.2.toList))
    refine (Primrec.list_append.comp ((Primrec.dom_finite t).comp
      ((hget 0).pair ((hget 1).pair (hget 2)))) (hdrop 3)).of_eq fun w => ?_
    match w with
    | [] | [_] | [_, _] => rfl
    | i :: j :: k :: w =>
      change braidHead [i, j, k] ++ w = braidHead (i :: j :: k :: w)
      rw [braidHead, braidHead]
      split_ifs <;> rfl
  exact Primrec.list_cons.comp h₁ (Primrec.list_cons.comp h₂ (Primrec.list_cons.comp h₃
    (Primrec.const [])))

private lemma computablePred_reach :
    ComputablePred fun p : List (Fin m) × List (Fin m) => Reach p.1 p.2 :=
  MetaMathlibExt.ComputablePred.reflTransGen primrec_moves fun v =>
    (List.finite_length_eq (Fin m) v.length).subset fun _ h => Reach.length_eq h

/-! ### From braid words to positive words -/

-- The braid that a word in the generators and their inverses represents.
private def ev (w : List (Fin m × Bool)) : (CoxeterMatrix.A m).ArtinGroup :=
  FreeGroup.lift (ArtinGroup.of (CoxeterMatrix.A m)) (FreeGroup.mk w)

private lemma ev_cons (a : Fin m × Bool) (w : List (Fin m × Bool)) :
    ev (a :: w) = ev [a] * ev w := by
  rw [ev, ev, ev, ← map_mul, FreeGroup.mul_mk, List.singleton_append]

-- The product of a letter and the full twist is positive.
private lemma exists_val_eq (a : Fin m × Bool) :
    ∃ c : List (Fin m), ι (val c) = ι (fullTwist m) * ev [a] := by
  obtain ⟨i, b⟩ := a
  cases b with
  | true =>
    obtain ⟨c, hc⟩ := exists_prod_map_of_eq (fullTwist m * of _ i)
    exact ⟨c, by rw [val, hc, map_mul]; simp [ev]⟩
  | false =>
    obtain ⟨d, hd⟩ := of_dvd_fullTwist i
    obtain ⟨c, rfl⟩ := exists_prod_map_of_eq d
    refine ⟨c, ?_⟩
    have h : ev [(i, false)] = (ι (of _ i))⁻¹ := by simp [ev]
    rw [h, (commute_toArtinGroup_fullTwist _).eq, hd, map_mul, inv_mul_cancel_left, val]

-- A primitive recursive reduction of conjugacy to reachability.
private lemma exists_primrec_isConj_iff_reach (m : ℕ) :
    ∃ f : List (Fin m × Bool) × List (Fin m × Bool) → List (Fin m) × List (Fin m), Primrec f ∧
      ∀ p, IsConj (ev p.1) (ev p.2) ↔ Reach (f p).1 (f p).2 := by
  obtain ⟨z, hz⟩ : ∃ z, val z = fullTwist m := exists_prod_map_of_eq _
  choose c hc using exists_val_eq (m := m)
  -- `x v u` is a word for `u` times the power of the full twist with exponent `|v| + |u|`
  let x (v u : List (Fin m × Bool)) : List (Fin m) := v.flatMap (fun _ => z) ++ u.flatMap c
  have hx (v u) : ι (val (x v u)) = ι (fullTwist m) ^ (v.length + u.length) * ev u := by
    have h₁ : val (v.flatMap fun _ => z) = fullTwist m ^ v.length := by
      induction v with
      | nil => simp [val]
      | cons a v ih => rw [List.flatMap_cons, val_append, ih, hz, List.length_cons, pow_succ']
    have h₂ : ι (val (u.flatMap c)) = ι (fullTwist m) ^ u.length * ev u := by
      induction u with
      | nil => simp [val, ev, ← FreeGroup.one_eq_mk]
      | cons a u ih =>
        rw [List.flatMap_cons, val_append, map_mul, ih, hc, ev_cons a u, List.length_cons,
          pow_succ', mul_assoc, mul_assoc, ← mul_assoc (ev [a]),
          ← ((commute_toArtinGroup_fullTwist (ev [a])).pow_left _).eq, mul_assoc]
    rw [val_append, map_mul, h₁, h₂, map_pow, pow_add, mul_assoc]
  refine ⟨fun p => (z ++ x p.2 p.1, z ++ x p.1 p.2), ?_, fun p => ?_⟩
  · have h (d : Fin m × Bool → List (Fin m)) :
        Primrec fun w : List (Fin m × Bool) => w.flatMap d :=
      Primrec.list_flatMap Primrec.id ((Primrec.dom_finite d).comp₂ Primrec₂.right)
    have h' : Primrec₂ fun v u : List (Fin m × Bool) => z ++ x v u :=
      Primrec.list_append.comp (Primrec.const z)
        (Primrec.list_append.comp ((h _).comp Primrec.fst) ((h c).comp Primrec.snd))
    exact (h'.comp Primrec.snd Primrec.fst).pair (h'.comp Primrec.fst Primrec.snd)
  · have hz' (w : List (Fin m)) : val (z ++ w) = fullTwist m * val w := by rw [val_append, hz]
    change _ ↔ Reach (z ++ x p.2 p.1) (z ++ x p.1 p.2)
    rw [reach_iff_eqvGen, hz', hz', ← isConj_toArtinGroup_A_iff, hx, hx, add_comm p.1.length,
      isConj_fullTwist_pow_mul_iff]

/-- **The conjugacy problem is solvable in every braid group.** For every natural number `n`, it is
computable whether two words in the generators `σ₁, …, σₙ₋₁` of the braid group `Bₙ` and their
inverses represent conjugate elements of `Bₙ`. -/
public theorem computablePred_isConj_braidOfWord (n : ℕ) :
    ComputablePred fun uv : List (Fin (n - 1) × Bool) × List (Fin (n - 1) × Bool) =>
      IsConj (braidOfWord n uv.1) (braidOfWord n uv.2) := by
  obtain ⟨f, hf, h⟩ := exists_primrec_isConj_iff_reach (n - 1)
  exact ComputablePred.computable_of_manyOneReducible
    (q := fun p : List (Fin (n - 1)) × List (Fin (n - 1)) => Reach p.1 p.2)
    ⟨f, hf.to_comp, h⟩ computablePred_reach

/--
Resolved true: the Kourovka Archive records the affirmative solution of Makanin (1968) and Garside
(1969), whose algorithm decides conjugacy in `Bₙ` for every `n`. Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.11 (E. Artin; M. D. Greendlinger);
resolution: F. A. Garside, The braid group and other groups, Quart. J. Math. Oxford Ser. (2) 20
(1969), 235-254; G. S. Makanin, The conjugacy problem in the braid group, Soviet Math. Dokl. 9
(1968), 1156-1157, Garside's solution of the conjugacy problem; Kourovka Archive, Problem 1.11,
https://doi.org/10.1093/qmath/20.1.235.
-/
public theorem braidConjugacyProblemSolvable_holds : braidConjugacyProblemSolvable :=
  fun n _ => computablePred_isConj_braidOfWord n

end MathlibExt.GroupTheory.BraidConjugacyProblemKourovka1Problem11Wanted
