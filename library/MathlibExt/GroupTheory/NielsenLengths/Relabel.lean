/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Alignments

/-!
# Checking signed changes of basis on lists of letters

To check that a composite takes each basis element to a single letter,
accumulate its five images as lists. Only reduce the final images. The
test implies the same double coset identity as a direct calculation with
automorphisms.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths

/-- Reversing a word and negating the multiplier in each move evaluates
to the inverse automorphism. -/
theorem Alignments.evaluate_backwards (u : Odd.Word) :
    evaluate (backwards u) = (evaluate u)⁻¹ := by
  induction u with
  | nil => simp [backwards, evaluate]
  | cons a u ih =>
    simp only [evaluate, backwards, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.map_cons, mul_inv_rev,
      move_inv] at ih ⊢
    rw [ih]

namespace Relabel

/-- A list of signed letters for the image of each generator. -/
abbrev Image := Fin 5 → List (Fin 5 × Bool)

/-- Look up a signed letter, reversing and negating the image for negative signs. -/
def oriented (q : Image) (x : Fin 5 × Bool) :=
  if x.2 then q x.1 else FreeGroup.invRev (q x.1)

/-- Update the images by right multiplication by one Nielsen move. -/
def update (q : Image) (a : (Fin 5 × Bool) × (Fin 5 × Bool)) (i : Fin 5) :=
  if i = a.1.1 ∧ a.1.1 ≠ a.2.1 then
    if a.1.2 then q i ++ oriented q a.2
    else FreeGroup.invRev (oriented q a.2) ++ q i
  else q i

/-- Accumulate the images by right multiplication along a word. -/
def images (q : Image) (w : Odd.Word) := w.foldl update q

/-- Check injectivity on labels and singleton reduced images for the composite
of the first word followed by the relabeling and then the second word. -/
def fast (w v : Odd.Word) (p : Fin 5 → Fin 5 × Bool) :=
  let q := images (fun i => [(i, true)]) v
  let r := images (fun i => oriented q (p i)) w
  let all : List (Fin 5) := [0,1,2,3,4]
  decide (all.map fun i => (p i).1).Nodup &&
    all.all fun i => decide ((FreeGroup.reduce (r i)).length = 1)

/-- Verify the packed basis change by computing the five final reduced images.
A zero witness tests literal word equality. -/
def verify (w : Odd.Word) (n h : ℕ) : Bool :=
  if h = 0 then decide (w = Odd.decode 4 n) else
    let p := fun i : Fin 5 => Odd.signedDigit (h / 10 ^ i.val)
    let u := if h / 100000 % 2 = 1 then Alignments.backwards w else w
    let v := Odd.decode 4 n
    let v' := if h / 200000 % 2 = 1 then v else Alignments.backwards v
    fast u v' p

private def Shows (q : Image) (f : FreeGroup (Fin 5) →* FreeGroup (Fin 5)) :=
  ∀ i, FreeGroup.mk (q i) = f (FreeGroup.of i)

private theorem signed {q : Image} {f : FreeGroup (Fin 5) →* FreeGroup (Fin 5)}
    (hq : Shows q f) (x : Fin 5 × Bool) :
    FreeGroup.mk (oriented q x) = f (letter x) := by
  unfold oriented letter
  split <;> simp [← FreeGroup.inv_mk, hq _]

private theorem update_shows {q : Image} {f : FreeGroup (Fin 5) →* FreeGroup (Fin 5)}
    (hq : Shows q f) (x y : Fin 5 × Bool) :
    Shows (update q (x,y)) (f.comp (move x y).toMonoidHom) := by
  intro i
  change FreeGroup.mk _ = f (change x y (FreeGroup.of i))
  simp only [change, FreeGroup.lift_apply_of, update]
  split_ifs <;>
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hq _, signed hq, map_mul, map_inv]

private theorem images_shows {q : Image} {f : FreeGroup (Fin 5) →* FreeGroup (Fin 5)}
    (hq : Shows q f) (w : Odd.Word) :
    Shows (images q w) (f.comp (evaluate w).toMonoidHom) := by
  induction w generalizing q f with
  | nil =>
    intro i
    exact hq i
  | cons a w ih =>
    exact ih (update_shows hq a.1 a.2)

private theorem fast_matches (w v : Odd.Word) (p : Fin 5 → Fin 5 × Bool)
    (h : fast w v p = true) : Double (evaluate w) (evaluate v)⁻¹ := by
  let all : List (Fin 5) := [0,1,2,3,4]
  have mem : ∀ i, i ∈ all := by decide +kernel
  simp only [fast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply double_of_matches p
  · exact fun i j hij => (List.inj_on_of_nodup_map h.1) (mem i) (mem j) hij
  intro i
  rw [inv_inv]
  let q := images (fun i => [(i, true)]) v
  have eq : Shows q (evaluate v).toMonoidHom :=
    images_shows (f := MonoidHom.id _) (fun _ => rfl) v
  have mid : Shows (fun i => oriented q (p i)) ((evaluate v).toMonoidHom.comp (renamed p)) := by
    intro j
    rw [signed eq, MonoidHom.comp_apply, renamed, FreeGroup.lift_apply_of]
  have hw := images_shows mid w i
  change _ = evaluate v (renamed p (evaluate w (FreeGroup.of i))) at hw
  rw [← hw, FreeGroup.toWord_mk]
  exact h.2 i (mem i)

/-- A successful image check preserves the cost of the source word for
any cost invariant under inversion and signed basis changes on both sides. -/
theorem verify_eq (D : Cost) (inv : Odd.Invariant D) (w : Odd.Word) (n h : ℕ)
    (ok : verify w n h = true) : cost D w = cost D (Odd.decode 4 n) := by
  unfold verify at ok
  split at ok
  · rw [of_decide_eq_true ok]
  · have eq := inv.2 _ _ (fast_matches _ _ _ ok)
    unfold cost
    split_ifs at eq <;> simp only [Alignments.evaluate_backwards, inv.1] at eq <;> exact eq

end Relabel

end MathlibExt.NielsenLengths
