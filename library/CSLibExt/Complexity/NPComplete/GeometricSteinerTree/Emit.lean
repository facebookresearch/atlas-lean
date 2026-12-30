/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Coordinates
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-! # Emitting finite sets of lattice points in polynomial time -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open GeometricTravelingSalesman (point toInt)
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

/-- A code of an integer point, each coordinate a difference of two natural numbers. -/
abbrev Code := (ℕ × ℕ) × ℕ × ℕ

/-- The set of points coded by the entries of `l`. -/
def pts (l : List Code) := (l.map point).toFinset

variable {α : Type} [BitstringEncoding α]

/-- Some `PolyRaw` map sends each `a` to a list of codes of exactly the points of `s a`. -/
def Emits (s : α → Finset Pt) : Prop :=
  ∃ f : α → List Code, PolyRaw f ∧ ∀ a, pts (f a) = s a

private def includePoint (p : List Code × Code) : List Code :=
  if p.1.all (fun a => decide (point a ≠ point p.2)) then p.2 :: p.1 else p.1

private theorem rawPointNe : PolyRaw (fun p : Code × Code => decide (point p.1 ≠ point p.2)) := by
  open PolyRaw in
    have xx : PolyRaw (fun p : Code × Code => p.1.1.1 + p.2.1.2) :=
      ((fst.comp fst).comp fst).natAdd ((snd.comp fst).comp snd)
    have xy : PolyRaw (fun p : Code × Code => p.2.1.1 + p.1.1.2) :=
      ((snd.comp fst).comp fst).natAdd ((fst.comp fst).comp snd)
    have yx : PolyRaw (fun p : Code × Code => p.1.2.1 + p.2.2.2) :=
      ((fst.comp snd).comp fst).natAdd ((snd.comp snd).comp snd)
    have yy : PolyRaw (fun p : Code × Code => p.2.2.1 + p.1.2.2) :=
      ((snd.comp snd).comp fst).natAdd ((fst.comp snd).comp snd)
    refine (not_comp (decide_and (decide_eq xx xy) (decide_eq yx yy))).congr ?_
    intro p
    rw [← decide_not, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, ne_eq, point, toInt, Prod.mk.injEq]
    omega

open PolyRaw in
private theorem rawInclude : PolyRaw includePoint := by
  apply PolyRaw.ite _ (snd.cons fst) fst
  apply all_comp fst
  exact (snd.pair (fst.comp snd)).comp rawPointNe

private theorem length_include (l s : List Code) :
    (bitEncode (l.foldl (fun acc a => includePoint (acc,a)) s)).length ≤
      (bitEncode s).length + (bitEncode l).length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
    apply (ih _).trans
    simp only [includePoint]
    split
    · rw [PolyRaw.encode_cons, List.length_append, length_delimit]; omega
    · omega

private theorem count_include (l s : List Code) (hs : (s.map point).Nodup) :
    (l.foldl (fun acc a => includePoint (acc,a)) s).length = (pts l ∪ pts s).card := by
  induction l generalizing s with
  | nil => simpa [pts] using (List.toFinset_card_of_nodup hs).symm
  | cons a l ih =>
    rw [List.foldl_cons]
    have htest : (s.all fun b => decide (point b ≠ point a)) = true ↔ point a ∉ pts s := by
      simp [pts]
    have hinc : includePoint (s,a) = if point a ∉ pts s then a::s else s := by
      simp only [includePoint, htest]
    rw [hinc]
    split
    next h =>
      rw [ih (a::s) (by simpa [pts] using And.intro h hs)]
      simp [pts, Finset.union_insert]
    next h =>
      rw [ih _ hs]
      have hm : point a ∈ pts l ∪ pts s := Finset.mem_union_right _ (not_not.mp h)
      rw [show pts (a::l) = insert (point a) (pts l) by simp [pts], Finset.insert_union,
        Finset.insert_eq_of_mem hm]

/-- The number of distinct points coded by a list is a `PolyRaw` function of the list. -/
theorem rawCard : PolyRaw (fun l : List Code => (pts l).card) := by
  have hf := PolyRaw.foldl rawInclude Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (length_include l c).trans (by omega))
  refine (((PolyRaw.nil.pair PolyRaw.id).comp hf).comp PolyRaw.length).congr ?_
  intro l
  simpa [pts] using count_include l [] (by simp)

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
