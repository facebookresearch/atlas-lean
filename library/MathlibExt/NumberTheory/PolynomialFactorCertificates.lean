/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace MetaMathlibExt.PolynomialFactorCertificates
open Polynomial

-- Compute with constant-term-first lists, not in the polynomial ring.
@[expose] public def add {A : Type*} [Semiring A] : List A → List A → List A
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::r => (a+b)::add l r
@[expose] public def prod {A : Type*} [Semiring A] [DecidableEq A] : List A → List A → List A
  | [],_ => []
  | a::l,r => add (r.map (a*·)) (if l=[] then [] else 0::prod l r)
private lemma pAdd {A : Type*} [CommRing A] (l r : List A) :
    ofCoeffList (add l r) = ofCoeffList l + ofCoeffList r := by
  induction l generalizing r with
  | nil => simp [add]
  | cons a l ih => cases r <;> simp [add, ofCoeffList_cons, ih]; ring
private lemma pProd {A : Type*} [CommRing A] [DecidableEq A] (l r : List A) :
    ofCoeffList (prod l r) = ofCoeffList l * ofCoeffList r := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    rw [prod, pAdd, ofCoeffList_map_mul, ofCoeffList_cons]
    by_cases h : l = [] <;> simp [h, ih, add_mul, mul_assoc]

@[expose]
public def compose {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) := l.foldr prod [1]
private lemma productProof {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) :
    ofCoeffList (compose l) = (l.map ofCoeffList).prod := by
  induction l with
  | nil => simp [compose, ofCoeffList_cons]
  | cons a l ih => change ofCoeffList (prod a (compose l)) = _; rw [pProd, ih]; rfl

@[expose] public def evalL {A : Type*} [CommRing A] (x : A) : List A → A
  | [] => 0
  | a::l => a+x*evalL x l
private lemma ev {A : Type*} [CommRing A] (x : A) (l : List A) :
    (ofCoeffList l).eval x = evalL x l := by
  induction l <;> simp_all [ofCoeffList_cons, evalL]

-- Both tables encode a monic factor by its degree and up to four lower coefficients.
public abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ

@[expose] public def coefficients (p : ℕ) (f : Code) : List (ZMod p) := let (n,a,b,c,d):=f
  if n=1 then [a,1] else if n=2 then [a,b,1] else if n=3 then [a,b,c,1] else [a,b,c,d,1]

variable (p : ℕ) [Fact p.Prime]
public lemma mon (f : Code) : (ofCoeffList (coefficients p f)).Monic := by
  rcases f with ⟨n,a,b,c,d⟩; unfold coefficients; dsimp only
  split_ifs <;> simp only [ofCoeffList_cons, ofCoeffList_nil, map_one, mul_zero, add_zero,
    mul_one] <;> monicity!
public lemma deg (f : Code) (h : 1 ≤ f.1 ∧ f.1 ≤ 4) :
    (ofCoeffList (coefficients p f)).natDegree = f.1 := by
  rcases f with ⟨n,a,b,c,d⟩; dsimp only at h ⊢; obtain ⟨lo,hi⟩:=h
  interval_cases n <;> norm_num [coefficients, ofCoeffList_cons] <;> compute_degree!

@[expose] public def hasNoRoot (f : Code) := (List.finRange p).all fun j =>
  evalL (j.val : ZMod p) (coefficients p f) != 0
public lemma nor (f : Code) (h : hasNoRoot p f = true) (x : ZMod p) :
    ¬(ofCoeffList (coefficients p f)).IsRoot x := by
  have t:=List.all_eq_true.mp h ⟨x.val,ZMod.val_lt x⟩ (List.mem_finRange _)
  simp only [bne_iff_ne,ne_eq,ZMod.natCast_zmod_val] at t; rwa [Polynomial.IsRoot.def,ev]
public lemma irrSmall (f : Code) (bounds : 1 ≤ f.1 ∧ f.1 ≤ 3)
    (h : (if f.1 = 1 then true else hasNoRoot p f) = true) :
    Irreducible (ofCoeffList (coefficients p f)) := by
  have d := deg p f ⟨bounds.1, by omega⟩
  by_cases one : f.1 = 1
  · apply irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (mon p f).ne_zero, d, one]; rfl
  rw [ite_eq_right one] at h
  apply irreducible_of_degree_le_three_of_not_isRoot _ (nor p f h)
  rwa [d, Finset.mem_Icc]

@[expose] public def checkFactors (fs : List Code) (cs : List (ZMod p)) (ok : Code → Bool) :=
  decide (compose (fs.map (coefficients p)) = cs) && fs.all ok
public lemma checkFactors_sound (fs : List Code) (cs : List (ZMod p)) (ok : Code → Bool)
    {target : (ZMod p)[X]} (h : checkFactors p fs cs ok = true) (ht : ofCoeffList cs = target)
    (good : ∀ f, ok f = true → Irreducible (ofCoeffList (coefficients p f)))
    (bounds : ∀ f, ok f = true → 1 ≤ f.1 ∧ f.1 ≤ 4) :
    (fs.map (ofCoeffList ∘ coefficients p)).prod = target ∧ ∀ f ∈ fs,
      (ofCoeffList (coefficients p f)).Monic ∧ Irreducible (ofCoeffList (coefficients p f)) ∧
      (ofCoeffList (coefficients p f)).natDegree = f.1 := by
  simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  constructor
  · have v := congrArg ofCoeffList h.1; rwa [productProof, List.map_map, ht] at v
  · intro f hf; have v := h.2 f hf; exact ⟨mon p f, good f v, deg p f (bounds f v)⟩

@[expose] public def unpack (l : List (ZMod p)) : Code := (l.length-1,
  (l.getD 0 0).val,(if 1<l.length-1 then (l.getD 1 0).val else 0),
  (if 2<l.length-1 then (l.getD 2 0).val else 0),
  (if 3<l.length-1 then (l.getD 3 0).val else 0))
public lemma injOn (fs : List Code)
    (degree : ∀ f ∈ fs, (ofCoeffList (coefficients p f)).natDegree = f.1)
    (ok : ∀ f ∈ fs, unpack p (coefficients p f) = f) :
    Set.InjOn (ofCoeffList ∘ coefficients p) {f | f ∈ fs} := by
  intro f hf g hg e
  have ef := ok f hf; have eg := ok g hg
  have nd : (coefficients p f).length - 1 = (coefficients p g).length - 1 := by
    have h := congrArg Polynomial.natDegree e
    rw [Function.comp_apply, Function.comp_apply, degree f hf, degree g hg] at h
    exact (congrArg Prod.fst ef).trans (h.trans (congrArg Prod.fst eg).symm)
  have h (j : ℕ) : (coefficients p f).getD j 0 = (coefficients p g).getD j 0 := by
    simpa only [Function.comp_apply, coeff_ofCoeffList] using congrArg (·.coeff j) e
  rw [← ef, ← eg]; unfold unpack; rw [nd, h 0, h 1, h 2, h 3]

end MetaMathlibExt.PolynomialFactorCertificates
