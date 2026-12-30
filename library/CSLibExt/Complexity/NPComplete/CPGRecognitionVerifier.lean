/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CPGRecognitionCertificate
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Checking a CPG certificate in polynomial time

All quantifiers in the certificate test range over encoded lists. To test a universal
quantifier, emit a singleton for each failing entry and test whether the result has
length zero. List positions distinguish duplicate entries from the same entry visited
twice. No loop ranges over the binary values of the vertex count or the grid side.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate

open Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private noncomputable def truth (p : Prop) : Bool := @decide p (Classical.propDecidable p)

private def Test (P : α → Prop) : Prop := PolyRaw (fun x => truth (P x))

variable {P Q : α → Prop}

private theorem Test.congr (hp : Test P) (h : ∀ a, P a ↔ Q a) : Test Q := by
  rw [show Q = P from funext fun a => propext (h a).symm]
  exact hp

private theorem both (hp : Test P) (hq : Test Q) : Test (fun a => P a ∧ Q a) := by
  unfold Test at *
  refine (PolyRaw.boolOp (· && ·) hp hq).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp [truth]

private theorem either (hp : Test P) (hq : Test Q) : Test (fun a => P a ∨ Q a) := by
  unfold Test at *
  refine (PolyRaw.boolOp (· || ·) hp hq).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp [truth]

private theorem neg (hp : Test P) : Test (fun a => ¬P a) := by
  unfold Test at *
  refine (PolyRaw.boolOp (fun x _ => !x) hp hp).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp [truth]

private theorem implies (hp : Test P) (hq : Test Q) : Test (fun a => P a → Q a) :=
  (either (neg hp) hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem iffTest (hp : Test P) (hq : Test Q) : Test (fun a => P a ↔ Q a) :=
  (both (implies hp hq) (implies hq hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem eqNat {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) := by
  refine ((hf.pair hg).comp PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp [truth]

private theorem ltNat {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a < g a) := by
  refine ((hf.pair hg).comp PolyRaw.natLt).congr fun a => ?_
  rw [Bool.eq_iff_iff]; simp [truth]

private theorem eqPoint {f g : α → Point} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) :=
  (both (eqNat (hf.comp .fst) (hg.comp .fst))
    (eqNat (hf.comp .snd) (hg.comp .snd))).congr fun _ => Prod.ext_iff.symm

private theorem eqStep {f g : α → Point × Point} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => f a = g a) :=
  (both (eqPoint (hf.comp .fst) (hg.comp .fst))
    (eqPoint (hf.comp .snd) (hg.comp .snd))).congr fun _ => Prod.ext_iff.symm

private theorem every {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun z : α × β => p z.1 z.2) : Test fun a => ∀ x ∈ l a, p a x := by
  unfold Test at hp
  have hb := PolyRaw.listFlatMap (f := fun a x => if truth (p a x) then [] else [true])
    hl (hp.ite .nil (.const [true]))
  refine (eqNat (hb.comp .length) (.const 0)).congr fun a => ?_
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  constructor
  · intro h x hx
    by_contra hn
    have he := h x hx
    simp [truth, hn] at he
  · intro h x hx
    simp [truth, h x hx]

private theorem someEntry {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun z : α × β => p z.1 z.2) : Test fun a => ∃ x ∈ l a, p a x := by
  refine (neg (every (p := fun a x => ¬p a x) hl (neg hp))).congr fun a => ?_
  simp

private theorem member {f : α → Point} {l : α → List Point} (hf : PolyRaw f) (hl : PolyRaw l) :
    Test fun a => f a ∈ l a :=
  (someEntry (p := fun a b => f a = b) hl (eqPoint (PolyRaw.fst.comp hf) .snd)).congr
    fun _ => by simp

private theorem nodup {l : α → List Point} (hl : PolyRaw l) : Test fun a => (l a).Nodup := by
  have h : Test fun a => ∀ i ∈ (l a).zipIdx, ∀ j ∈ (l a).zipIdx, i.1 = j.1 → i.2 = j.2 := by
    apply every (hl.comp .zipIdx)
    apply every (PolyRaw.fst.comp (hl.comp .zipIdx))
    exact implies (eqPoint (PolyRaw.fst.comp (PolyRaw.snd.comp .fst)) (PolyRaw.snd.comp .fst))
      (eqNat (PolyRaw.fst.comp (PolyRaw.snd.comp .snd)) (PolyRaw.snd.comp .snd))
  refine h.congr fun a => ?_
  constructor
  · intro he
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    apply Fin.ext
    exact he ((l a)[i.val], i.val) (by simp [List.mem_zipIdx_iff_getElem?])
      ((l a)[j.val], j.val) (by simp [List.mem_zipIdx_iff_getElem?]) hij
  · intro hn i hi j hj he
    obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
    exact hn.getElem_inj_iff.mp (e₁.trans (he.trans e₂.symm))

private theorem testWellFormed : Test WellFormed := by
  unfold WellFormed
  apply both (nodup PolyRaw.snd)
  apply every PolyRaw.snd
  have x : PolyRaw fun p : CPGRecognitionInstance × Point => p.2.1 := PolyRaw.snd.comp .fst
  have y : PolyRaw fun p : CPGRecognitionInstance × Point => p.2.2 := PolyRaw.snd.comp .snd
  have n : PolyRaw fun p : CPGRecognitionInstance × Point => p.1.1 := PolyRaw.fst.comp .fst
  exact both (ltNat x n) (both (ltNat y n) (both (neg (eqNat x y))
    (neg (member (y.pair x) (PolyRaw.fst.comp .snd)))))

private theorem rawLabels : PolyRaw labels := by
  unfold labels
  exact PolyRaw.append
    (PolyRaw.listMap (f := fun (_ : List Point) (e : Point) => e.1) .id (PolyRaw.snd.comp .fst))
    (PolyRaw.listMap (f := fun (_ : List Point) (e : Point) => e.2) .id (PolyRaw.snd.comp .snd))

private theorem rawTail : PolyRaw (fun t : Trace => t.2.1 ++ [t.2.2]) :=
  PolyRaw.append (PolyRaw.snd.comp .fst) ((PolyRaw.snd.comp .snd).singleton)

private theorem rawPoints : PolyRaw points := PolyRaw.cons .fst rawTail

private theorem rawSteps : PolyRaw steps := (rawPoints.pair rawTail).comp .zip

private theorem testStep {f g : α → Point} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test (fun a => Step (f a) (g a)) := by
  have x := hf.comp .fst
  have y := hf.comp .snd
  have u := hg.comp .fst
  have v := hg.comp .snd
  exact either (both (eqNat x u) (either (eqNat (y.comp .succ) v) (eqNat (v.comp .succ) y)))
    (both (eqNat y v) (either (eqNat (x.comp .succ) u) (eqNat (u.comp .succ) x)))

private theorem testValid {n : α → ℕ} {t : α → Trace} (hn : PolyRaw n) (ht : PolyRaw t) :
    Test (fun a => Valid (n a) (t a)) := by
  unfold Valid
  refine both (nodup (ht.comp rawPoints)) (both ?_ ?_)
  · apply every (ht.comp rawPoints)
    exact both (ltNat (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hn))
      (ltNat (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hn))
  · apply every (ht.comp rawSteps)
    exact testStep (PolyRaw.snd.comp .fst) (PolyRaw.snd.comp .snd)

private theorem testSeparated {t u : α → Trace} (ht : PolyRaw t) (hu : PolyRaw u) :
    Test (fun a => Separated (t a) (u a)) := by
  unfold Separated
  apply both
  · apply every (ht.comp rawSteps)
    apply every (PolyRaw.fst.comp (hu.comp rawSteps))
    have swap : PolyRaw fun x : (α × (Point × Point)) × (Point × Point) => x.2.swap :=
      (PolyRaw.snd.comp .snd).pair (PolyRaw.snd.comp .fst)
    exact both (neg (eqStep (PolyRaw.fst.comp .snd) .snd))
      (neg (eqStep (PolyRaw.fst.comp .snd) swap))
  · apply every (ht.comp rawPoints)
    have h₁ : PolyRaw fun x : α × Point => t x.1 := PolyRaw.fst.comp ht
    have h₂ : PolyRaw fun x : α × Point => u x.1 := PolyRaw.fst.comp hu
    exact implies (member .snd (h₂.comp rawPoints))
      (either (eqPoint .snd (h₁.comp .fst)) (either (eqPoint .snd ((h₁.comp .snd).comp .snd))
        (either (eqPoint .snd (h₂.comp .fst)) (eqPoint .snd ((h₂.comp .snd).comp .snd)))))

private theorem testTouch {t u : α → Trace} (ht : PolyRaw t) (hu : PolyRaw u) :
    Test (fun a => Touch (t a) (u a)) := by
  unfold Touch
  apply someEntry (ht.comp rawPoints)
  exact member .snd (PolyRaw.fst.comp (hu.comp rawPoints))

private theorem testGood {es : α → List Point} {n : α → ℕ} {rs : α → List (ℕ × Trace)}
    (he : PolyRaw es) (hn : PolyRaw n) (hr : PolyRaw rs) :
    Test (fun a => Good (es a) (n a) (rs a)) := by
  unfold Good
  apply both
  · apply every (he.comp rawLabels)
    apply someEntry (PolyRaw.fst.comp hr)
    exact eqNat (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp .snd)
  · apply every hr
    apply both (testValid (PolyRaw.fst.comp hn) (PolyRaw.snd.comp .snd))
    apply every (PolyRaw.fst.comp hr)
    have x : PolyRaw fun p : (α × (ℕ × Trace)) × (ℕ × Trace) => p.1.2.1 :=
      PolyRaw.fst.comp (PolyRaw.snd.comp .fst)
    have y : PolyRaw fun p : (α × (ℕ × Trace)) × (ℕ × Trace) => p.2.1 := PolyRaw.snd.comp .fst
    have t : PolyRaw fun p : (α × (ℕ × Trace)) × (ℕ × Trace) => p.1.2.2 :=
      PolyRaw.fst.comp (PolyRaw.snd.comp .snd)
    have u : PolyRaw fun p : (α × (ℕ × Trace)) × (ℕ × Trace) => p.2.2 := PolyRaw.snd.comp .snd
    have e : PolyRaw fun p : (α × (ℕ × Trace)) × (ℕ × Trace) => es p.1.1 :=
      PolyRaw.fst.comp (PolyRaw.fst.comp he)
    exact implies (neg (eqNat x y)) (both (testSeparated t u)
      (iffTest (either (member (x.pair y) e) (member (y.pair x) e)) (testTouch t u)))

/-- The decoded certificate check, as a Boolean. -/
noncomputable def check (i : CPGRecognitionInstance) (c : Witness) : Bool :=
  @decide (Accept i c) (Classical.propDecidable _)

theorem check_eq_true (i : CPGRecognitionInstance) (c : Witness) :
    check i c = true ↔ Accept i c := by simp [check]

/-- The Boolean check is polynomial-time on canonical encodings of decoded pairs. -/
theorem polyCheck : PolyRaw (fun x : CPGRecognitionInstance × Witness => check x.1 x.2) := by
  change Test (fun x : CPGRecognitionInstance × Witness => Accept x.1 x.2)
  unfold Accept
  have e : PolyRaw fun x : CPGRecognitionInstance × Witness => x.1.2 := PolyRaw.fst.comp .snd
  refine both ?_ (testGood e (PolyRaw.snd.comp .fst)
    (((e.comp rawLabels).pair (PolyRaw.snd.comp .snd)).comp .zip))
  exact PolyRaw.fst.comp testWellFormed

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate
