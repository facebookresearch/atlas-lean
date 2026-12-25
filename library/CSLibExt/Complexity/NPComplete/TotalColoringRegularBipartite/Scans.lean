/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Complexity.NPComplete.TotalColoringDefs
import Mathlib.Data.List.ProdSigma

/-!
# Bounded scans in the total coloring reduction

The predicates below use propositional specifications. Each closure proof constructs a
polynomial-time implementation on the canonical encodings, using `PolyRaw.listFlatMap`
for the quantifiers with variable bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

open Classical in
/-- Truth value of a proposition, used to specify the output of a bounded scan. -/
noncomputable def flag (p : Prop) : Bool := decide p

@[simp] theorem flag_true {p : Prop} : flag p = true ↔ p := by simp [flag]

/-- A predicate whose truth value is polynomial-time computable on encoded inputs. -/
def Scan (p : A → Prop) : Prop := PolyRaw (fun a => flag (p a))

namespace Scan

variable {p q : A → Prop} {f g : A → ℕ}

/-- `PolyRaw.congr` for equivalent predicates on the same encoded input type. -/
theorem iff (hp : Scan p) (h : ∀ a, p a ↔ q a) : Scan q :=
  PolyRaw.congr hp fun a => by simp only [h]

theorem eq (hf : PolyRaw f) (hg : PolyRaw g) : Scan (fun a => f a = g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => by simp [flag]

theorem lt (hf : PolyRaw f) (hg : PolyRaw g) : Scan (fun a => f a < g a) :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => by simp [flag]

/-- If two predicates on the same encoded type have raw polynomial-time truth values,
so does their conjunction (`PolyRaw.boolOp` with `Bool.and`). -/
theorem and (hp : Scan p) (hq : Scan q) : Scan (fun a => p a ∧ q a) :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

/-- If two predicates on the same encoded type have raw polynomial-time truth values,
so does their disjunction (`PolyRaw.boolOp` with `Bool.or`). -/
theorem or (hp : Scan p) (hq : Scan q) : Scan (fun a => p a ∨ q a) :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

/-- If a predicate on an encoded type has a raw polynomial-time truth value, so does its
negation (`PolyRaw.ite` with constant branches). -/
theorem neg (hp : Scan p) : Scan (fun a => ¬ p a) :=
  (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr fun a => by
    by_cases h : p a <;> simp [flag, h]

theorem filter {l : A → List B} {r : A → B → Prop} (hl : PolyRaw l)
    (hr : Scan (fun x : A × B => r x.1 x.2)) :
    PolyRaw (fun a => (l a).filter (fun b => flag (r a b))) := by
  have h := PolyRaw.listFlatMap (f := fun a b => if flag (r a b) then [b] else []) hl
    (PolyRaw.ite hr PolyRaw.snd.singleton PolyRaw.nil)
  refine h.congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases he : flag (r a b) <;> simp [he, ih]

theorem ex {l : A → List B} {r : A → B → Prop} (hl : PolyRaw l)
    (hr : Scan (fun x : A × B => r x.1 x.2)) : Scan (fun a => ∃ b ∈ l a, r a b) := by
  apply (lt (PolyRaw.const 0) ((filter hl hr).comp PolyRaw.length)).iff
  intro a
  simp [List.length_pos_iff_exists_mem]

theorem all {l : A → List B} {r : A → B → Prop} (hl : PolyRaw l)
    (hr : Scan (fun x : A × B => r x.1 x.2)) : Scan (fun a => ∀ b ∈ l a, r a b) := by
  apply (ex (r := fun a b => ¬r a b) hl hr.neg).neg.iff
  simp

theorem finite {ι : Type} [Finite ι] {r : A → ι → Prop} (hr : ∀ i, Scan (fun a => r a i)) :
    Scan (fun a => ∃ i, r a i) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Scan (fun a => ∃ i ∈ s, r a i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (show Scan (fun _ : A => False) from PolyRaw.const _)
  | @insert i s _ ih => simpa using (hr i).or ih

theorem edgeEq {u v : A → ℕ × ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    Scan (fun a => u a = v a) := by
  apply ((eq (hu.comp PolyRaw.fst) (hv.comp PolyRaw.fst)).and
    (eq (hu.comp PolyRaw.snd) (hv.comp PolyRaw.snd))).iff
  exact fun _ => Prod.ext_iff.symm

theorem contains {u : A → ℕ × ℕ} {l : A → List (ℕ × ℕ)} (hu : PolyRaw u) (hl : PolyRaw l) :
    Scan (fun a => u a ∈ l a) := by
  apply (ex (r := fun a e => e = u a) hl (edgeEq PolyRaw.snd (PolyRaw.fst.comp hu))).iff
  simp

theorem product {l : A → List B} {C : Type} [BitstringEncoding C] {m : A → List C}
    (hl : PolyRaw l) (hm : PolyRaw m) : PolyRaw (fun a => (l a).product (m a)) := by
  exact PolyRaw.listFlatMap (f := fun a b => (m a).map (fun c => (b, c))) hl
    (PolyRaw.listMap (f := fun x c => (x.2, c)) (PolyRaw.fst.comp hm)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

end Scan

/-- Specialize `PolyRaw.decodeElim` to the graph triple. A `PolyRaw` map to an encoded
output type remains polynomial on arbitrary strings, returning `d` if decoding fails. -/
theorem decode_graph {f : TotalColoring.TotalColoringInstance → B} (hf : PolyRaw f) (d : B) :
    ComplexityTheory.IsPolyTime (fun x : List Bool => (bitDecode x).elim d f) := by
  open FrameLoop in
    exact PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat)) (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            polyDecodable_nat)) polyDecodable_nat)) hf d

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
