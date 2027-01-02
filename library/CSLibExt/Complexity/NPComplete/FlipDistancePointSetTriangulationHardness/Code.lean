/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Data.List.TakeDrop
public import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial computations on a family of inputs

Under nested loops the available indices have dependent finite types. Use a family
of encodings `c` to state correctness just on those inputs. Each witness is still a
total polynomial-time function on all words, including malformed ones.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- An input or output word of the reduction. -/
abbrev Word := List Bool

variable {X Y : Type} {c : X → Word} {d : Y → Word} {f g : X → Word} {n m : X → ℕ}
  {p q : X → Prop}

/-- A polynomial-time word function computes `f` from the inputs `c x`. -/
def Writes (c f : X → Word) := ∃ F : Word → Word, IsPolyTime F ∧ ∀ x, F (c x) = f x

/-- A polynomial-time unary counter has value `n x` on input `c x`. -/
def Counts (c : X → Word) (n : X → ℕ) := ∃ N, PolyCount N ∧ ∀ x, N (c x) = n x

/-- A polynomial-time Boolean function tests `p x` on input `c x`. -/
def Checks (c : X → Word) (p : X → Prop) :=
  ∃ F : Word → Bool, IsPolyTime F ∧ ∀ x, F (c x) = true ↔ p x

/-- Read the given input itself, by `polyId`. -/
theorem input (c : X → Word) : Writes c c := ⟨_,polyId,fun _ => rfl⟩

/-- Print a constant word by `polyConst`. -/
theorem const (c : X → Word) (w : Word) : Writes c (fun _ => w) := ⟨_,polyConst w,fun _ => rfl⟩

/-- A polynomial postprocessing of an available word is available by `IsPolyTime.comp`. -/
theorem Writes.map (hf : Writes c f) {F : Word → Word} (h : IsPolyTime F) :
    Writes c (fun x => F (f x)) := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨_,hg.comp h,fun x => congrArg F (he x)⟩

/-- Apply a Boolean polynomial-time function to an available word. -/
theorem Writes.test (hf : Writes c f) {F : Word → Bool} (h : IsPolyTime F) :
    Checks c (fun x => F (f x) = true) := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨_,hg.comp h,fun x => by simp only [Function.comp_apply,he]⟩

/-- Concatenate two outputs using `polyAppend`. -/
theorem Writes.append (hf : Writes c f) (hg : Writes c g) :
    Writes c (fun x => f x ++ g x) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨_,polyAppend hF hG,fun x => by rw [ef,eg]⟩

/-- Pack two outputs using `polyPack`. -/
theorem Writes.pack (hf : Writes c f) (hg : Writes c g) :
    Writes c (fun x => delimit (f x) ++ g x) :=
  (hf.map polyDelimit).append hg

/-- Measure an available word by `PolyCount.length`. -/
theorem Writes.length (hf : Writes c f) : Counts c (fun x => (f x).length) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨_,PolyCount.length hF,fun x => congrArg List.length (ef x)⟩

/-- Read the binary encoding of an available unary counter by `PolyCount.binary`. -/
theorem Counts.binary (hn : Counts c n) : Writes c (fun x => bitEncode (n x)) := by
  obtain ⟨N,hN,en⟩ := hn
  exact ⟨_,hN.binary,fun x => congrArg bitEncode (en x)⟩

/-- The unary representation itself is available. -/
theorem Counts.unary (hn : Counts c n) : Writes c (fun x => List.replicate (n x) false) := by
  obtain ⟨N,hN,en⟩ := hn
  exact ⟨fun w => List.replicate (N w) false,hN,fun x => by simp only [en]⟩

/-- Pull a computation back to a family from which the old inputs are available. -/
theorem Writes.pull (hf : Writes c f) {u : Y → X} (hu : Writes d (fun y => c (u y))) :
    Writes d (fun y => f (u y)) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨U,hU,eu⟩ := hu
  exact ⟨_,hU.comp hF,fun y => by simp only [Function.comp_apply,eu,ef]⟩

/-- Pull a count back to a family from which the old inputs are available. -/
theorem Counts.pull (hn : Counts c n) {u : Y → X} (hu : Writes d (fun y => c (u y))) :
    Counts d (fun y => n (u y)) := by
  obtain ⟨N,hN,en⟩ := (hn.unary.pull hu).length
  exact ⟨N,hN,fun y => (en y).trans (List.length_replicate)⟩

/-- Pull a test back to a family from which the old inputs are available. -/
theorem Checks.pull (hp : Checks c p) {u : Y → X} (hu : Writes d (fun y => c (u y))) :
    Checks d (fun y => p (u y)) := by
  obtain ⟨F,hF,ef⟩ := hp
  obtain ⟨U,hU,eu⟩ := hu
  exact ⟨_,hU.comp hF,fun y => by simp only [Function.comp_apply,eu,ef]⟩

/-- Replace a word by a pointwise equal one. -/
theorem Writes.congr (hf : Writes c f) (h : ∀ x, f x = g x) : Writes c g := funext h ▸ hf

/-- Replace a counter by a pointwise equal one. -/
theorem Counts.congr (hn : Counts c n) (h : ∀ x, n x = m x) : Counts c m := funext h ▸ hn

/-- Replace a test by a pointwise equivalent one. -/
theorem Checks.congr (hp : Checks c p) (h : ∀ x, p x ↔ q x) : Checks c q :=
  (funext fun x => propext (h x)) ▸ hp

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
