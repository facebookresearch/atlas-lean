/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ConstructiveSeparation
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# Polynomial operations on unary intermediate data for the latency construction
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Refuters (unary)

/-- A bit-encodable raw form for the values of a type, with natural numbers held in unary. -/
class Wire (α : Type) where
  /-- The type of raw forms. -/
  raw : Type
  /-- The bit encoding of raw forms. -/
  [enc : BitstringEncoding raw]
  /-- The raw form of a value. -/
  pack : α → raw

attribute [instance_reducible, instance] Wire.enc
open Wire

/-- Natural numbers are packed in unary. -/
instance instWireNat : Wire ℕ where
  raw := List Bool
  pack := unary

/-- Pairs are packed componentwise. -/
instance instWireProd {α β : Type} [Wire α] [Wire β] : Wire (α × β) where
  raw := raw α × raw β
  pack p := (pack p.1, pack p.2)

/-- Lists are packed entry by entry. -/
instance instWireList {α : Type} [Wire α] : Wire (List α) where
  raw := List (raw α)
  pack := List.map pack

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]

/-- The function `f` is computed on raw forms by a polynomial-time function. -/
def Fast (f : α → β) : Prop :=
  ∃ F : raw α → raw β, PolyRaw F ∧ ∀ a, F (pack a) = pack (f a)

/-- The unary code of the length of `u`, cut off at `k`. -/
def clip (k : ℕ) (u : List Bool) : List Bool :=
  (List.range u.length).flatMap fun i => if i < k then [true] else []

/-- Clipping `u` at `k` gives the unary code of the smaller of its length and `k`. -/
theorem clip_eq (k : ℕ) (u : List Bool) : clip k u = unary (min u.length k) := by
  unfold clip unary
  generalize u.length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    split
    · rw [min_eq_left (by omega : n ≤ k), min_eq_left (by omega : n + 1 ≤ k),
        List.replicate_succ']
    · rw [min_eq_right (by omega : k ≤ n), min_eq_right (by omega : k ≤ n + 1),
        List.append_nil]

/-- Clipping is polynomial-time when its bound and its list are. -/
theorem polyClip {δ : Type} [BitstringEncoding δ] {f : δ → ℕ} {g : δ → List Bool}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => clip (f x) (g x) := by
  unfold clip
  apply PolyRaw.listFlatMap (f := fun x i => if i < f x then [true] else [])
    (hg.comp PolyRaw.rangeLength)
  have hc := ((PolyRaw.snd (α := δ) (β := ℕ)).pair (PolyRaw.fst.comp hf)).comp PolyRaw.natLt
  simpa using hc.ite (PolyRaw.const [true]) (PolyRaw.const ([] : List Bool))

namespace Fast

variable {f : α → β} {g : β → γ}

private theorem ident : Fast fun a : α => a := ⟨_, PolyRaw.id, fun _ => rfl⟩

/-- Constant functions are fast. -/
theorem const (b : β) : Fast fun _ : α => b := ⟨_, PolyRaw.const (pack b), fun _ => rfl⟩

/-- A composition of fast functions is fast. -/
theorem comp (hf : Fast f) (hg : Fast g) : Fast fun a => g (f a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨_, hF.comp hG, fun a => by rw [eF, eG]⟩

/-- A pair of fast functions is fast. -/
theorem pair {h : α → γ} (hf : Fast f) (hh : Fast h) : Fast fun a => (f a, h a) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨H, hH, eH⟩ := hh
  exact ⟨_, hF.pair hH, fun a => by rw [eF, eH]; rfl⟩

/-- The first projection is fast. -/
theorem left : Fast fun p : α × β => p.1 :=
  ⟨_, PolyRaw.fst (α := raw α) (β := raw β), fun _ => rfl⟩

/-- The second projection is fast. -/
theorem right : Fast fun p : α × β => p.2 :=
  ⟨_, PolyRaw.snd (α := raw α) (β := raw β), fun _ => rfl⟩

/-- The first component of a fast function is fast. -/
theorem fst {h : α → β × γ} (hh : Fast h) : Fast fun a => (h a).1 := hh.comp left

/-- The second component of a fast function is fast. -/
theorem snd {h : α → β × γ} (hh : Fast h) : Fast fun a => (h a).2 := hh.comp right

/-- Adding a fast head to a fast list is fast. -/
theorem cons {h : α → List β} (hf : Fast f) (hh : Fast h) : Fast fun a => f a :: h a := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨H, hH, eH⟩ := hh
  exact ⟨_, hF.cons hH, fun a => by rw [eF, eH]; rfl⟩

/-- Appending two fast lists is fast. -/
theorem append {u v : α → List β} (hu : Fast u) (hv : Fast v) : Fast fun a => u a ++ v a := by
  obtain ⟨F, hF, eF⟩ := hu
  obtain ⟨G, hG, eG⟩ := hv
  refine ⟨_, hF.append hG, fun a => ?_⟩
  rw [eF, eG]
  exact (List.map_append (f := pack) (l₁ := u a) (l₂ := v a)).symm

/-- Mapping a fast function over a fast list is fast. -/
theorem map {l : α → List β} {k : α → β → γ} (hl : Fast l)
    (hk : Fast fun p : α × β => k p.1 p.2) : Fast fun a => (l a).map (k a) := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨K, hK, eK⟩ := hk
  refine ⟨_, PolyRaw.listMap (f := fun a b => K (a,b)) hL hK, fun a => ?_⟩
  rw [eL]
  change ((l a).map pack).map _ = ((l a).map (k a)).map pack
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun b _ => eK (a,b)

/-- Concatenating the fast images of the entries of a fast list is fast. -/
theorem flatMap {l : α → List β} {k : α → β → List γ} (hl : Fast l)
    (hk : Fast fun p : α × β => k p.1 p.2) : Fast fun a => (l a).flatMap (k a) := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨K, hK, eK⟩ := hk
  refine ⟨_, PolyRaw.listFlatMap (f := fun a b => K (a,b)) hL hK, fun a => ?_⟩
  rw [eL]
  change ((l a).map pack).flatMap _ = ((l a).flatMap (k a)).map pack
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun h => (l a).flatMap h) (funext fun b => eK (a,b))

/-- The length of a fast list is fast. -/
theorem len {l : α → List β} (hl : Fast l) : Fast fun a => (l a).length := by
  obtain ⟨L, hL, eL⟩ := hl
  refine ⟨_, PolyRaw.listMap (f := fun _ _ => true) hL (PolyRaw.const _), fun a => ?_⟩
  rw [eL]
  change ((l a).map pack).map _ = unary (l a).length
  rw [List.map_const', List.length_map]; rfl

/-- The sum of a fast list of natural numbers is fast. -/
theorem sum {l : α → List ℕ} (hl : Fast l) : Fast fun a => (l a).sum := by
  suffices Fast (fun s : List ℕ => s.sum) from hl.comp this
  refine ⟨_, PolyRaw.flatten (β := Bool), fun s => ?_⟩
  change (s.map unary).flatten = unary s.sum
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.sum_cons]
    exact (List.replicate_add _ _ _).symm

/-- The range below a fast natural number is fast. -/
theorem range {u : α → ℕ} (hu : Fast u) : Fast fun a => List.range (u a) := by
  suffices Fast List.range from hu.comp this
  refine ⟨_, PolyRaw.listMap (f := fun s i => clip i s) (PolyRaw.rangeLength (α := Bool))
    (polyClip PolyRaw.snd PolyRaw.fst), fun n => ?_⟩
  change (List.range (unary n).length).map (fun i => clip i (unary n)) = (List.range n).map unary
  simp only [unary, List.length_replicate]
  exact List.map_congr_left fun i hi => by
    rw [clip_eq, List.length_replicate, min_eq_right (List.mem_range.mp hi).le]

/-- Pairing the entries of a fast list with their indices is fast. -/
theorem zipIdx {l : α → List β} (hl : Fast l) : Fast fun a => (l a).zipIdx := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨R, hR, eR⟩ := (show Fast l from ⟨L,hL,eL⟩).len.range
  refine ⟨_, (hL.pair hR).comp PolyRaw.zip, fun a => ?_⟩
  rw [eL, eR]
  change ((l a).map pack).zip ((List.range _).map unary) = ((l a).zipIdx).map (Prod.map pack unary)
  rw [List.zip_map, List.zipIdx_eq_zip_range', List.range_eq_range']

/-- Repeating a fast value a fast number of times is fast. -/
theorem replicate {u : α → ℕ} (hu : Fast u) (hf : Fast f) :
    Fast fun a => List.replicate (u a) (f a) := by
  simpa only [List.map_const', List.length_range] using
    hu.range.map (k := fun a _ => f a) (left.comp hf)

variable {u v : α → ℕ}

/-- A sum of fast natural numbers is fast. -/
theorem add (hu : Fast u) (hv : Fast v) : Fast fun a => u a + v a := by
  obtain ⟨U, hU, eU⟩ := hu
  obtain ⟨V, hV, eV⟩ := hv
  exact ⟨_, hU.append hV, fun a => by rw [eU, eV]; exact (List.replicate_add _ _ _).symm⟩

/-- A product of fast natural numbers is fast. -/
theorem mul (hu : Fast u) (hv : Fast v) : Fast fun a => u a * v a := by
  simpa only [List.sum_replicate, smul_eq_mul] using (hu.replicate hv).sum

/-- The square of a fast natural number is fast. -/
theorem sq (hu : Fast u) : Fast fun a => (u a) ^ 2 := by simpa only [pow_two] using hu.mul hu

private theorem bounded (op : ℕ × ℕ → ℕ) (ho : PolyRaw op) (h : ∀ p, op p ≤ p.1)
    (hu : Fast u) (hv : Fast v) : Fast fun a => op (u a, v a) := by
  obtain ⟨U, hU, eU⟩ := hu
  obtain ⟨V, hV, eV⟩ := hv
  refine ⟨_, polyClip (((hU.comp PolyRaw.length).pair (hV.comp PolyRaw.length)).comp ho) hU,
    fun a => ?_⟩
  rw [eU, eV, clip_eq]
  change unary (min (unary (u a)).length (op ((unary (u a)).length, (unary (v a)).length))) = _
  simp only [unary, List.length_replicate, min_eq_right (h (u a, v a))]
  rfl

/-- A truncated difference of fast natural numbers is fast. -/
theorem sub (hu : Fast u) (hv : Fast v) : Fast fun a => u a - v a :=
  bounded (fun p => p.1 - p.2) BinaryNatArith.natSub_raw (fun _ => Nat.sub_le _ _) hu hv

/-- A quotient of fast natural numbers is fast. -/
theorem div (hu : Fast u) (hv : Fast v) : Fast fun a => u a / v a :=
  bounded (fun p => p.1 / p.2) BinaryNatArith.natDiv_raw (fun _ => Nat.div_le_self _ _) hu hv

/-- A choice between fast values by equality of fast natural numbers is fast. -/
theorem ifEq {k : α → β} (hu : Fast u) (hv : Fast v) (hf : Fast f) (hk : Fast k) :
    Fast fun a => if u a = v a then f a else k a := by
  obtain ⟨U, hU, eU⟩ := hu
  obtain ⟨V, hV, eV⟩ := hv
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨K, hK, eK⟩ := hk
  have hd := ((hU.comp PolyRaw.length).pair (hV.comp PolyRaw.length)).comp PolyRaw.natEq
  refine ⟨_, hd.ite hF hK, fun a => ?_⟩
  rw [eU, eV, eF, eK]
  change (if decide ((unary (u a)).length = (unary (v a)).length) then _ else _) = _
  simp only [unary, List.length_replicate, decide_eq_true_eq, apply_ite pack]

/-- The minimum of two fast natural numbers is fast. -/
theorem minimum (hu : Fast u) (hv : Fast v) : Fast fun a => min (u a) (v a) := by
  have he : (fun a => min (u a) (v a)) = fun a => u a - (u a - v a) := funext fun _ => by omega
  rw [he]
  exact hu.sub (hu.sub hv)

end Fast

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
