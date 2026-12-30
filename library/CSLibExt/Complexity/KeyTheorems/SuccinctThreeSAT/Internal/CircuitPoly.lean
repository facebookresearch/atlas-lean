/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Circuit
public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.PolyTools
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Descriptors of local clause systems are computed in polynomial time

`Dims.polyRaw_circ`: the map from a word to the descriptor `Dims.circ` of a local clause system for
that word is raw polynomial-time, if the widths of rows and columns are computed in polynomial
time and polynomially bounded.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- A map of the word, read off a larger context.
private theorem via {g : List Bool → β} (hg : PolyRaw g) {π : α → List Bool} (hπ : PolyRaw π) :
    PolyRaw fun a => g (π a) :=
  PolyRaw.comp hπ hg

-- A gate with one reference.
private theorem polyRaw_gate₁ (k : ℕ) {i : α → ℕ} (hi : PolyRaw i) :
    PolyRaw fun a => ((k, [i a]) : S3Gate) :=
  PolyRaw.pair (PolyRaw.const k) (PolyRaw.singleton hi)

-- A gate with two references.
private theorem polyRaw_gate₂ (k : ℕ) {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => ((k, [i a, j a]) : S3Gate) :=
  PolyRaw.pair (PolyRaw.const k) (PolyRaw.cons hi (PolyRaw.singleton hj))

-- A gate with a list of references.
private theorem polyRaw_gate (k : ℕ) {l : α → List ℕ} (hl : PolyRaw l) :
    PolyRaw fun a => ((k, l a) : S3Gate) :=
  PolyRaw.pair (PolyRaw.const k) hl

private theorem polyRaw_layer {ℓ : List Bool → ℕ} {g : List Bool → ℕ → S3Gate} (hℓ : PolyNat ℓ)
    (hg : PolyRaw fun p : List Bool × ℕ => g p.1 p.2) : PolyRaw fun x => layer (ℓ x) (g x) :=
  hℓ.rangeMap hg

namespace Dims

section

-- The sizes of the clause system of the word `x`.
@[expose] def ofWord (c : ℕ) (m M : List Bool → ℕ) (x : List Bool) : Dims :=
  ⟨c, m x, M x, x.length⟩

variable {c : ℕ} {m M : List Bool → ℕ} (hm : PolyNat m) (hM : PolyNat M)

local notation "δ" => ofWord c m M

include hm hM

private theorem polyNat_n : PolyNat fun x => (δ x).n := ((PolyNat.const c).add hm).add hM

private theorem polyNat_b2 : PolyNat fun x => (δ x).b2 := by
  have h := (polyNat_n (c := c) hm hM).add (.const 2)
  have h' := h.add h
  exact ⟨h'.raw.congr fun x => by simp only [b2]; omega, by
    obtain ⟨r, hr⟩ := h'.bound
    exact ⟨r, fun x => by have := hr x; simp only [b2]; omega⟩⟩

omit hm hM in
private theorem polyNat_len : PolyNat fun x => (δ x).len := PolyNat.length PolyRaw.id

private theorem polyNat_b3 : PolyNat fun x => (δ x).b3 :=
  (polyNat_b2 hm hM).add (PolyNat.add (polyNat_len (c := c) (m := m) (M := M)) (.const 1))

private theorem polyNat_b4 : PolyNat fun x => (δ x).b4 := (polyNat_b3 hm hM).add polyNat_len

private theorem polyNat_b5 : PolyNat fun x => (δ x).b5 := (polyNat_b4 hm hM).add (.const 7)

private theorem polyNat_b6 : PolyNat fun x => (δ x).b6 := (polyNat_b5 hm hM).add (.const 7)

private theorem polyNat_b7 : PolyNat fun x => (δ x).b7 :=
  (polyNat_b6 hm hM).add (.const (2 ^ (c + 9)))

private theorem polyNat_b8 : PolyNat fun x => (δ x).b8 := (polyNat_b7 hm hM).add (.const 2)

private theorem polyNat_b9 : PolyNat fun x => (δ x).b9 := (polyNat_b8 hm hM).add (hm.add hM)

private theorem polyNat_b10 : PolyNat fun x => (δ x).b10 := (polyNat_b9 hm hM).add (hm.add hM)

private theorem polyNat_b11 : PolyNat fun x => (δ x).b11 := (polyNat_b10 hm hM).add (hm.add hM)

private theorem polyRaw_lit {π : α → List Bool} (hπ : PolyRaw π) {b : α → Bool} {i : α → ℕ}
    (hb : PolyRaw b) (hi : PolyRaw i) : PolyRaw fun a => (δ (π a)).lit (b a) (i a) :=
  PolyRaw.ite hb hi
    (PolyRaw.natAdd (PolyRaw.natAdd (via (polyNat_n hm hM).raw hπ) (PolyRaw.const 2)) hi)

private theorem polyRaw_wire {π : α → List Bool} (hπ : PolyRaw π) {b : α → Bool} {i : α → ℕ}
    (hb : PolyRaw b) (hi : PolyRaw i) : PolyRaw fun a => (δ (π a)).wire (b a) (i a) :=
  polyRaw_ite (polyRaw_lt hi (PolyRaw.const c)) (polyRaw_lit hm hM hπ hb hi)
    (polyRaw_ite (polyRaw_lt hi (PolyRaw.const (c + 2)))
      (polyRaw_lit hm hM hπ hb (PolyRaw.natAdd (via (hm.add hM).raw hπ) hi))
      (PolyRaw.natAdd
        (PolyRaw.ite hb (via (polyNat_b4 hm hM).raw hπ) (via (polyNat_b5 hm hM).raw hπ))
        (PolyRaw.natSub hi (PolyRaw.const (c + 2)))))

private theorem polyRaw_isCol : PolyRaw fun p : List Bool × ℕ => (δ p.1).isCol p.2 := by
  have hx : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.1 := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hj : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  exact polyRaw_gate 3 <| hM.fst.rangeMap <|
    polyRaw_lit hm hM hx (polyRaw_testBit hj PolyRaw.snd)
      (PolyRaw.natAdd (via ((PolyNat.const c).add hm).raw hx) PolyRaw.snd)

private theorem polyRaw_isColBit : PolyRaw fun p : List Bool × ℕ => (δ p.1).isColBit p.1 p.2 :=
  PolyRaw.ite (polyRaw_getD PolyRaw.fst PolyRaw.snd)
    (polyRaw_gate₁ 4 (PolyRaw.natAdd (via (polyNat_b2 hm hM).raw PolyRaw.fst) PolyRaw.snd))
    (PolyRaw.const _)

private theorem polyRaw_flags : PolyRaw fun x => layer 7 (δ x).flagGate := by
  have hF {β : Type} [BitstringEncoding β] : PolyRaw fun p : List Bool × β => p.1 := PolyRaw.fst
  have hc := (PolyNat.const (α := List Bool) c).raw
  have hcm := ((PolyNat.const c).add hm).raw
  exact PolyRaw.cons
    (polyRaw_gate 3 <| hm.rangeMap <| PolyRaw.natAdd
      (PolyRaw.natAdd (via (polyNat_n hm hM).raw hF) (PolyRaw.const 2))
      (PolyRaw.natAdd (via hc hF) PolyRaw.snd)) <| PolyRaw.cons
    (polyRaw_gate 3 <| hm.rangeMap <| PolyRaw.natAdd (via hc hF) PolyRaw.snd) <| PolyRaw.cons
    (polyRaw_gate₁ 4 (polyNat_b2 hm hM).raw) <| PolyRaw.cons
    (polyRaw_gate 3 <| hM.rangeMap <| PolyRaw.natAdd (via hcm hF) PolyRaw.snd) <| PolyRaw.cons
    (polyRaw_gate₁ 4 (PolyRaw.natAdd (polyNat_b2 hm hM).raw PolyRaw.length)) <| PolyRaw.cons
    (polyRaw_gate 4 <| (PolyNat.length PolyRaw.id).rangeMap <|
      PolyRaw.natAdd (via (polyNat_b2 hm hM).raw hF) PolyRaw.snd) <| PolyRaw.singleton
    (polyRaw_gate 4 <| (PolyNat.length PolyRaw.id).rangeMap <|
      PolyRaw.natAdd (via (polyNat_b3 hm hM).raw hF) PolyRaw.snd)

private theorem polyRaw_minterm : PolyRaw fun p : List Bool × ℕ => (δ p.1).minterm p.2 := by
  have hx : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.1 := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hz : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  exact polyRaw_gate 3 <| (PolyNat.const (c + 9)).rangeMap <|
    polyRaw_wire hm hM hx (polyRaw_testBit hz PolyRaw.snd) PolyRaw.snd

private theorem polyRaw_func (f : ℕ → Bool) : PolyRaw fun x => (δ x).func f := by
  have h : PolyRaw fun x => ((4, ((List.range (2 ^ (c + 9))).filter f).map
      fun z => (δ x).b6 + z) : S3Gate) :=
    polyRaw_gate 4 <| polyRaw_constMap _ fun z =>
      PolyRaw.natAdd (polyNat_b6 hm hM).raw (PolyRaw.const z)
  exact h

private theorem polyRaw_carry : PolyRaw fun x => layer (m x + M x) (δ x).carry := by
  -- The range of the references of a carry gate, cut out of the range of the layer.
  have hrange {b k : List Bool × ℕ → ℕ} (hb : PolyRaw b) (hk : PolyRaw k) :
      PolyRaw fun p => (List.range (m p.1 + M p.1)).flatMap
        fun i => if i < b p then [k p + i] else [] :=
    PolyRaw.listFlatMap (h := fun p : List Bool × ℕ => List.range (m p.1 + M p.1))
      (f := fun p i => if i < b p then [k p + i] else []) (hm.add hM).fst.range
      (polyRaw_ite (polyRaw_lt PolyRaw.snd (PolyRaw.comp PolyRaw.fst hb))
        (PolyRaw.singleton (PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst hk) PolyRaw.snd)) PolyRaw.nil)
  have heq (K b k : ℕ) (h : b ≤ K) : ((List.range K).flatMap fun i =>
      if i < b then [k + i] else []) = (List.range b).map fun i => k + i := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.range_add, List.flatMap_append, List.flatMap_map]
    have h₁ : ((List.range b).flatMap fun i => if i < b then [k + i] else []) =
        (List.range b).flatMap fun i => [k + i] :=
      List.flatMap_congr fun i hi => ite_eq_left (List.mem_range.mp hi)
    have h₂ : ((List.range r).flatMap fun i => if b + i < b then [k + (b + i)] else []) = [] := by
      simp
    rw [h₁, h₂, List.append_nil]
    exact (List.map_eq_flatMap ..).symm
  have hx : PolyRaw fun p : List Bool × ℕ => p.1 := PolyRaw.fst
  have hb : PolyRaw fun p : List Bool × ℕ => p.2 := PolyRaw.snd
  have hm' := via hm.raw hx
  have hbm := PolyRaw.natSub hb hm'
  have hb7 := via (polyNat_b7 (c := c) hm hM).raw hx
  have hc := via (PolyRaw.const (α := List Bool) c) hx
  have h := (hm.add hM).rangeMap (g := fun x b => if b < m x then
      ((3, (δ x).b7 :: (List.range (m x + M x)).flatMap fun i =>
        if i < b then [c + i] else []) : S3Gate)
    else (3, ((δ x).b7 + 1) :: (List.range (m x + M x)).flatMap fun i =>
        if i < b - m x then [c + m x + i] else []))
    (polyRaw_ite (polyRaw_lt hb hm') (polyRaw_gate 3 (PolyRaw.cons hb7 (hrange hb hc)))
      (polyRaw_gate 3 (PolyRaw.cons (PolyRaw.natAdd hb7 (PolyRaw.const 1))
        (hrange hbm (PolyRaw.natAdd hc hm')))))
  refine h.congr fun x => List.map_congr_left fun b hb => ?_
  have hb := List.mem_range.mp hb
  simp only [carry]
  change _ = if b < m x then _ else _
  split
  · rw [heq _ _ _ (by omega)]
    rfl
  · rw [heq _ _ _ (by omega)]
    rfl

-- The descriptor is computed in polynomial time from the word, if the widths of rows and
-- columns are.
theorem polyRaw_circ (F : ℕ → ℕ → Bool) : PolyRaw fun x => ((δ x).n, (δ x).circ x F) := by
  have hx : PolyRaw fun p : List Bool × ℕ => p.1 := PolyRaw.fst
  have hi : PolyRaw fun p : List Bool × ℕ => p.2 := PolyRaw.snd
  have hmM := hm.add hM
  have hn := polyNat_n (c := c) hm hM
  have hc := PolyRaw.const (α := List Bool × ℕ) c
  have h₁ : PolyRaw fun x => layer ((δ x).n + 2) fun i => (0, [i]) :=
    polyRaw_layer (hn.add (.const 2)) (polyRaw_gate₁ 0 hi)
  have h₂ : PolyRaw fun x => layer ((δ x).n + 2) fun i => (2, [i]) :=
    polyRaw_layer (hn.add (.const 2)) (polyRaw_gate₁ 2 hi)
  have h₃ : PolyRaw fun x => layer ((δ x).len + 1) (δ x).isCol :=
    polyRaw_layer (PolyNat.add polyNat_len (.const 1)) (polyRaw_isCol hm hM)
  have h₄ : PolyRaw fun x => layer (δ x).len ((δ x).isColBit x) :=
    polyRaw_layer polyNat_len (polyRaw_isColBit hm hM)
  have h₅ := polyRaw_flags (c := c) hm hM
  have h₆ : PolyRaw fun x => layer 7 fun i => (2, [(δ x).b4 + i]) :=
    polyRaw_layer (.const 7) (polyRaw_gate₁ 2 (PolyRaw.natAdd (via (polyNat_b4 hm hM).raw hx) hi))
  have h₇ : PolyRaw fun x => layer (2 ^ (c + 9)) (δ x).minterm :=
    polyRaw_layer (.const (2 ^ (c + 9))) (polyRaw_minterm hm hM)
  have h₈ : PolyRaw fun x => layer 2 fun k => (δ x).func (F (c + k)) :=
    PolyRaw.cons (polyRaw_func hm hM (F (c + 0)))
      (PolyRaw.singleton (polyRaw_func hm hM (F (c + 1))))
  have h₉ := polyRaw_carry (c := c) hm hM
  have h₁₀ : PolyRaw fun x => layer (m x + M x) fun b => (2, [(δ x).b8 + b]) :=
    polyRaw_layer hmM (polyRaw_gate₁ 2 (PolyRaw.natAdd (via (polyNat_b8 hm hM).raw hx) hi))
  have h₁₁ : PolyRaw fun x => layer (m x + M x) fun b => (3, [c + b, (δ x).b9 + b]) :=
    polyRaw_layer hmM (polyRaw_gate₂ 3 (PolyRaw.natAdd hc hi)
      (PolyRaw.natAdd (via (polyNat_b9 hm hM).raw hx) hi))
  have h₁₂ : PolyRaw fun x => layer (m x + M x) fun b =>
      (3, [(δ x).n + 2 + (c + b), (δ x).b8 + b]) :=
    polyRaw_layer hmM (polyRaw_gate₂ 3
      (PolyRaw.natAdd (via (hn.add (.const 2)).raw hx) (PolyRaw.natAdd hc hi))
      (PolyRaw.natAdd (via (polyNat_b8 hm hM).raw hx) hi))
  have h₁₃ : PolyRaw fun x => layer c fun b => (δ x).func (F b) :=
    polyRaw_constMap (List.range c) fun b => polyRaw_func hm hM (F b)
  have h₁₄ : PolyRaw fun x => layer (m x + M x) fun b => (4, [(δ x).b10 + b, (δ x).b11 + b]) :=
    polyRaw_layer hmM (polyRaw_gate₂ 4 (PolyRaw.natAdd (via (polyNat_b10 hm hM).raw hx) hi)
      (PolyRaw.natAdd (via (polyNat_b11 hm hM).raw hx) hi))
  have h₁₅ : PolyRaw fun x => layer 1 fun _ => (δ x).func (F (c + 2)) :=
    PolyRaw.singleton (polyRaw_func hm hM (F (c + 2)))
  exact PolyRaw.pair hn.raw <| h₁.append <| h₂.append <| h₃.append <| h₄.append <| h₅.append <|
    h₆.append <| h₇.append <| h₈.append <| h₉.append <| h₁₀.append <| h₁₁.append <| h₁₂.append <|
    h₁₃.append <| h₁₄.append <| h₁₅.append PolyRaw.nil

end

end Dims

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
