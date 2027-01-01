/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Lengths
public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
import Mathlib.Tactic

/-!
# Polynomial-time generation of the strip word
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α : Type} [BitstringEncoding α] {q : α → Data}

structure Prepared (q : α → Data) : Prop where
  p : Unary fun x => (q x).p
  target : Unary fun x => (q x).target
  items : Lengths fun x => (q x).items

theorem Prepared.dim (h : Prepared q) :
    Unary (fun x => (q x).bins) ∧ Unary (fun x => (q x).pad) ∧
    Unary (fun x => (q x).scale) ∧ Unary (fun x => (q x).budget) ∧
    Unary (fun x => (q x).core) ∧ Unary (fun x => (q x).jump) := by
  open Unary in
    have ht := h.target
    have hh := ((C 4).mul h.p).sub (PolyRaw.const 1)
    have hv := h.items.length.mul ((C 2).mul hh)
    have hp := (C 12).mul (hv.add (C 2))
    have hs := (C 2).mul hp
    have hb := ht.add ((C 4).mul (ht.add (C 1)))
    have hc := (C 2).mul (((hs.mul hb).add hs).add (C 10))
    exact ⟨((C 2).mul h.p).add (C 1), hp, hs, hb, hc, ((hc.add (hs.mul hb)).add hp).add (C 2)⟩

theorem Prepared.frame (h : Prepared q) : Lengths (fun x => (q x).frame) := by
  obtain ⟨hn, hp, hs, hb, hc, -⟩ := h.dim
  have rev (n : ℕ) : (List.range n).reverse = (List.range n).map (fun i => n - 1 - i) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_reverse]
  have temp : Lengths (fun x => (List.range (q x).bins).flatMap fun i =>
      [2, (q x).roof ((q x).bins - 1 - i)]) := by
    apply hn.range.bind (op := fun x i => [2, (q x).roof ((q x).bins - 1 - i)])
    have hi : Unary (fun p : α × Bits => (q p.1).bins - 1 - p.2.length) :=
      ((hn.lift PolyRaw.fst).sub (PolyRaw.const 1)).sub (PolyRaw.snd.comp PolyRaw.length)
    have mod := (hi.mod (PolyRaw.const 2)).num
    have test := (mod.pair (PolyRaw.const 1)).comp PolyRaw.natEq
    have room := Unary.choose test ((hs.mul hb).lift PolyRaw.fst) (Unary.C 0)
    have roof := (((hc.lift PolyRaw.fst).add room).add (hp.lift PolyRaw.fst)).add (Unary.C 2)
    exact Lengths.cons (Unary.C 2) (Lengths.single roof)
  unfold Data.frame
  simp only [rev, List.flatMap_map]
  exact temp.append (Lengths.C [2])

theorem Prepared.waves (h : Prepared q) : Lengths (fun x => (q x).waves) := by
  apply h.items.bind (op := fun x a => (q x).tour a)
  have hp : Unary (fun p : α × Bits => (q p.1).p) := h.p.lift PolyRaw.fst
  have ha : Unary (fun p : α × Bits => p.2.length) := Unary.length PolyRaw.snd
  have weight := (h.dim.2.2.1.lift PolyRaw.fst).mul
    (ha.add ((h.target.add (Unary.C 1)).lift PolyRaw.fst))
  exact ((Lengths.repl (((Unary.C 2).mul hp).sub (PolyRaw.const 1)) 0).append
    (Lengths.single weight)).append (Lengths.repl (((Unary.C 6).mul hp).sub (PolyRaw.const 2)) 0)

theorem Prepared.width (h : Prepared q) : Unary (fun x => (q x).width) := by
  have hw := h.waves
  have hf := h.frame.length
  obtain ⟨hn, -, -, -, hc, -⟩ := h.dim
  exact ((((Unary.C 2).add hf).add ((Unary.C 2).mul hw.length)).add hw.sum).add (hn.mul hc)

theorem Prepared.payload (h : Prepared q) : Lengths (fun x => (q x).payload) := by
  obtain ⟨hn, -, -, -, hc, hj⟩ := h.dim
  have layer : Lengths (fun x => (q x).waves.zipIdx.flatMap fun p => (q x).layer p.1 p.2) := by
    apply h.waves.index (op := fun x a t => (q x).layer a t)
    have ha : Unary (fun p : α × Bits × Bits => p.2.1.length) := Unary.length PolyRaw.snd_fst
    have ht : Unary (fun p : α × Bits × Bits => p.2.2.length) := Unary.length PolyRaw.snd_snd
    have bridge := ((Unary.C 2).mul (ht.add (Unary.C 1))).mul (h.width.lift PolyRaw.fst)
    exact ((Lengths.single bridge).append (Lengths.repl ha 2)).append
      (Lengths.single (hj.lift PolyRaw.fst))
  apply layer.append
  apply hn.range.bind (op := fun x i => (q x).centre i)
  have hi : Unary (fun p : α × Bits => p.2.length) := Unary.length PolyRaw.snd
  have ht := (h.waves.length.lift PolyRaw.fst).add hi
  have bridge := ((Unary.C 2).mul (ht.add (Unary.C 1))).mul (h.width.lift PolyRaw.fst)
  exact (Lengths.single bridge).append
    (Lengths.repl ((hc.lift PolyRaw.fst).sub (PolyRaw.const 1)) 2)

theorem Prepared.problem (h : Prepared q) : PolyRaw (fun x => (q x).problem) := by
  have cap : PolyRaw (fun x => (q x).cap) :=
    ((PolyRaw.const [true,false,false]).append
      ((h.width.sub (PolyRaw.const 2)).replicate (PolyRaw.const true))).append
      (PolyRaw.const [false,false,true])
  have body {l : α → List ℕ} (hl : Lengths l) : PolyRaw (fun x => (q x).body (l x)) := by
    apply hl.loop (op := fun x i => List.replicate i false ++ List.replicate (q x).width true)
    have hi : Unary (fun p : α × Bits => p.2.length) := Unary.length PolyRaw.snd
    exact (hi.replicate (PolyRaw.const false)).append
      ((h.width.lift PolyRaw.fst).replicate (PolyRaw.const true))
  have sides := (((PolyRaw.const [false]).append cap).append (body h.frame)).append
    (PolyRaw.const [false,false])
  have chain := ((sides.append cap).append (body h.payload)).append (PolyRaw.const [false])
  exact chain.pair ((h.width.num.natMul (h.width.num.natSub (PolyRaw.const 1))).natAdd
    (PolyRaw.const 4))

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
