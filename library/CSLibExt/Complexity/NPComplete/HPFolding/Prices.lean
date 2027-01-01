/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Items
import Mathlib.Tactic

/-!
# Generating the unary triple items of a colour graph
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Unary (C)

variable {α : Type} [BitstringEncoding α]

def price (q : ℕ) (t : Pieces.Triple) := binVal q 64 t.2.2 t.2.1 t.1 1

def Priced (q : α → ℕ) (ts : α → List Pieces.Triple) : Prop :=
  Lengths (fun x => (ts x).map (price (q x)))

theorem Priced.append {q : α → ℕ} {f g : α → List Pieces.Triple}
    (hf : Priced q f) (hg : Priced q g) : Priced q (fun x => f x ++ g x) := by
  simp only [Priced, List.map_append]
  exact Lengths.append hf hg

theorem Priced.map {q r : α → ℕ} {t : α → ℕ → Pieces.Triple} (hr : Unary r)
    (ht : Unary (fun p : α × Bits => price (q p.1) (t p.1 p.2.length))) :
    Priced q (fun x => (List.range (r x)).map (t x)) := by
  have h := hr.range.bind (op := fun x i => [price (q x) (t x i)]) (Lengths.single ht)
  unfold Priced Lengths at *
  apply h.congr
  intro x
  dsimp only
  induction List.range (r x) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]

theorem Priced.grid {q n m : α → ℕ} {t : α → ℕ → ℕ → Pieces.Triple} (hn : Unary n)
    (hm : Unary m) (ht : Unary (fun p : (α × Bits) × Bits =>
      price (q p.1.1) (t p.1.1 p.1.2.length p.2.length))) :
    Priced q (fun x => (List.range (n x)).flatMap fun v => (List.range (m x)).map (t x v)) := by
  simp only [Priced, List.map_flatMap]
  apply hn.range.bind
  exact Priced.map (q := fun p : α × Bits => q p.1) (t := fun p i => t p.1 p.2.length i)
    (hm.lift PolyRaw.fst) ht

theorem price_ite {q : α → ℕ} {p : α → Prop} [DecidablePred p]
    {t u : α → Pieces.Triple} (hp : PolyRaw (fun x => decide (p x)))
    (ht : Unary (fun x => price (q x) (t x))) (hu : Unary (fun x => price (q x) (u x))) :
    Unary (fun x => price (q x) (if p x then t x else u x)) := by
  have e : (fun x => price (q x) (if p x then t x else u x)) =
      fun x => if p x then price (q x) (t x) else price (q x) (u x) := by
    funext x; split <;> rfl
  rw [e]; exact Unary.choose hp ht hu

theorem preparedGraph : Prepared (fun g : GraphData => ofGraph g.1.length g.2) := by
  let n (g : GraphData) := g.1.length
  let m (g : GraphData) := g.2.length
  let q (g : GraphData) := (4 * n g + 1) * m g
  have hn : Unary n := Unary.length PolyRaw.fst
  have hm : Unary m := Unary.length PolyRaw.snd
  have hq : Unary q := (((C 4).mul hn).add (C 1)).mul hm
  have hp := (((C 9).mul hn).add (C 3)).mul hm
  have hl := ((C 3).mul hn).mul hm
  have hd := hq.sub (PolyRaw.const 1)
  refine ⟨hp, unaryVal hq (C 85) hd hd hd (C 5), ?_⟩
  change Lengths (fun g => fourBinItems (q g) (3 * n g * m g) (colorTriples (n g) g.2))
  apply (unaryXYZ hq hl).append
  have free (c : ℕ) : Priced q (fun g => freeTriples (n g) (m g) c) := by
    unfold freeTriples
    apply Priced.map hm
    have hE : Unary (fun p : GraphData × Bits => p.2.length) := Unary.length PolyRaw.snd
    have b := (hl.lift PolyRaw.fst).add (hE.mul ((hn.add (C 1)).lift PolyRaw.fst))
    exact unaryVal (hq.lift PolyRaw.fst) (C 64) (b.add (hn.lift PolyRaw.fst)) (b.add (C c))
      (b.add (C 2)) (C 1)
  let A := (GraphData × Bits) × Bits
  have ctx : PolyRaw (fun p : A => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have v : Unary (fun p : A => p.1.2.length) := Unary.length (PolyRaw.fst.comp PolyRaw.snd)
  have e : Unary (fun p : A => p.2.length) := Unary.length PolyRaw.snd
  have N := hn.lift ctx
  have M := hm.lift ctx
  have Q := hq.lift ctx
  have b := (hl.lift ctx).add (e.mul (N.add (C 1)))
  have a := (C 3).mul ((e.mul N).add v)
  have pass (c : ℕ) : Priced q (fun g => passTriples (n g) (m g) c) := by
    unfold passTriples
    apply Priced.grid hn hm
    exact unaryVal Q (C 64) (b.add v) (a.add (C c)) (a.add (C c)) (C 1)
  have absorb (c : ℕ) : Priced q (fun g => absorbTriples (n g) (m g) c) := by
    unfold absorbTriples
    apply Priced.grid hn hm
    have b' := (C 3).mul ((((e.add (C 1)).mod M.num).mul N).add v)
    exact unaryVal Q (C 64) (a.add (C c)) (b'.add (C c)) (a.add (C c)) (C 1)
  have port (c : ℕ) : Priced q (fun g => portTriples (n g) g.2 c) := by
    dsimp only [portTriples]
    apply Priced.grid hn hm
    have uv := ((ctx.comp PolyRaw.snd).pair e.num).comp readEdge
    have u := uv.comp PolyRaw.fst
    have w := uv.comp PolyRaw.snd
    have x := Unary.choose ((u.pair v.num).comp PolyRaw.natLt) (C 1) (C 0)
    have y := Unary.choose ((w.pair v.num).comp PolyRaw.natLt) (C 1) (C 0)
    have r := (b.add (C 3)).add ((v.sub x.num).sub y.num)
    apply price_ite ((v.num.pair u).comp PolyRaw.natEq)
    · exact unaryVal Q (C 64) (a.add (C c)) (b.add (C c)) b (C 1)
    · apply price_ite ((v.num.pair w).comp PolyRaw.natEq)
      · exact unaryVal Q (C 64) (a.add (C c)) (b.add (C c)) (b.add (C 1)) (C 1)
      · exact unaryVal Q (C 64) (a.add (C c)) r r (C 1)
  exact (((((free 0).append (free 1)).append (free 2)).append
    (((pass 0).append (pass 1)).append (pass 2))).append
    (((absorb 0).append (absorb 1)).append (absorb 2))).append
    (((port 0).append (port 1)).append (port 2))

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
