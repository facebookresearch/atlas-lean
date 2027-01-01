/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Unary
import Mathlib.Tactic

/-!
# Lists of polynomially bounded integers
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
variable {f : α → ℕ} {l r : α → List ℕ}

theorem Lengths.cons (hf : Unary f) (hl : Lengths l) : Lengths (fun x => f x :: l x) :=
  PolyRaw.cons hf hl

theorem Lengths.C (l : List ℕ) : Lengths (fun _ : α => l) := PolyRaw.const _

theorem Lengths.single (hf : Unary f) : Lengths (fun x => [f x]) := cons hf (C [])

theorem Lengths.append (hl : Lengths l) (hr : Lengths r) : Lengths (fun x => l x ++ r x) := by
  unfold Lengths at *
  exact (hl.append hr).congr fun _ => List.map_append.symm

theorem Lengths.choose {p : α → Prop} [DecidablePred p] (hp : PolyRaw (fun x => decide (p x)))
    (hl : Lengths l) (hr : Lengths r) : Lengths (fun x => if p x then l x else r x) := by
  unfold Lengths at *
  exact (hp.ite hl hr).congr fun x => by by_cases h : p x <;> simp [h]

theorem Lengths.repl (hf : Unary f) (k : ℕ) : Lengths (fun x => List.replicate (f x) k) :=
  (hf.replicate (PolyRaw.const (ones k))).congr fun _ => List.map_replicate.symm

theorem Lengths.length (hl : Lengths l) : Unary (fun x => (l x).length) := by
  unfold Lengths at hl
  simpa only [List.length_map] using Unary.length hl

theorem Lengths.sum (hl : Lengths l) : Unary (fun x => (l x).sum) := by
  unfold Lengths at hl
  apply (hl.comp PolyRaw.flatten).congr
  intro x
  change ((l x).map ones).flatten = ones (l x).sum
  induction l x with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.sum_cons]
    exact (List.replicate_add ..).symm

theorem Lengths.loop (hl : Lengths l) {op : α → ℕ → List β}
    (hop : PolyRaw (fun p : α × Bits => op p.1 p.2.length)) :
    PolyRaw (fun x => (l x).flatMap (op x)) := by
  unfold Lengths at hl
  refine (hl.listFlatMap (f := fun x i => op x i.length) hop).congr fun x => ?_
  simp only [List.flatMap_map, ones, List.length_replicate]

theorem Lengths.bind (hl : Lengths l) {op : α → ℕ → List ℕ}
    (hop : Lengths (fun p : α × Bits => op p.1 p.2.length)) :
    Lengths (fun x => (l x).flatMap (op x)) := by
  exact (hl.loop (op := fun x i => (op x i).map ones) hop).congr fun _ => List.map_flatMap.symm

theorem Lengths.index (hl : Lengths l) {op : α → ℕ → ℕ → List ℕ}
    (hop : Lengths (fun p : α × Bits × Bits => op p.1 p.2.1.length p.2.2.length)) :
    Lengths (fun x => (l x).zipIdx.flatMap (fun a => op x a.1 a.2)) := by
  let k (p : α × Bits × ℕ) := (l p.1).length - ((l p.1).length - p.2.2)
  have hk : Unary k := (hl.length.lift PolyRaw.fst).sub
    ((PolyRaw.fst.comp hl.length.num).natSub PolyRaw.snd_snd)
  let gv (x : α) (a : Bits × ℕ) :=
    (op x a.1.length (ones (k (x,a))).length).map ones
  have hg : PolyRaw (fun p : α × Bits × ℕ => gv p.1 p.2) :=
    (PolyRaw.fst.pair (PolyRaw.snd_fst.pair (show PolyRaw (fun p => ones (k p)) from hk))).comp hop
  unfold Lengths at hl
  refine (hl.listFlatMapIdx (f := gv) hg).congr fun x => ?_
  rw [List.map_flatMap]
  have work (z : List ℕ) (i : ℕ) (h : z.length + i ≤ (l x).length) :
      ((z.map ones).zipIdx i).flatMap (gv x) =
        (z.zipIdx i).flatMap (fun a => (op x a.1 a.2).map ones) := by
    induction z generalizing i with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons] at h
      rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons,
        ih _ (by omega)]
      simp only [gv, ones, List.length_replicate, k, show (l x).length - ((l x).length - i) = i
        by omega]
  exact work (l x) 0 le_rfl

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
