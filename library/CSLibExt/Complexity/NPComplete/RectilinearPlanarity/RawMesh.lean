/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawDevices

/-!
# Polynomial enumeration and graph emission

The coordinate ranges are generated only under an explicit bound
on their lengths. The binary capacity of the output graph needs
no enumeration of the reserved addresses.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding BitstringEncoding

variable {A : Type} [BitstringEncoding A] {m : A → Mesh}

private theorem directions {xs ys : A → List ℕ} (b : Bool)
    (hx : PolyRaw xs) (hy : PolyRaw ys) :
    PolyRaw (fun a => ((xs a).product (ys a)).map fun p => (p,b)) := by
  have prod : PolyRaw (fun a => (xs a).product (ys a)) :=
    hx.listFlatMap (f := fun a x => (ys a).map fun y => (x,y))
      ((PolyRaw.fst.comp hy).listMap ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  exact prod.listMap (f := fun _ p => (p,b)) (PolyRaw.snd.pair (PolyRaw.const b))

/-- Enumerate the positive links in raw polynomial time if both mesh
dimensions are raw polynomial functions and the dimensions plus one
are bounded by a polynomial in the encoded input length. -/
theorem rawLinks (hw : PolyRaw (fun a => (m a).w)) (hh : PolyRaw (fun a => (m a).h))
    (q : Polynomial ℕ) (hb : ∀ a, (m a).w + 1 ≤ q.eval (bitEncode a).length ∧
      (m a).h + 1 ≤ q.eval (bitEncode a).length) :
    PolyRaw (fun a => (m a).linkList) :=
  (directions false (hw.range q (fun a => (Nat.le_succ _).trans (hb a).1))
    ((hh.comp PolyRaw.succ).range q (fun a => (hb a).2))).append
      (directions true ((hw.comp PolyRaw.succ).range q (fun a => (hb a).1))
        (hh.range q (fun a => (Nat.le_succ _).trans (hb a).2)))

/-- Raw polynomial dimensions, link enumeration, and weights on
input/link pairs suffice to emit the graph in raw polynomial time. -/
theorem rawEmit {k : A → Link → ℕ}
    (hw : PolyRaw (fun a => (m a).w)) (hh : PolyRaw (fun a => (m a).h))
    (hl : PolyRaw (fun a => (m a).linkList))
    (hk : PolyRaw (fun p : A × Link => k p.1 p.2)) :
    PolyRaw (fun a => (m a).emit (k a)) := by
  have hc := rawAddr ((hw.comp PolyRaw.succ).pair (hh.comp PolyRaw.succ))
  have he := hl.listFlatMap (f := fun a e => (pieces e (k a e)).map (Prod.map addr addr))
    (rawPieces PolyRaw.snd hk)
  refine (hc.pair he).congr fun a => ?_
  simp only [Mesh.emit, Mesh.capacity, Mesh.edgeList, List.map_flatMap]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
