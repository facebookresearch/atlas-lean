/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Emit
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WeightCircuit

/-!
# Emitting a single link in polynomial time

Compute the two primary addresses and the eight available private
addresses by arithmetic. The weight selects a singleton or one of
two lists of twelve numbered edges.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Cslib.Complexity.PolynomialEncoding

variable {A : Type} [BitstringEncoding A] {e : A → Link} {k : A → ℕ}

/-- The first address of a raw polynomial coordinate pair is raw
polynomial, by the two arithmetic cases of `Nat.pair`. -/
theorem rawAddr {p : A → ℕ × ℕ} (hp : PolyRaw p) : PolyRaw (fun a => firstAddr (p a)) := by
  have x := hp.comp PolyRaw.fst
  have y := hp.comp PolyRaw.snd
  exact (PolyRaw.const 17).natMul ((RawTest.ltNat x y).branch
    ((y.natMul y).natAdd x) (((x.natMul x).natAdd x).natAdd y))

private theorem rawEnd (he : PolyRaw e) :
    PolyRaw (fun a => firstAddr (tip (e a))) := by
  have x := (he.comp PolyRaw.fst).comp PolyRaw.fst
  have y := (he.comp PolyRaw.fst).comp PolyRaw.snd
  exact rawAddr ((he.comp PolyRaw.snd).ite (x.pair (y.comp PolyRaw.succ))
    ((x.comp PolyRaw.succ).pair y))

private theorem rawPost (he : PolyRaw e) (j : ℕ) :
    PolyRaw (fun a => postAddr (e a) j) :=
  ((rawAddr (he.comp PolyRaw.fst)).natAdd
    ((he.comp PolyRaw.snd).ite (PolyRaw.const 9) (PolyRaw.const 1))).natAdd (PolyRaw.const j)

/-- For raw polynomial link and weight functions, the numbered list
of pieces of that link is raw polynomial. -/
theorem rawPieces (he : PolyRaw e) (hk : PolyRaw k) :
    PolyRaw (fun a => (pieces (e a) (k a)).map (Prod.map addr addr)) := by
  have u := rawAddr (he.comp PolyRaw.fst)
  have v := rawEnd he
  have p := rawPost he
  have d (i j) := (p i).pair (p j)
  have common := (u.pair (p 0)).cons ((d 0 1).cons ((d 0 3).cons ((d 1 2).cons
    ((d 3 2).cons ((d 0 4).cons ((d 4 5).cons (d 3 5).singleton))))))
  have last (i j) := (d i 6).cons ((d 6 7).cons ((d j 7).cons ((p i).pair v).singleton))
  have suffixes := (RawTest.eqNat hk (PolyRaw.const 1)).branch (last 2 3) (last 1 2)
  refine ((RawTest.eqNat hk (PolyRaw.const 0)).branch (u.pair v).singleton
    (common.append suffixes)).congr fun a => ?_
  unfold pieces
  split_ifs <;> rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
