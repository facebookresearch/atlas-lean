/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Selection
public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Lookup
public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Matrix

/-!
# Polynomial-time access to Tatamibari marks

The board computation selects a tile shape from fixed tables. In the gate of
a forward stage it needs at most two bits of the input matrix. The marks on
the chosen shape come from one more fixed table.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

open ComplexityTheory Cslib.Complexity.PolynomialEncoding

variable {n j y x : List Bool → ℕ} {bit : List Bool → ℕ → Bool}
  {p : List Bool → Option Bool}

private theorem lane_poly (hx : PolyCount x) : Selects (fun w => laneAt (x w)) := by
  intro P hP
  exact Selects.bounded (hx.mod (.const 64)) 64 (fun _ => Nat.mod_lt _ (by decide))
    (fun i => P ((bus 64 (fun j => j == 32) (fun j => j == 32)).cell 0 i)) (fun _ => hP _)

private theorem limit_poly (b : Bool) (hx : PolyCount x) :
    Selects (fun w => limitAt b (x w)) := by
  refine Selects.lt hx (.const 64) ?_ (lane_poly hx)
  intro P hP
  exact Selects.bounded (hx.mod (.const 64)) 64 (fun _ => Nat.mod_lt _ (by decide))
    (fun i => P (((pin b b).padRow 31 30).cell 0 i)) (fun _ => hP _)

private theorem stage_poly (hj : PolyCount j) (hp : Selects p) (hy : PolyCount y)
    (hx : PolyCount x) : Selects (fun w => stageAt (j w) (p w) (y w) (x w)) := by
  have h := (PolyCount.const 64).mul hj
  refine Selects.lt hx (h.add (.const 128)) (Selects.lt hx h (lane_poly hx) ?_) (lane_poly hx)
  refine hp.bind (fun s w => (gate s).cell (y w % 109) ((x w - 64 * j w) % 128)) ?_
  intro s
  exact Selects.table _ (hy.mod (.const 109)) ((hx.sub h).mod (.const 128)) 109 128
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))

/-- Given a polynomial-time unary variable count, compute the clause height in unary
in polynomial time by `PolyCount.add` and `PolyCount.mul`. -/
theorem clauseHeight_poly (hn : PolyCount n) : PolyCount (fun w => clauseHeight (n w)) :=
  ((PolyCount.const 1).add
    ((PolyCount.const 109).mul (((PolyCount.const 2).mul hn).add (.const 1)))).add (.const 1)

private theorem clause_poly {q : List Bool → ℕ → Option Bool}
    (hn : PolyCount n) (hq : ∀ {k}, PolyCount k → Selects (fun w => q w (k w)))
    (hy : PolyCount y) (hx : PolyCount x) :
    Selects (fun w => clauseAt (n w) (q w) (y w) (x w)) := by
  have h2 := (PolyCount.const 2).mul hn
  have h := (PolyCount.const 1).add ((PolyCount.const 109).mul (h2.add (.const 1)))
  refine Selects.lt hy h (Selects.lt hy (.const 1) (limit_poly false hx) ?_) (limit_poly true hx)
  have ht := (hy.sub (.const 1)).div (.const 109)
  have hr := (hy.sub (.const 1)).mod (.const 109)
  have hj := (PolyCount.const 0).add ht
  exact Selects.lt ht hn (stage_poly hj (hq hj) hr hx)
    (Selects.eq ht hn (lane_poly hx)
      (stage_poly ((PolyCount.const 0).add (h2.sub ht)) (.const none) hr hx))

private theorem framed_poly (hn : PolyCount n)
    (hb : ∀ {k}, PolyCount k → IsPolyTime (fun w => bit w (k w)))
    (hy : PolyCount y) (hx : PolyCount x) :
    Selects (fun w => framedAt (n w) (polarity (n w) (bit w)) (y w) (x w)) := by
  have hw := (PolyCount.const 64).mul (hn.add (.const 1))
  have hc := hx.sub (.const 1)
  refine Selects.eq hx (.const 0) (.const Shape.margin)
    (Selects.lt hw hx (.const Shape.margin) (Selects.eq hy (.const 0)
      (Selects.lt hc (.const 64) (.const Shape.blank) (lane_poly hc)) ?_))
  have hh := clauseHeight_poly hn
  have hr := hy.sub (.const 1)
  refine clause_poly (q := fun w =>
    polarity (n w) (bit w) ((y w - 1) / clauseHeight (n w))) hn ?_ (hr.mod hh) hc
  intro k hk
  have h := (hr.div hh).mul ((PolyCount.const 2).mul hn)
  have hd := (PolyCount.const 2).mul hk
  exact Selects.choose (hb (h.add hd)) (.const (some true))
    (Selects.choose (hb (h.add (hd.add (.const 1)))) (.const (some false)) (.const none))

/-- Compute a cell's mark in polynomial time given polynomial-time unary counts
for the variable count, row, and column, and polynomial-time access to matrix bits
at polynomial-time unary indices. -/
theorem mark_poly (hn : PolyCount n)
    (hb : ∀ {k}, PolyCount k → IsPolyTime (fun w => bit w (k w)))
    (hy : PolyCount y) (hx : PolyCount x) :
    IsPolyTime fun w =>
      (framedAt (n w) (polarity (n w) (bit w)) (y w / 18) (x w / 26)).mark
        (y w % 18) (x w % 26) := by
  have h := framed_poly hn hb (hy.div (.const 18)) (hx.div (.const 26))
  apply h (fun s w => s.mark (y w % 18) (x w % 26))
  intro s
  exact (Selects.table s.mark (hy.mod (.const 18)) (hx.mod (.const 26)) 18 26
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))).test

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
