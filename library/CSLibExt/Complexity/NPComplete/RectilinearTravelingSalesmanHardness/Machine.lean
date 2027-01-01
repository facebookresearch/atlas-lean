/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Enumerate
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Flags
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Polynomial
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time circuit compiler

The clause count, slot count and all offsets of fixed templates are
computed as unary counts. Each range loop supplies a new first frame
for its index. The two flags addressed by a clause and slot index
select one of the three fixed literal templates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit

open Lanes BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open FrameLoop DominatingSetPartialGrid.Construction
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

variable {x y j k n m : Bits → ℕ} {f : Bits → Bits}

private theorem write_repeat (b : Bool) (p : Patch)
    (hx : PolyCount x) (hy : PolyCount y) (hn : PolyCount n) :
    Writable fun w => repeatLane b (x w) (y w) (n w) p := by
  unfold repeatLane
  apply Writable.loop hn
  have index := PolyCount.length polyFirstFrame
  have hx' : PolyCount fun w => x (afterFrame w) := polyAfterFrame.comp hx
  have hy' : PolyCount fun w => y (afterFrame w) := polyAfterFrame.comp hy
  exact write_draw (hx'.add ((PolyCount.const 36).mul index)) hy' b p

private theorem write_boundary (b : Bool) (a d : Chip) (hy : PolyCount y) (hn : PolyCount n) :
    Writable fun w => boundary b (y w) (n w) a d :=
  (write_draw (.const 0) hy b (stub a)).append (write_repeat b (stub d) (.const 36) hy hn)

private theorem write_active (b : Bool) (s : Option Bool)
    (hy : PolyCount y) (hj : PolyCount j) (hk : PolyCount k) :
    Writable fun w => active b (y w) (j w) (k w) s := by
  have hx := (PolyCount.const 36).mul hj
  exact (write_repeat b straight (.const 0) hy hj).append
    ((write_draw hx hy b (pair s)).append
      (write_repeat b straight (hx.add (.const 72)) hy hk))

private theorem select {p q : Bits → Bool} {g : Bits → Option Bool → List Diamond}
    (hp : IsPolyTime p) (hq : IsPolyTime q) (hg : ∀ s, Writable fun w => g w s) :
    Writable fun w => g w (sign (p w) (q w)) := by
  have he (w : Bits) : g w (sign (p w) (q w)) =
      if p w then g w (some true) else if q w then g w (some false) else g w none := by
    cases ha : p w <;> cases hb : q w <;> rfl
  simp only [he]
  exact Writable.branch hp (hg _) (Writable.branch hq (hg _) (hg _))

private theorem write_outward (b : Bool) (hy : PolyCount y) (hn : PolyCount n)
    (hk : PolyCount k) (hf : IsPolyTime f) :
    Writable fun w => outward b (y w) 0 (n w) (lookup (f w) (n w) (k w)) := by
  unfold outward
  apply Writable.loop hn
  have index := PolyCount.length polyFirstFrame
  have hk' : PolyCount fun w => k (afterFrame w) := polyAfterFrame.comp hk
  have hy' : PolyCount fun w => y (afterFrame w) := polyAfterFrame.comp hy
  have hn' : PolyCount fun w => n (afterFrame w) := polyAfterFrame.comp hn
  have ho := hk'.mul ((PolyCount.const 2).mul hn')
  have hi := (PolyCount.const 2).mul index
  have hs : IsPolyTime fun w => f (afterFrame w) := polyAfterFrame.comp hf
  have h₀ := poly_flag hs (ho.add hi)
  have h₁ := poly_flag hs (ho.add (hi.add (.const 1)))
  have ht := hy'.add ((PolyCount.const 852).mul index)
  have hl := (PolyCount.const 0).add index
  have hr := subtract hn' (index.add (.const 1))
  exact select (g := fun w => active b (y (afterFrame w) + 852 * (firstFrame w).length)
    (0 + (firstFrame w).length) (n (afterFrame w) - ((firstFrame w).length + 1)))
    h₀ h₁ (fun s => write_active b s ht hl hr)

private theorem write_returning (b : Bool) (hy : PolyCount y) (hn : PolyCount n) :
    Writable fun w => returning b (y w) 0 (n w) := by
  unfold returning
  apply Writable.loop hn
  have index := PolyCount.length polyFirstFrame
  have hn' : PolyCount fun w => n (afterFrame w) := polyAfterFrame.comp hn
  have hy' : PolyCount fun w => y (afterFrame w) := polyAfterFrame.comp hy
  have hi := (hn'.add (.const 1)).add index
  have ht := hy'.add ((PolyCount.const 852).mul hi)
  have hl := (PolyCount.const 0).add (subtract hn' (index.add (.const 1)))
  exact write_active b none ht hl index

private theorem write_across (b : Bool) (hy : PolyCount y) (hn : PolyCount n)
    (hk : PolyCount k) (hf : IsPolyTime f) :
    Writable fun w => across b (y w) 0 (n w) (lookup (f w) (n w) (k w)) := by
  have ht := hy.add ((PolyCount.const 852).mul hn)
  have hw := ((PolyCount.const 0).add hn).add (.const 1)
  exact ((write_outward b hy hn hk hf).append (write_repeat b straight (.const 0) ht hw)).append
    (write_returning b hy hn)

private theorem write_rows (b : Bool) (hn : PolyCount n) (hm : PolyCount m) (hf : IsPolyTime f) :
    Writable fun w => rows b 12 (n w) (m w) (lookup (f w) (n w)) := by
  unfold rows
  apply Writable.loop hm
  have index := PolyCount.length polyFirstFrame
  have hn' : PolyCount fun w => n (afterFrame w) := polyAfterFrame.comp hn
  have hm' : PolyCount fun w => m (afterFrame w) := polyAfterFrame.comp hm
  have hd : PolyCount fun w => depth (n (afterFrame w)) :=
    (PolyCount.const 852).mul (((PolyCount.const 2).mul hn').add (.const 1))
  have hy := (PolyCount.const 12).add (index.mul (hd.add (.const 12)))
  have hh := (index.add (.const 1)).eq hm'
  have ht := Writable.branch hh
    (write_boundary b .check .stop (hy.add hd) hn')
    (write_boundary b .reset .wire (hy.add hd) hn')
  simp only [decide_eq_true_eq] at ht
  exact (write_across b hy hn' index (polyAfterFrame.comp hf)).append ht

/-- The entire cloud from the slot table can be encoded in polynomial
time if the two dimensions are polynomial-time unary counts and the
padded flags are a polynomial-time function of the input bit string. -/
public theorem write_points {n m : List Bool → ℕ} {f : List Bool → List Bool}
    (hn : PolyCount n) (hm : PolyCount m) (hf : IsPolyTime f) :
    IsPolyTime fun w => bitEncode (cloud (points (n w) (m w) (lookup (f w) (n w)))) := by
  have hw (b : Bool) : Writable fun w => pass b (n w) (m w) (lookup (f w) (n w)) :=
    (write_boundary b .low .free (.const 0) hn).append (write_rows b hn hm hf)
  exact ((hw false).append (hw true)).encode

/-- A unit square with budget four, used for the empty conjunction. -/
@[expose] public def square : GeometricTravelingSalesman.GeometricTravelingSalesmanInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((1, 0), (1, 0)), ((0, 0), (1, 0))], 4)

/-- Compile a padded dense formula. The empty word selects the unit
square. On other words read the two unary headers and the flag table. -/
@[expose] public def compile (w : List Bool) : List Bool :=
  if w.isEmpty then bitEncode square
  else
    let n := (header true w).length
    let m := (header true (header false w)).length
    let flags := header false (header false w)
    bitEncode (cloud (points n m (lookup flags n)))

/-- The compiler is a polynomial-time function on all bit strings. -/
public theorem poly_compile : IsPolyTime compile :=
  polyIte polyIsEmpty (polyConst _) (write_points (.length (poly_header true))
    (.length ((poly_header false).comp (poly_header true)))
    ((poly_header false).comp (poly_header false)))

/-- On a nonempty formula with all clause lengths at most the first
header count, the compiler emits the exact encoding of its circuit. -/
public theorem compile_eq (n : ℕ) (c : Cslib.Complexity.DenseSAT.Clause)
    (cs : Cslib.Complexity.DenseSAT.CNF) (h : ∀ d ∈ c :: cs, d.length ≤ n) :
    compile (List.replicate n true ++ false ::
      (List.replicate (c :: cs).length true ++ false :: paddedBits n (c :: cs))) =
      bitEncode (cloud (field (circuit n c cs).gates (circuit n c cs).signals)) := by
  have he (w : List Bool) : (List.replicate n true ++ false :: w).isEmpty = false := by
    cases n <;> rfl
  rw [compile, he, ite_eq_right (by decide)]
  simp only [(header_eq _ _).1, (header_eq _ _).2, List.length_replicate]
  rw [points_eq _ c cs _ (fun _ hi _ hj => lookup_eq h hi hj)]

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
